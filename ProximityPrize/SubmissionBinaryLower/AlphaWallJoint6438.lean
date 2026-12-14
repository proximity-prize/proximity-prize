import ProximityPrize.SubmissionBinaryLower.AlphaWallJoint6436
import ProximityPrize.SubmissionBinaryLower.TerminalCycleNative6438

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

theorem joint_sites_6438 (J Y₂ : K[X]) (j : ℕ) (Jn : J ≠ 0) (Ys : Y₂.Separable)
    (cut : ∃ Q : K[X], Q≠0 ∧ Q.natDegree ≤ 256 ∧
      ∀ x : L, (J.map jK).eval x=0 → (Y₂.map jK).eval x=0 → (Q.map jK).eval x=0)
    (sites : Finset L) :
    (∑ x ∈ sites, if 0 < ord x (ext (planeMap (J ^ (2^j)))) then
      ord x (ext (planeMap Y₂)) else 0) ≤ (256:ℤ) := by
  obtain ⟨Q,hn,hd,qcut⟩ := cut
  let U := Q.map jK
  have um : U ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr hn
  apply le_trans (b := ∑ x ∈ sites, ((U.rootMultiplicity x):ℤ))
  · apply Finset.sum_le_sum
    intro x _
    rw [extended_polynomial_order,extended_polynomial_order]
    split
    · next pos =>
        have pos' : 0 < ((J ^ (2^j)).map jK).rootMultiplicity x := by omega
        have hr : (((J ^ (2^j)).map jK).eval x) = 0 :=
          (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
            (pow_ne_zero _ Jn))).mp pos'
        rw [Polynomial.map_pow,eval_pow] at hr
        have jz : (J.map jK).eval x = 0 := by
          by_contra ne
          exact (pow_ne_zero _ ne) hr
        by_cases hy : 0 < (Y₂.map jK).rootMultiplicity x
        · have yz : (Y₂.map jK).eval x = 0 :=
            (rootMultiplicity_pos (Ys.map (f:=jK)).ne_zero).mp hy
          have uz : U.eval x = 0 := qcut x jz yz
          have up := (rootMultiplicity_pos um).mpr (show U.IsRoot x from uz)
          have yp := rootMultiplicity_le_one_of_separable (Ys.map (f:=jK)) x
          omega
        omega
    · omega
  · exact_mod_cast (sum_rootMultiplicity_le_natDegree (W := U) sites).trans
      (natDegree_map_le.trans hd)

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6422Locator
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem terminal_locator_512_cut6438 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (gd : A.secondG B = J ^ (2 ^ 9)) (ed : B.den = e ^ (2 ^ 9))
    (lt : (alphaY (C A.eta) B.num B.den).natDegree < 2048) :
    let Y₂ := alphaY (C A.eta) B.num B.den
    e.natDegree = 0 ∧ Y₂.natDegree = 1024 ∧
      (∃ Q : K[X], Q≠0 ∧ Q.natDegree ≤ 256 ∧
        ∀ x : L, (J.map jK).eval x=0 → (Y₂.map jK).eval x=0 → (Q.map jK).eval x=0) := by
  intro Y₂
  obtain ⟨de,dy,given⟩ := A.terminal_locator_512_cut B J e gd ed lt
  have en : e ≠ 0 := fun z => B.den_ne (by rw [ed,z,zero_pow (by positivity)])
  have gn := pow_ne_zero 4 A.gamma_ne
  have src : Ndom * e^2048 = C (A.gamma^4) * Y₂ + J^2048 := by
    have loc : Ndom * B.den ^ 4 = (C A.gamma)^4 * Y₂ + (A.secondG B)^4 := B.locator
    rw [gd,ed,← pow_mul,← pow_mul] at loc
    rw [map_pow]
    exact loc
  obtain ⟨b,hb⟩ := natDegree_eq_zero.mp de
  have bn : b≠0 := fun z => en (by rw [← hb,z,map_zero])
  rw [← hb,← map_pow] at src
  exact ⟨de,dy,improved_overlap _ _ _ _ (pow_ne_zero _ bn) gn dy src given⟩

end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
