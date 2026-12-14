import ProximityPrize.SubmissionBinaryLower.BetaSmall42
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L

theorem high_node42 {k : ℕ} {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3) (hd : 8 ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤H)
    (more : bonus=constant42 a H ρ τ y ∨
      ∃ φ : ℤ, bonus=active42 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ ∧
       (y=1→a≤5→0≤ρ→2*ρ≤τ→8≤τ→m≤2*τ-ρ-1→4*τ-2*ρ-a-6≤4*φ)) :
    657864*(a%2)≤bonus+jointIndicator42 k := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hy := B.source_order
  have hh := B.middle_lower
  have lo : 0≤y := by split_ifs at hy <;> omega
  have soft : 498500*betaD a ρ τ-12000≤bonus ∨ 496375*betaD a ρ τ-38100≤bonus := by
    unfold constant42 active42 at more
    rcases more with eq|⟨φ,eq,low,_⟩ <;> omega
  unfold betaNodeL at *
  interval_cases k <;> norm_num [jointIndicator42,betaNodeIndicator] at hL h0 h3 ho ⊢
  · clear * - soft h0; unfold betaD at *; omega
  · by_cases hard : betaD a ρ τ= -8
    · obtain ⟨pos,lim⟩ := k1_limit42 B hard
      have hmid := one rfl hard
      rw [ite_eq_left pos] at hy
      clear * - hard pos lim hmid hy hd more ha
      unfold constant42 active42 betaD at *
      rcases more with eq|⟨φ,eq,low,extra⟩
      · by_cases odd : a%2=1
        · by_cases sm : a≤6
          · interval_cases a <;> omega
          omega
        omega
      by_cases sm : a≤5
      · have hi := extra hy sm (by omega) (by omega) (by omega) lim
        clear * - hi hard pos hmid hy hd ha eq sm
        interval_cases a <;> omega
      by_cases odd : a%2=1 <;> omega
    · clear * - hard hL soft; unfold betaD at *; omega
  · have hh2 := B.middle_high (by decide)
    by_cases hard : betaD a ρ τ=0
    · by_cases pos : 0<τ
      · obtain ⟨hmid,lim⟩ := k2_order42 B hard pos
        rw [ite_eq_left pos] at hy
        clear * - hard pos lim hmid hy hd more ha
        unfold constant42 active42 betaD at *
        rcases more with eq|⟨φ,eq,low,extra⟩
        · omega
        by_cases sm : a≤5
        · have hi := extra hy sm (by omega) (by omega) (by omega) lim
          clear * - hi hard pos hmid hy hd ha eq sm
          interval_cases a <;> omega
        omega
      rw [ite_eq_right pos] at hy
      clear * - pos hard hy ht hh2 ho more ha
      unfold constant42 active42 betaD at *
      rcases more with eq|⟨φ,eq,low,_⟩ <;> omega
    · clear * - hard hL soft; unfold betaD at *; omega
  · clear * - soft h3; unfold betaD at *; omega

theorem high_ext42 {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hd : 8 ∣ τ)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (more : (bonus=constant42 a H ρ τ y ∧ (a+y+ρ)%2=0) ∨
      ∃ φ : ℤ, bonus=active42 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ) :
    657864*(a%2)≤bonus := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_nonnegative
  have hy := B.source_order
  have hh := B.middle_nonnegative
  unfold constant42 active42 at more
  by_cases hard : betaD a ρ τ=0
  · by_cases odd : a%2=1
    · have hp : 0<τ := by omega
      have hmid := ext_order42 B hard hp
      have sy := B.source_unit_at_denominator_root hp
      have := hmid.2 hd odd
      unfold betaD at *
      rcases more with eq|⟨φ,eq,low⟩ <;> omega
    unfold betaD at *
    rcases more with eq|⟨φ,eq,low⟩ <;> omega
  unfold betaD at *
  rcases more with eq|⟨φ,eq,low⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
