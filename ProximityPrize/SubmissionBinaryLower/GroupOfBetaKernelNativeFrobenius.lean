-- Check the largest proofs in sequence.
import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
import ProximityPrize.SubmissionBinaryLower.BetaDCharge48

-- Source unit BetaLevel32_44.lean
section UnitOfBetaLevel32_44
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

private theorem node_legacy32 {k : ℕ} {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3) (hd : 32 ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤ H)
    (credit : ℤ) (nc : 0 ≤ credit)
    (gain : ((k=1 ∧ 2≤ a) ∨ (k=2 ∧ 1≤ a)) → 1≤ H → 8≤τ → 124000≤ credit)
    (more : bonus=legacy16 a H ρ τ y ∨
      ∃ φ : ℤ, bonus=active32 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ ∧
       (y=1→ a≤τ→0≤ρ→2*ρ≤τ→8≤τ→ m≤2*τ-ρ-1→4*τ-2*ρ-a-6≤4*φ)) :
    700400*(a%2)+penalty47 k a≤ bonus+jointIndicator42 k+credit := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hy := B.source_order
  have hh := B.middle_lower
  have lo : 0≤ y := by split_ifs at hy <;> omega
  have soft : 499550*betaD a ρ τ-3600≤ bonus ∨ 498975*betaD a ρ τ-24200≤ bonus := by
    unfold legacy16 active32 at more
    rcases more with eq|⟨φ,eq,low,_⟩ <;> omega
  unfold betaNodeL at *
  interval_cases k <;> norm_num [jointIndicator42,betaNodeIndicator,penalty47] at hL h0 h3 ho ⊢
  · clear * - nc soft h0; unfold betaD at *; omega
  · by_cases hard : betaD a ρ τ= -8
    · obtain ⟨pos,lim⟩ := k1_limit42 B hard
      have hmid := one rfl hard
      rw [ite_eq_left pos] at hy
      have pay : 2≤ a → 124000≤ credit := fun a2 => gain (Or.inl ⟨rfl,a2⟩) (by omega) (by omega)
      clear * - nc pay hard pos lim hmid hy hd more ha
      unfold legacy16 active32 betaD at *
      rcases more with eq|⟨φ,eq,low,extra⟩
      · by_cases odd : a%2=1
        · by_cases sm : a≤6
          · interval_cases a <;> omega
          omega
        omega
      by_cases sm : a≤τ
      · have hi := extra hy sm (by omega) (by omega) (by omega) lim
        clear * - nc pay hi hard pos hmid hy hd ha eq sm
        by_cases small : a≤8
        · interval_cases a <;> omega
        omega
      have ht16 : 32≤τ := by omega
      by_cases al : a≤10
      · interval_cases a <;> omega
      omega
    · clear * - nc hard hL soft; unfold betaD at *; omega
  · have hh2 := B.middle_high (by decide)
    by_cases hard : betaD a ρ τ=0
    · by_cases pos : 0<τ
      · obtain ⟨hmid,lim⟩ := k2_order42 B hard pos
        rw [ite_eq_left pos] at hy
        have pay : 1≤ a → 124000≤ credit := fun a2 => gain (Or.inr ⟨rfl,a2⟩) (by omega) (by omega)
        clear * - nc pay hard pos lim hmid hy hd more ha
        unfold legacy16 active32 betaD at *
        rcases more with eq|⟨φ,eq,low,extra⟩
        · omega
        by_cases sm : a≤τ
        · have hi := extra hy sm (by omega) (by omega) (by omega) lim
          clear * - nc pay hi hard pos hmid hy hd ha eq sm
          by_cases small : a≤8
          · interval_cases a <;> omega
          omega
        have ht16 : 32≤τ := by omega
        by_cases odd : a%2=1 <;> omega
      rw [ite_eq_right pos] at hy
      have az := zero_two47 B hard pos
      clear * - nc pos hard hy ht hh2 ho more ha az
      unfold legacy16 active32 betaD at *
      rcases more with eq|⟨φ,eq,low,_⟩ <;> omega
    · clear * - nc hard hL soft; unfold betaD at *; omega
  · clear * - nc soft h3; unfold betaD at *; omega

private theorem ext_legacy32 {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hd : 32 ∣ τ)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2)
    (more : (bonus=legacy16 a H ρ τ y ∧ (a+y+ρ)%2=0) ∨
      ∃ φ : ℤ, bonus=active32 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ) :
    700400*(a%2)≤ bonus := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_nonnegative
  have hy := B.source_order
  have hh := B.middle_nonnegative
  unfold legacy16 active32 at more
  by_cases hard : betaD a ρ τ=0
  · by_cases pos : 0<τ
    · have hmid := ext_order42 B hard pos
      have sy := B.source_unit_at_denominator_root pos
      by_cases odd : a%2=1
      · have ge := hmid.2 ((show (8:ℤ) ∣ 32 by decide).trans hd) odd
        have rr := he pos hard odd
        have sharp := ext_odd45 B hard pos odd
        have pp : 43≤ H := by omega
        unfold betaD at *
        rcases more with eq|⟨φ,eq,low⟩ <;> omega
      unfold betaD at *
      rcases more with eq|⟨φ,eq,low⟩ <;> omega
    unfold betaD at *
    rcases more with eq|⟨φ,eq,low⟩ <;> omega
  unfold betaD at *
  rcases more with eq|⟨φ,eq,low⟩ <;> omega

theorem node32 {k : ℕ} {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3) (hd : 32 ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤ H)
    (credit : ℤ) (nc : 0 ≤ credit)
    (gain : ((k=1 ∧ 2≤ a) ∨ (k=2 ∧ 1≤ a)) → 1≤ H → 8≤τ → 124000≤ credit)
    (more : bonus=constant16 a H ρ τ y ∨
      ∃ φ : ℤ, bonus=active32 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ ∧
       (y=1→ a≤τ→0≤ρ→2*ρ≤τ→8≤τ→ m≤2*τ-ρ-1→4*τ-2*ρ-a-6≤4*φ)) :
    700400*(a%2)+penalty47 k a≤ bonus+jointIndicator42 k+credit := by
  rcases more with zero | row
  · subst bonus
    exact node_flat48_16 B hk ((show (16:ℤ) ∣ 32 by decide).trans hd) hL h0 h3 ho one credit nc gain
  exact node_legacy32 B hk hd hL h0 h3 ho one credit nc gain (.inr row)

theorem ext32 {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hd : 32 ∣ τ)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2)
    (more : (bonus=constant16 a H ρ τ y ∧ (a+y+ρ)%2=0) ∨
      ∃ φ : ℤ, bonus=active32 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ) :
    700400*(a%2)≤ bonus := by
  rcases more with zero | row
  · rcases zero with ⟨rfl,even⟩
    exact ext_flat48_16 B ((show (16:ℤ) ∣ 32 by decide).trans hd) hD ho he even
  exact ext_legacy32 B hd hD ho he (.inr row)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end UnitOfBetaLevel32_44

-- Source unit BetaLevel8_43.lean
section UnitOfBetaLevel8_43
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

private theorem node_legacy8 {k : ℕ} {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3) (hd : 8 ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤ H)
    (credit : ℤ) (nc : 0 ≤ credit)
    (gain : ((k=1 ∧ 2≤ a) ∨ (k=2 ∧ 1≤ a)) → 1≤ H → 8≤τ → 124000≤ credit)
    (more : (bonus=legacy8 a H ρ τ y ∧ (a+y+ρ)%2=0 ∧ (k=2→2≤ρ→8*a+20*ρ-8*τ=0→ a+5≤ H)) ∨
      ∃ φ : ℤ, bonus=active8 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ ∧
       (y=1→ a≤τ→0≤ρ→2*ρ≤τ→8≤τ→ m≤2*τ-ρ-1→4*τ-2*ρ-a-6≤4*φ)) :
    700400*(a%2)+penalty47 k a≤ bonus+jointIndicator42 k+credit := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hy := B.source_order
  have hh := B.middle_lower
  have lo : 0≤ y := by split_ifs at hy <;> omega
  have soft : 480650*betaD a ρ τ-800000≤ bonus ∨ 494000*betaD a ρ τ-375000≤ bonus := by
    unfold legacy8 active8 at more
    rcases more with ⟨eq,_⟩|⟨φ,eq,low,_⟩ <;> omega
  unfold betaNodeL at *
  interval_cases k <;> norm_num [jointIndicator42,betaNodeIndicator,penalty47] at hL h0 h3 ho ⊢
  · clear * - nc soft h0; unfold betaD at *; omega
  · by_cases hard : betaD a ρ τ= -8
    · obtain ⟨pos,lim⟩ := k1_limit42 B hard
      have hmid := one rfl hard
      rw [ite_eq_left pos] at hy
      have pay : 2≤ a → 124000≤ credit := fun a2 => gain (Or.inl ⟨rfl,a2⟩) (by omega) (by omega)
      clear * - nc hard pos lim hmid hy hd more ha pay
      unfold legacy8 active8 betaD at *
      rcases more with ⟨eq,even,deep⟩|⟨φ,eq,low,extra⟩
      · by_cases odd : a%2=1
        · by_cases sm : a≤6
          · interval_cases a <;> omega
          omega
        omega
      by_cases sm : a≤τ
      · have hi := extra hy sm (by omega) (by omega) (by omega) lim
        clear * - nc pay hi hard pos hmid hy hd ha eq sm
        by_cases small : a≤8
        · interval_cases a <;> omega
        omega
      by_cases odd : a%2=1 <;> omega
    · clear * - nc hard hL soft; unfold betaD at *; omega
  · have hh2 := B.middle_high (by decide)
    by_cases hard : betaD a ρ τ=0
    · by_cases pos : 0<τ
      · obtain ⟨hmid,lim⟩ := k2_order42 B hard pos
        rw [ite_eq_left pos] at hy
        clear * - nc hard pos lim hmid hy hd more ha gain
        have pay : 1≤ a → 124000≤ credit := fun a2 => gain (Or.inr ⟨rfl,a2⟩) (by omega) (by omega)
        unfold legacy8 active8 betaD at *
        rcases more with ⟨eq,even,deep⟩|⟨φ,eq,low,extra⟩
        · have dh := deep rfl
          by_cases lev : τ=8
          · have hh := dh
            by_cases p : a≤6
            · interval_cases a <;> omega
            omega
          have big : 16≤τ := by omega
          by_cases odd : a%2=1 <;> omega
        by_cases sm : a≤τ
        · have hi := extra hy sm (by omega) (by omega) (by omega) lim
          clear * - nc pay hi hard pos hmid hy hd ha eq sm
          by_cases small : a≤8
          · interval_cases a <;> omega
          omega
        by_cases odd : a%2=1 <;> omega
      rw [ite_eq_right pos] at hy
      have az := zero_two47 B hard pos
      clear * - nc pos hard hy ht hh2 ho more ha az
      unfold legacy8 active8 betaD at *
      rcases more with ⟨eq,_⟩|⟨φ,eq,low,_⟩ <;> omega
    · have extra : 480650*betaD a ρ τ-800000≤ bonus ∨ 494000*betaD a ρ τ-375000≤ bonus := by
        unfold legacy8 active8 at more
        rcases more with ⟨eq,_⟩|⟨φ,eq,low,_⟩ <;> omega
      clear * - nc hard hL extra; unfold betaD at *; omega
  · clear * - nc soft h3; unfold betaD at *; omega

private theorem ext_legacy8 {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hd : 8 ∣ τ)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2)
    (more : (bonus=legacy8 a H ρ τ y ∧ (a+y+ρ)%2=0) ∨
      ∃ φ : ℤ, bonus=active8 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ) :
    700400*(a%2)≤ bonus := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_nonnegative
  have hy := B.source_order
  have hh := B.middle_nonnegative
  unfold legacy8 active8 at more
  by_cases hard : betaD a ρ τ=0
  · by_cases pos : 0<τ
    · have hmid := ext_order42 B hard pos
      have sy := B.source_unit_at_denominator_root pos
      by_cases odd : a%2=1
      · have ge := hmid.2 hd odd
        have rr := he pos hard odd
        have sharp := ext_odd45 B hard pos odd
        unfold betaD at *
        rcases more with eq|⟨φ,eq,low⟩ <;> omega
      unfold betaD at *
      have lhs : τ≥40 ∨ (τ=8 ∧ 8≤ a) ∨ (τ=16 ∧ 6≤ a) ∨ (τ=24 ∧ 4≤ a) ∨ (τ=32 ∧ 2≤ a) := by
        by_cases small : a≤7
        · interval_cases a <;> omega
        omega
      rcases more with eq|⟨φ,eq,low⟩ <;> omega
    unfold betaD at *
    rcases more with eq|⟨φ,eq,low⟩ <;> omega
  unfold betaD at *
  rcases more with eq|⟨φ,eq,low⟩ <;> omega

theorem node8 {k : ℕ} {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3) (hd : 8 ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤ H)
    (credit : ℤ) (nc : 0 ≤ credit)
    (gain : ((k=1 ∧ 2≤ a) ∨ (k=2 ∧ 1≤ a)) → 1≤ H → 8≤τ → 124000≤ credit)
    (more : (bonus=constant8 a H ρ τ y ∧ (a+y+ρ)%2=0 ∧ (k=2→2≤ρ→8*a+20*ρ-8*τ=0→ a+5≤ H)) ∨
      ∃ φ : ℤ, bonus=active8 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ ∧
       (y=1→ a≤τ→0≤ρ→2*ρ≤τ→8≤τ→ m≤2*τ-ρ-1→4*τ-2*ρ-a-6≤4*φ)) :
    700400*(a%2)+penalty47 k a≤ bonus+jointIndicator42 k+credit := by
  rcases more with zero | row
  · rcases zero with ⟨rfl,even,deep⟩
    exact node_flat48_8 B hk hd hL h0 h3 ho one credit nc gain even deep
  exact node_legacy8 B hk hd hL h0 h3 ho one credit nc gain (.inr row)

theorem ext8 {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hd : 8 ∣ τ)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2)
    (more : (bonus=constant8 a H ρ τ y ∧ (a+y+ρ)%2=0) ∨
      ∃ φ : ℤ, bonus=active8 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ) :
    700400*(a%2)≤ bonus := by
  rcases more with zero | row
  · rcases zero with ⟨rfl,even⟩
    exact ext_flat48_8 B hd hD ho he even
  exact ext_legacy8 B hd hD ho he (.inr row)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end UnitOfBetaLevel8_43

-- Source unit BetaLevel16_43.lean
section UnitOfBetaLevel16_43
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

private theorem node_legacy16 {k : ℕ} {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3) (hd : 16 ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤ H)
    (credit : ℤ) (nc : 0 ≤ credit)
    (gain : ((k=1 ∧ 2≤ a) ∨ (k=2 ∧ 1≤ a)) → 1≤ H → 8≤τ → 124000≤ credit)
    (more : bonus=legacy16 a H ρ τ y ∨
      ∃ φ : ℤ, bonus=active16 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ ∧
       (y=1→ a≤τ→0≤ρ→2*ρ≤τ→8≤τ→ m≤2*τ-ρ-1→4*τ-2*ρ-a-6≤4*φ)) :
    700400*(a%2)+penalty47 k a≤ bonus+jointIndicator42 k+credit := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hy := B.source_order
  have hh := B.middle_lower
  have lo : 0≤ y := by split_ifs at hy <;> omega
  have soft : 499550*betaD a ρ τ-3600≤ bonus ∨ 498000*betaD a ρ τ-95000≤ bonus := by
    unfold legacy16 active16 at more
    rcases more with eq|⟨φ,eq,low,_⟩ <;> omega
  unfold betaNodeL at *
  interval_cases k <;> norm_num [jointIndicator42,betaNodeIndicator,penalty47] at hL h0 h3 ho ⊢
  · clear * - nc soft h0; unfold betaD at *; omega
  · by_cases hard : betaD a ρ τ= -8
    · obtain ⟨pos,lim⟩ := k1_limit42 B hard
      have hmid := one rfl hard
      rw [ite_eq_left pos] at hy
      have pay : 2≤ a → 124000≤ credit := fun a2 => gain (Or.inl ⟨rfl,a2⟩) (by omega) (by omega)
      clear * - nc pay hard pos lim hmid hy hd more ha
      unfold legacy16 active16 betaD at *
      rcases more with eq|⟨φ,eq,low,extra⟩
      · by_cases odd : a%2=1
        · by_cases sm : a≤6
          · interval_cases a <;> omega
          omega
        omega
      by_cases sm : a≤τ
      · have hi := extra hy sm (by omega) (by omega) (by omega) lim
        clear * - nc pay hi hard pos hmid hy hd ha eq sm
        by_cases small : a≤8
        · interval_cases a <;> omega
        omega
      have ht16 : 16≤τ := by omega
      by_cases al : a≤10
      · interval_cases a <;> omega
      by_cases ct : τ ≤ 48
      · have cases : τ = 16 ∨ τ = 32 ∨ τ = 48 := by omega
        rcases cases with rfl|rfl|rfl <;> omega
      omega
    · clear * - nc hard hL soft; unfold betaD at *; omega
  · have hh2 := B.middle_high (by decide)
    by_cases hard : betaD a ρ τ=0
    · by_cases pos : 0<τ
      · obtain ⟨hmid,lim⟩ := k2_order42 B hard pos
        rw [ite_eq_left pos] at hy
        have pay : 1≤ a → 124000≤ credit := fun a2 => gain (Or.inr ⟨rfl,a2⟩) (by omega) (by omega)
        clear * - nc pay hard pos lim hmid hy hd more ha
        unfold legacy16 active16 betaD at *
        rcases more with eq|⟨φ,eq,low,extra⟩
        · omega
        by_cases sm : a≤τ
        · have hi := extra hy sm (by omega) (by omega) (by omega) lim
          clear * - nc pay hi hard pos hmid hy hd ha eq sm
          by_cases small : a≤8
          · interval_cases a <;> omega
          omega
        have ht16 : 16≤τ := by omega
        by_cases al : a ≤ 12
        · interval_cases a <;> omega
        by_cases ct : τ ≤ 48
        · have cases : τ = 16 ∨ τ = 32 ∨ τ = 48 := by omega
          rcases cases with rfl|rfl|rfl <;> omega
        omega
      rw [ite_eq_right pos] at hy
      have az := zero_two47 B hard pos
      clear * - nc pos hard hy ht hh2 ho more ha az
      unfold legacy16 active16 betaD at *
      rcases more with eq|⟨φ,eq,low,_⟩ <;> omega
    · clear * - nc hard hL soft; unfold betaD at *; omega
  · clear * - nc soft h3; unfold betaD at *; omega

private theorem ext_legacy16 {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hd : 16 ∣ τ)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2)
    (more : (bonus=legacy16 a H ρ τ y ∧ (a+y+ρ)%2=0) ∨
      ∃ φ : ℤ, bonus=active16 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ ∧ (a=6→ρ=4→τ=16→3≤φ)) :
    700400*(a%2)≤ bonus := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_nonnegative
  have hy := B.source_order
  have hh := B.middle_nonnegative
  unfold legacy16 active16 at more
  by_cases hard : betaD a ρ τ=0
  · by_cases pos : 0<τ
    · have hmid := ext_order42 B hard pos
      have sy := B.source_unit_at_denominator_root pos
      by_cases odd : a%2=1
      · have ge := hmid.2 ((show (8:ℤ) ∣ 16 by decide).trans hd) odd
        have rr := he pos hard odd
        have sharp := ext_odd45 B hard pos odd
        have pp : 51≤ H := by
          unfold betaD at hard
          by_contra! h
          have low : 43≤ a := by omega
          have hi : a≤50 := by omega
          interval_cases a <;> omega
        unfold betaD at *
        rcases more with eq|⟨φ,eq,low,hard46⟩ <;> omega
      unfold betaD at *
      rcases more with eq|⟨φ,eq,low,hard46⟩
      · omega
      by_cases ct : τ ≤ 32
      · have cases : τ = 16 ∨ τ = 32 := by omega
        rcases cases with rfl|rfl <;> omega
      omega
    unfold betaD at *
    rcases more with eq|⟨φ,eq,low,hard46⟩ <;> omega
  unfold betaD at *
  rcases more with eq|⟨φ,eq,low,hard46⟩ <;> omega

theorem node16 {k : ℕ} {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3) (hd : 16 ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤ H)
    (credit : ℤ) (nc : 0 ≤ credit)
    (gain : ((k=1 ∧ 2≤ a) ∨ (k=2 ∧ 1≤ a)) → 1≤ H → 8≤τ → 124000≤ credit)
    (more : bonus=constant16 a H ρ τ y ∨
      ∃ φ : ℤ, bonus=active16 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ ∧
       (y=1→ a≤τ→0≤ρ→2*ρ≤τ→8≤τ→ m≤2*τ-ρ-1→4*τ-2*ρ-a-6≤4*φ)) :
    700400*(a%2)+penalty47 k a≤ bonus+jointIndicator42 k+credit := by
  rcases more with zero | row
  · subst bonus
    exact node_flat48_16 B hk hd hL h0 h3 ho one credit nc gain
  exact node_legacy16 B hk hd hL h0 h3 ho one credit nc gain (.inr row)

theorem ext16 {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hd : 16 ∣ τ)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2)
    (more : (bonus=constant16 a H ρ τ y ∧ (a+y+ρ)%2=0) ∨
      ∃ φ : ℤ, bonus=active16 a H ρ τ y φ ∧ -((a+y+ρ)%2)≤φ ∧ (a=6→ρ=4→τ=16→3≤φ)) :
    700400*(a%2)≤ bonus := by
  rcases more with zero | row
  · rcases zero with ⟨rfl,even⟩
    exact ext_flat48_16 B hd hD ho he even
  exact ext_legacy16 B hd hD ho he (.inr row)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end UnitOfBetaLevel16_43
