import ProximityPrize.SubmissionBinaryLower.PackOfBetaSmall42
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

theorem node_flat48_8 {k:ℕ} {a H ρ τ y θ γ m:ℤ}
    (B:BetaNodeOrders k a H ρ τ y θ γ m) (hk:k≤3) (hd:8 ∣ τ)
    (hL:0≤betaNodeL k a ρ τ)
    (h0:k=0→1≤betaNodeL k a ρ τ)
    (h3:k=3→6≤betaNodeL k a ρ τ)
    (ho:τ=0→a % 2=1→1≤betaNodeL k a ρ τ)
    (simple:k=3→a=1) (one:k=1→betaD a ρ τ= -8→a+1≤ H)
    (credit:ℤ) (nc:0≤credit)
    (gain:((k=1∧2≤ a)∨(k=2∧1≤ a))→1≤ H→8≤τ→166628≤ credit)
    (even:(a+y+ρ)%2=0)
    (deep:k=2→2≤ρ→8*a+20*ρ-8*τ=0→a+5≤ H):
    737180*(a%2)+penalty47 k a≤ constant8 a H ρ τ y+jointIndicator42 k+credit:=by
  have ha:=B.leading_nonnegative
  have ht:=B.numerator_order
  have hy:=B.source_order
  have hh:=B.middle_lower
  have wc:a%2=1→0<τ→0≤ H:=by
    intro odd pos
    have w:=B.wronskian_order
    rw [ite_eq_left pos] at hy
    omega
  have pol:=node_polar48 B
  unfold constant8 betaNodeL at *
  interval_cases k <;> norm_num [jointIndicator42,betaNodeIndicator,penalty47,betaWronskianConstant,betaNodePoleAllowance] at hL h0 h3 ho pol ⊢
  · clear * - pol hh hy h0 nc ha ht hd wc even
    unfold betaD at *
    by_cases sm:a≤8
    · interval_cases a <;> split_ifs at hy <;> omega
    split_ifs at hy <;> omega
  · by_cases hard:betaD a ρ τ = -8
    · have pos:=(k1_limit42 B hard).1
      have hmid:=one rfl hard
      rw [ite_eq_left pos] at hy
      have pay:2≤ a→166628≤ credit:=fun a2=> gain (Or.inl ⟨rfl,a2⟩) (by omega) (by omega)
      clear * - nc hard pos hmid hy hd ha pay even
      unfold betaD at *
      by_cases sm:a≤8
      · interval_cases a <;> omega
      omega
    have imp:=first_contact49 B
    clear * - nc hard hL pol hh hy ht hd ha imp wc even
    unfold betaD at *
    by_cases pos:0<τ
    · rw [ite_eq_left pos] at hy
      by_cases sm:a≤8
      · interval_cases a <;> omega
      omega
    rw [ite_eq_right pos] at hy
    by_cases sm:a≤14
    · interval_cases a <;> omega
    omega
  · have hi:=B.middle_high (by decide)
    by_cases hard:betaD a ρ τ=0
    · by_cases pos:0<τ
      · have hmid:=(k2_order42 B hard pos).1
        rw [ite_eq_left pos] at hy
        have pay:1≤ a→166628≤ credit:=fun a2=> gain (Or.inr ⟨rfl,a2⟩) (by omega) (by omega)
        clear * - nc hard pos hmid hy hd ha pay deep
        unfold betaD at *
        by_cases sm:a≤8
        · interval_cases a <;> omega
        omega
      have az:=zero_two47 B hard pos
      omega
    clear * - nc hard hL pol hi hy ht hd ha wc even
    unfold betaD at *
    by_cases sh:τ≤24
    · have cases:τ=0 ∨ τ=8 ∨ τ=16 ∨ τ=24:=by omega
      by_cases sm:a≤12
      · rcases cases with ht'|ht'|ht'|ht' <;> subst τ <;> interval_cases a <;> split_ifs at hy ⊢ <;> omega
      rcases cases with ht'|ht'|ht'|ht' <;> subst τ <;> split_ifs at hy ⊢ <;> omega
    split_ifs at hy ⊢ <;> omega
  · have hi:=B.middle_high (by decide)
    have one:=simple rfl
    clear * - pol hi hy h3 nc ha ht hd one
    unfold betaD at *
    split_ifs at hy <;> omega

theorem ext_flat48_8 {a H ρ τ y θ γ m:ℤ}
    (B:BetaExteriorOrders a H ρ τ y θ γ m) (hd:8 ∣ τ)
    (hD:0≤betaD a ρ τ) (ho:τ=0→a % 2=1→1≤betaD a ρ τ)
    (he:0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2)
    (even:(a+y+ρ)%2=0):
    737180*(a%2)≤ constant8 a H ρ τ y:=by
  have ha:=B.leading_nonnegative
  have ht:=B.numerator_nonnegative
  have hy:=B.source_order
  have hh:=B.middle_nonnegative
  have hw:=B.wronskian_order
  have pol:=ext_polar48 B
  unfold constant8
  by_cases hard:betaD a ρ τ=0
  · by_cases pos:0<τ
    · have hmid:=(ext_order42 B hard pos).1
      have sy:=B.source_unit_at_denominator_root pos
      unfold betaD at *
      by_cases small:a≤7
      · interval_cases a <;> omega
      omega
    unfold betaD at *
    omega
  unfold betaD at *
  by_cases pos:0<τ
  · have sy:=B.source_unit_at_denominator_root pos
    by_cases odd:a%2=1
    · have hhh:1≤ H:=by omega
      by_cases sh:τ=8
      · by_cases sm:a≤8
        · interval_cases a <;> omega
        omega
      have lo:16≤τ:=by omega
      by_cases sh:τ≤32
      · have cases:τ=16 ∨ τ=24 ∨ τ=32:=by omega
        by_cases sm:a≤12
        · rcases cases with ht'|ht'|ht' <;> subst τ <;> interval_cases a <;> omega
        rcases cases with ht'|ht'|ht' <;> subst τ <;> omega
      omega
    omega
  by_cases sa:a≤24
  · interval_cases a <;> omega
  omega

theorem node_flat52_8 {k:ℕ} {a H ρ τ y θ γ m:ℤ}
    (B:BetaNodeOrders k a H ρ τ y θ γ m) (hk:k≤3) (hd:8 ∣ τ)
    (hL:0≤betaNodeL k a ρ τ)
    (h0:k=0→1≤betaNodeL k a ρ τ)
    (h3:k=3→6≤betaNodeL k a ρ τ)
    (ho:τ=0→a % 2=1→1≤betaNodeL k a ρ τ)
    (simple:k=3→a=1) (one:k=1→betaD a ρ τ= -8→a+1≤ H)
    (credit:ℤ) (nc:0≤credit)
    (gain:((k=1∧2≤ a)∨(k=2∧1≤ a))→1≤ H→8≤τ→166628≤ credit)
    (even:(a+y+ρ)%2=0)
    (deep:k=2→2≤ρ→8*a+20*ρ-8*τ=0→a+5≤ H):
    737180*(a%2)+penalty47 k a≤ constantB8 a H ρ τ y+jointIndicator42 k+credit:=by
  have ha:=B.leading_nonnegative
  have ht:=B.numerator_order
  have hy:=B.source_order
  have hh:=B.middle_lower
  have wc:a%2=1→0<τ→0≤ H:=by
    intro odd pos
    have w:=B.wronskian_order
    rw [ite_eq_left pos] at hy
    omega
  have pol:=node_polar48 B
  unfold constantB8 betaNodeL at *
  interval_cases k <;> norm_num [jointIndicator42,betaNodeIndicator,penalty47,betaWronskianConstant,betaNodePoleAllowance] at hL h0 h3 ho pol ⊢
  · clear * - pol hh hy h0 nc ha ht hd wc even
    unfold betaD at *
    by_cases sm:a≤8
    · interval_cases a <;> split_ifs at hy <;> omega
    split_ifs at hy <;> omega
  · by_cases hard:betaD a ρ τ = -8
    · have pos:=(k1_limit42 B hard).1
      have hmid:=one rfl hard
      rw [ite_eq_left pos] at hy
      have pay:2≤ a→166628≤ credit:=fun a2=> gain (Or.inl ⟨rfl,a2⟩) (by omega) (by omega)
      clear * - nc hard pos hmid hy hd ha pay even
      unfold betaD at *
      by_cases sm:a≤8
      · interval_cases a <;> omega
      omega
    have imp:=first_contact49 B
    clear * - nc hard hL pol hh hy ht hd ha imp wc even
    unfold betaD at *
    by_cases pos:0<τ
    · rw [ite_eq_left pos] at hy
      by_cases sm:a≤8
      · interval_cases a <;> omega
      omega
    rw [ite_eq_right pos] at hy
    by_cases sm:a≤14
    · interval_cases a <;> omega
    omega
  · have hi:=B.middle_high (by decide)
    by_cases hard:betaD a ρ τ=0
    · by_cases pos:0<τ
      · have hmid:=(k2_order42 B hard pos).1
        rw [ite_eq_left pos] at hy
        have pay:1≤ a→166628≤ credit:=fun a2=> gain (Or.inr ⟨rfl,a2⟩) (by omega) (by omega)
        clear * - nc hard pos hmid hy hd ha pay deep
        unfold betaD at *
        by_cases sm:a≤8
        · interval_cases a <;> omega
        omega
      have az:=zero_two47 B hard pos
      omega
    clear * - nc hard hL pol hi hy ht hd ha wc even
    unfold betaD at *
    by_cases sm:a≤8
    · interval_cases a <;> split_ifs at hy ⊢ <;> omega
    split_ifs at hy ⊢ <;> omega
  · have hi:=B.middle_high (by decide)
    have one:=simple rfl
    clear * - pol hi hy h3 nc ha ht hd one
    unfold betaD at *
    split_ifs at hy <;> omega

theorem ext_flat52_8 {a H ρ τ y θ γ m:ℤ}
    (B:BetaExteriorOrders a H ρ τ y θ γ m) (hd:8 ∣ τ)
    (hD:0≤betaD a ρ τ) (ho:τ=0→a % 2=1→1≤betaD a ρ τ)
    (he:0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2)
    (even:(a+y+ρ)%2=0):
    737180*(a%2)≤ constantB8 a H ρ τ y:=by
  have ha:=B.leading_nonnegative
  have ht:=B.numerator_nonnegative
  have hy:=B.source_order
  have hh:=B.middle_nonnegative
  have hw:=B.wronskian_order
  have pol:=ext_polar48 B
  unfold constantB8
  by_cases hard:betaD a ρ τ=0
  · by_cases pos:0<τ
    · have hmid:=(ext_order42 B hard pos).1
      have sy:=B.source_unit_at_denominator_root pos
      unfold betaD at *
      by_cases small:a≤7
      · interval_cases a <;> omega
      omega
    unfold betaD at *
    omega
  unfold betaD at *
  by_cases pos:0<τ
  · have sy:=B.source_unit_at_denominator_root pos
    by_cases odd:a%2=1
    · have hhh:1≤ H:=by omega
      by_cases sh:τ=8
      · by_cases sm:a≤8
        · interval_cases a <;> omega
        omega
      have lo:16≤τ:=by omega
      omega
    omega
  by_cases sa:a≤8
  · interval_cases a <;> omega
  omega

theorem node_flat48_16 {k:ℕ} {a H ρ τ y θ γ m:ℤ}
    (B:BetaNodeOrders k a H ρ τ y θ γ m) (hk:k≤3) (hd:16 ∣ τ)
    (hL:0≤betaNodeL k a ρ τ)
    (h0:k=0→1≤betaNodeL k a ρ τ)
    (h3:k=3→6≤betaNodeL k a ρ τ)
    (ho:τ=0→a % 2=1→1≤betaNodeL k a ρ τ)
    (simple:k=3→a=1) (one:k=1→betaD a ρ τ= -8→a+1≤ H)
    (credit:ℤ) (nc:0≤credit)
    (gain:((k=1∧2≤ a)∨(k=2∧1≤ a))→1≤ H→8≤τ→160720≤ credit):
    807280*(a%2)+penalty52 k a≤ constant16 a H ρ τ y+jointIndicator52 k+credit:=by
  have ha:=B.leading_nonnegative
  have ht:=B.numerator_order
  have hy:=B.source_order
  have hh:=B.middle_lower
  have pol:=node_polar48 B
  unfold constant16 betaNodeL at *
  interval_cases k <;> norm_num [jointIndicator52,betaNodeIndicator,penalty52,betaWronskianConstant,betaNodePoleAllowance] at hL h0 h3 ho pol ⊢
  · clear * - pol hh hy h0 nc ha ht hd
    unfold betaD at *
    split_ifs at hy <;> omega
  · by_cases hard:betaD a ρ τ = -8
    · have pos:=(k1_limit42 B hard).1
      have hmid:=one rfl hard
      rw [ite_eq_left pos] at hy
      have pay:2≤ a→160720≤ credit:=fun a2=> gain (Or.inl ⟨rfl,a2⟩) (by omega) (by omega)
      clear * - nc hard pos hmid hy hd ha pay
      unfold betaD at *
      by_cases sm:a≤8
      · interval_cases a <;> omega
      omega
    have imp:=first_contact49 B
    clear * - nc hard hL pol hh hy ht hd ha imp
    unfold betaD at *
    by_cases pos:0<τ
    · rw [ite_eq_left pos] at hy
      by_cases sm:a≤8
      · interval_cases a <;> omega
      omega
    rw [ite_eq_right pos] at hy
    by_cases sm:a≤14
    · interval_cases a <;> omega
    omega
  · have hi:=B.middle_high (by decide)
    by_cases hard:betaD a ρ τ=0
    · by_cases pos:0<τ
      · have hmid:=(k2_order42 B hard pos).1
        rw [ite_eq_left pos] at hy
        have pay:1≤ a→160720≤ credit:=fun a2=> gain (Or.inr ⟨rfl,a2⟩) (by omega) (by omega)
        clear * - nc hard pos hmid hy hd ha pay
        unfold betaD at *
        by_cases sm:a≤8
        · interval_cases a <;> omega
        omega
      have az:=zero_two47 B hard pos
      omega
    clear * - nc hard hL pol hi hy ht hd ha
    unfold betaD at *
    split_ifs at hy ⊢ <;> omega
  · have hi:=B.middle_high (by decide)
    have one:=simple rfl
    clear * - pol hi hy h3 nc ha ht hd one
    unfold betaD at *
    split_ifs at hy <;> omega

theorem ext_flat48_16 {a H ρ τ y θ γ m:ℤ}
    (B:BetaExteriorOrders a H ρ τ y θ γ m) (hd:16 ∣ τ)
    (hD:0≤betaD a ρ τ) (ho:τ=0→a % 2=1→1≤betaD a ρ τ)
    (he:0<τ→ betaD a ρ τ=0→ a%2=1→ρ≤-2)
    (even:(a+y+ρ)%2=0):
    807280*(a%2)≤ constant16 a H ρ τ y:=by
  have ha:=B.leading_nonnegative
  have ht:=B.numerator_nonnegative
  have hy:=B.source_order
  have hh:=B.middle_nonnegative
  have hw:=B.wronskian_order
  have pol:=ext_polar48 B
  unfold constant16
  by_cases hard:betaD a ρ τ=0
  · by_cases pos:0<τ
    · have hmid:=(ext_order42 B hard pos).1
      have sy:=B.source_unit_at_denominator_root pos
      unfold betaD at *
      by_cases small:a≤7
      · interval_cases a <;> omega
      omega
    unfold betaD at *
    omega
  unfold betaD at *
  by_cases pos:0<τ
  · have sy:=B.source_unit_at_denominator_root pos
    by_cases odd:a%2=1
    · have hhh:1≤ H:=by omega
      omega
    omega
  by_cases sa:a≤8
  · interval_cases a <;> omega
  omega

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
