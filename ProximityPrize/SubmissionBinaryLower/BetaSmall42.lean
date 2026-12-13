import ProximityPrize.SubmissionBinaryLower.BetaKOne42
import ProximityPrize.SubmissionBinaryLower.BetaLogArithmetic41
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

def jointIndicator42 (k : ℕ) : ℤ :=
  if k = 0 then 7850000 else if k = 1 then 3934000 else if k = 3 then -4000000 else 0

def small42 (h a H ρ τ y : ℤ) := 455000*betaD a ρ τ+360000*H+
   385000*y-360000*τ+450000*max 0 (τ-h)
def constant42 (a H ρ τ y : ℤ) := 498500*betaD a ρ τ+12000*H+496500*y+16000*τ
def active42 (a H ρ τ y φ : ℤ) := 496375*betaD a ρ τ+29000*H+496375*y+9100*φ

theorem k2_order42 {a H ρ τ y θ γ m : ℤ}
    (B : BetaNodeOrders 2 a H ρ τ y θ γ m)
    (hard : betaD a ρ τ=0) (pos : 0<τ) :
    a+1≤H ∧ m≤2*τ-ρ-1 := by
  have ha := B.leading_nonnegative
  have hmid := B.middle_high (by decide)
  have hc := B.middle_wronskian_contact
  have hw := B.wronskian_order
  have hd := B.determinant_order
  have hp := B.plane_pole
  have hmin := B.third_term_alternative
  have hy : y=1 := B.source_order.trans (ite_eq_left pos)
  norm_num [betaContactConstant,betaWronskianConstant] at hc hp hmin
  unfold betaD at hard
  rcases hmin with h|h|h <;> omega

theorem k1_limit42 {a H ρ τ y θ γ m : ℤ}
    (B : BetaNodeOrders 1 a H ρ τ y θ γ m) (hard : betaD a ρ τ = -8) :
    0<τ ∧ m≤2*τ-ρ-1 := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hγ := B.determinant_order
  have hp := B.plane_pole
  have ho := B.off_numerator_pole
  norm_num [betaContactConstant,betaNodePoleAllowance] at hp ho
  unfold betaD at hard
  by_cases z : τ=0
  · have := ho z (by omega)
    omega
  omega

theorem ext_order42 {a H ρ τ y θ γ m : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hard : betaD a ρ τ=0)
    (pos : 0<τ) : a≤H ∧ (8∣τ→a%2=1→23≤a) := by
  have ha := B.leading_nonnegative
  have hmid := B.middle_nonnegative
  have hc := B.middle_wronskian_contact
  have hw := B.wronskian_order
  have hd := B.determinant_order
  have hp := B.plane_pole
  have hy := B.source_unit_at_denominator_root pos
  unfold betaD at hard
  have hm : 2*τ-ρ≤m := by rcases B.minimum_alternative with h|h|h <;> omega
  have par := B.leading_parity
  by_cases h : a<m
  · have := par h
    omega
  omega

private theorem excess42 {a ρ τ h : ℤ} (ha : 0≤a) (ht : 0≤τ)
    (level : h=1 ∨ h=2 ∨ h=4) (hd : h ∣ τ)
    (hard : betaD a ρ τ=0 ∨ betaD a ρ τ= -8) :
    2*ρ≤max 0 (τ-h) := by
  unfold betaD at hard
  rcases level with h|h|h <;> subst h <;> omega

theorem small_node42 {k : ℕ} {a H ρ τ y θ γ m h : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k≤3)
    (level : h=1 ∨ h=2 ∨ h=4) (hd : h ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (one : k=1 → betaD a ρ τ= -8 → a+1≤H) :
    657864*(a%2)≤small42 h a H ρ τ y+jointIndicator42 k := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hy := B.source_order
  have hh := B.middle_lower
  have hh4 : h≤4 := by omega
  have lo : 0≤y := by split_ifs at hy <;> omega
  unfold small42 betaNodeL at *
  interval_cases k <;> norm_num [jointIndicator42,betaNodeIndicator] at hL h0 h3 ho ⊢
  · clear * - h0 hh hh4 hy; unfold betaD at *; split_ifs at hy <;> omega
  · by_cases hard : betaD a ρ τ= -8
    · obtain ⟨pos,_⟩ := k1_limit42 B hard
      have ex := excess42 ha ht level hd (Or.inr hard)
      have := one rfl hard
      rw [ite_eq_left pos] at hy
      unfold betaD at *
      omega
    · clear * - hard hL hh hh4 hy; unfold betaD at *; split_ifs at hy <;> omega
  · have hi := B.middle_high (by decide)
    by_cases hard : betaD a ρ τ=0
    · by_cases pos : 0<τ
      · have ex := excess42 ha ht level hd (Or.inl hard)
        have hmid := (k2_order42 B hard pos).1
        rw [ite_eq_left pos] at hy
        unfold betaD at *
        by_cases rr : 0<ρ
        · rcases level with h|h|h <;> subst h <;> omega
        omega
      omega
    · clear * - hard hL hi hh4 hy; unfold betaD at *; split_ifs at hy <;> omega
  · clear * - h3 hh hh4 lo; unfold betaD at *; omega

theorem small_ext42 {a H ρ τ y θ γ m h : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (level : h=1 ∨ h=2 ∨ h=4) (hd : h ∣ τ)
    (hD : 0 ≤ betaD a ρ τ) (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0<τ→betaD a ρ τ=0→a%2=1→ρ≤-2) :
    657864*(a%2)≤small42 h a H ρ τ y := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_nonnegative
  have hy := B.source_order
  have hh := B.middle_nonnegative
  unfold small42
  by_cases hard : betaD a ρ τ=0
  · by_cases pos : 0<τ
    · have hmid := (ext_order42 B hard pos).1
      have ex := excess42 ha ht level hd (Or.inl hard)
      have heq := he pos hard
      unfold betaD at *
      omega
    omega
  unfold betaD at *
  by_cases mid : τ=4 ∧ 8*a+20*ρ-8*τ=4 ∧ a%2=1
  · have sy := B.source_unit_at_denominator_root (by omega)
    have hw := B.wronskian_order
    have hc := B.middle_wronskian_contact
    rcases B.minimum_alternative with h|h|h <;> omega
  rcases level with h|h|h <;> subst h <;> omega

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
