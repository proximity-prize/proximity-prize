import ProximityPrize.SubmissionBinaryLower.BetaLog41
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaGeometricRows6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0RootLedger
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

def betaNodeIndicator (k : ℕ) : ℤ :=
  if k = 0 then 13 else if k = 1 then 8 else if k = 3 then -10 else 0

def betaD (a ρ τ : ℤ) : ℤ := 8 * a + 20 * ρ - 8 * τ

def betaNodeL (k : ℕ) (a ρ τ : ℤ) : ℤ := betaD a ρ τ + betaNodeIndicator k

/-- Count a logarithmic derivative on positive numerator roots, with a separate
flat alternative that excludes the expensive exterior parity. -/
def jointIndicator41 (k : ℕ) : ℤ :=
  if k = 0 then 1900 else if k = 1 then 1076 else if k = 3 then -1088 else 0

theorem joint_node41 {k : ℕ} {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaNodeOrders k a H ρ τ y θ γ m) (hk : k ≤ 3) (hd : 8 ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ)
    (more : bonus=betaD a ρ τ+8*τ ∨ ∃ φ : ℤ, bonus=8*H+3*φ ∧ -((a+y+ρ)%2)≤φ ∧
       (y=1→a≤5→0≤ρ→2*ρ≤τ→8≤τ→m≤2*τ-ρ-1→4*τ-2*ρ-a-6≤4*φ)) :
    179*(a%2) ≤ 135*betaD a ρ τ + 135*y + bonus + jointIndicator41 k := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hy := B.source_order
  have hh := B.middle_lower
  have hhigh := B.middle_high
  have hp := B.off_numerator_pole
  have hwr := B.wronskian_order
  have hc := B.middle_wronskian_contact
  have hγ := B.determinant_order
  have pole := B.plane_pole
  have hmin : betaContactConstant k ≤ a+3+y+4*ρ-8*τ ∨
      a-4*m ≤ a+3+y+4*ρ-8*τ ∨ 1+H-2*m ≤ a+3+y+4*ρ-8*τ := by
    by_contra! h
    have := (B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,h.2.1,h.2.2⟩))).1
    omega
  clear B
  unfold betaNodeL at hL h0 h3 ho
  unfold betaD at hL h0 h3 ho more ⊢
  have low : 0 ≤ y := by split_ifs at hy <;> omega
  have cost : 8*a+20*ρ-8*τ+8*τ≤bonus ∨ 8*H-3≤bonus := by
    rcases more with eq|⟨φ,eq,lo,_⟩ <;> omega
  interval_cases k <;>
    norm_num [betaNodeIndicator, jointIndicator41, betaContactConstant, betaWronskianConstant,
      betaNodePoleAllowance] at hL h0 h3 ho hhigh hp hmin hc pole ⊢
  · clear * - h0 cost ht hh low; omega
  · by_cases hard : 8*a+20*ρ-8*τ = -8
    · by_cases ht0 : τ = 0
      · have : ρ < 0 := by omega
        have cap := hp ht0 this
        omega
      rw [ite_eq_left (by omega : 0<τ)] at hy
      have b : a-1 ≤ H := by rcases hmin with h|h|h <;> omega
      clear * - hard hy ha ht ht0 hd b more hγ pole
      rcases more with eq|⟨φ,eq,lo,extra⟩
      · omega
      by_cases sm : a≤5
      · have hi := extra hy sm (by omega) (by omega) (by omega) (by omega)
        clear * - hi hard b ht ht0 hd ha sm eq hy
        rw [hard,hy,eq]
        interval_cases a <;> norm_num at * <;> omega
      have even : ρ%2=0 := by omega
      clear * - even hard b lo sm eq hy
      by_cases odd : a%2=1
      · have : 0≤φ := by omega
        omega
      omega
    · clear * - hard hL cost ht hh low; omega
  · by_cases hard : 8*a+20*ρ-8*τ = 0
    · rcases more with eq|⟨φ,eq,lo,extra⟩
      · by_cases ht0 : τ=0 <;> omega
      have even : ρ%2=0 := by omega
      by_cases ht0 : τ=0
      · omega
      rw [ite_eq_left (by omega : 0<τ)] at hy
      have b : a+1 ≤ H := by rcases hmin with h|h|h <;> omega
      clear * - hard hy ha ht ht0 hd b hγ pole eq lo extra
      by_cases sm : a≤3
      · have hi := extra hy (by omega) (by omega) (by omega) (by omega) (by omega)
        clear * - hi hard b ht ht0 hd ha sm eq hy
        rw [hard,hy,eq]
        interval_cases a <;> norm_num at * <;> omega
      omega
    · clear * - hard hL cost ht hh low; omega
  · clear * - h3 cost ht hh low; omega

theorem joint_ext41 {a H ρ τ y θ γ m bonus : ℤ}
    (B : BetaExteriorOrders a H ρ τ y θ γ m) (hd : 8 ∣ τ)
    (hD : 0 ≤ betaD a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (more : (bonus=betaD a ρ τ+8*τ ∧ (a+y+ρ)%2=0) ∨
      8*H-3*((a+y+ρ)%2)≤bonus) :
    179*(a%2) ≤ 135*betaD a ρ τ + 135*y + bonus := by
  have ha := B.leading_nonnegative
  have ht := B.numerator_nonnegative
  have hy := B.source_order
  have hh := B.middle_nonnegative
  unfold betaD at hD ho more ⊢
  by_cases hard : 8*a+20*ρ-8*τ=0
  · have even : ρ%2=0 := by omega
    by_cases odd : a%2=1
    · have hpos : 0 < τ := by omega
      have src := B.source_unit_at_denominator_root hpos
      have hwr := B.wronskian_order
      have hc := B.middle_wronskian_contact
      have det := B.determinant_order
      have pole := B.plane_pole
      have hm : 2*τ - ρ ≤ m := by rcases B.minimum_alternative with h|h|h <;> omega
      have ha' : m+1 ≤ a := by
        by_contra! bad
        have par := B.leading_parity (by omega)
        omega
      by_cases h8 : τ = 8 <;> omega
    · omega
  · omega

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
