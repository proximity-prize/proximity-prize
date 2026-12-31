import ProximityPrize.SubmissionLower.PrefixReserve
import ProximityPrize.SubmissionLower.NarrowFull
import ProximityPrize.SubmissionLower.PrefixRoute7117
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Iris71.Certificate.Corridor
open Finset Iris71.Certificate
theorem ticketFrom256 {M m g : ℕ} {L : Layers (value M)}
    (hp : Reserve L 256 (m-53775) 0)
    (h : 254*(g+215100)+1024*2608804 ≤ 254*(4*m)) :
    Reserve L 254 2608804 g := by
  have h' : (256:ℚ)*(254*value (g+215100)+1024*value 2608804) ≤
      254*(256*value (0+215100)+1024*value (m-53775)) := by
    have h₀ : (256:ℕ)*(254*(g+215100)+1024*2608804) ≤
        254*(256*(0+215100)+1024*(m-53775)) := by
      apply le_trans (Nat.mul_le_mul_left 256 h)
      calc
        _ = 254*(1024*m) := by ring
        _ ≤ 254*(1024*((m-53775)+53775)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (show m ≤ m-53775+53775 by omega))
        _ = _ := by ring
    have h₁ : (256:ℚ)*(254*(g+215100)+1024*2608804) ≤
        254*(256*(0+215100)+1024*↑(m-53775 : ℕ)) := by exact_mod_cast h₀
    unfold value rat
    push_cast
    linarith only [h₁]
  unfold Reserve at hp ⊢
  push_cast at hp ⊢
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 256 by norm_num)
  have hs : (254:ℚ) * ∑ i ∈ range L.n, min (256:ℚ) (1024 * L.R i) ≤
      256 * ∑ i ∈ range L.n, min (254:ℚ) (1024 * L.R i) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hr := L.lower i (mem_range.mp hi)
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 256)]
    exact le_min (by linarith only [min_le_left (256:ℚ) (1024*L.R i)])
      (by linarith only [hr,min_le_right (256:ℚ) (1024*L.R i)])
  rw [←mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right h' L.pos.le)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℚ) ≤ 254)).trans hs
end Iris71.Certificate.Corridor

namespace Iris71.Certificate.Corridor
open Iris71.Certificate.Ribbon.Store
variable {M m g : ℕ} {L : Layers (value M)}
private theorem cutEq (hm : 53775 ≤ m) :
    1024*m = 256*(0+215100)+1024*(m-53775) := by
  have hh := congrArg (fun x : ℕ => 1024*x) (Nat.sub_add_cancel hm)
  rw [← show 1024*(m-53775+53775) = 1024*m from hh] 
  ring
private theorem inFees : available feesNarrow5 254 2608804 := by unfold available; decide +kernel
theorem selectorYes (hm : 53775 ≤ m) (hmM : m ≤ M)
    (hg : 254*(g+215100)+1024*2608804 ≤ 254*(4*m))
    (h : Reserve L 256 (m-53775) 0) :
    Ticketed L (available feesNarrow5) g ∧ (Band.mk 0 2048 m).Covers L := by
  have hb := Band.fromReserve (M:=M) (k:=256) (m:=m) h hmM (cutEq hm).le
  exact ⟨⟨254,2608804,inFees,ticketFrom256 h hg⟩,hb⟩

theorem selectorNo (hm : 53775 ≤ m) (hmM : m ≤ M)
    (h : ¬ Reserve L 256 (m-53775) 0) :
    PrefixAtMost L 256 m ∧ (Band.mk 2048 8192 (M-m)).Covers L := by
  have hb : 1024*(M-m)+256*(0+215100)+1024*(m-53775) ≤ 1024*M := by
    rw [add_assoc, ←cutEq hm, ←Nat.left_distrib, Nat.sub_add_cancel hmM]
  exact ⟨PrefixAtMost.ofRefusal hm h,Band.fromRefusal (M:=M) (k:=256) (m:=M-m) (by decide) h hb⟩
end Iris71.Certificate.Corridor
