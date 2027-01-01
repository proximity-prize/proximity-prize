import ProximityPrize.SubmissionLower.MixCells103_0Row2
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
private theorem h1_0_0 : billStrip 1 0 0 5=2826667 := by decide+kernel
private theorem h1_0_5 : billStrip 1 0 5 5=2668944 := by decide+kernel
private theorem h1_0_10 : billStrip 1 0 10 6=3007499 := by decide+kernel
private theorem h1_0_16 : billStrip 1 0 16 7=3222990 := by decide+kernel
private theorem h1_0_23 : billStrip 1 0 23 10=4009240 := by decide+kernel
private theorem h1_0_33 : billStrip 1 0 33 17=3326851 := by decide+kernel
theorem portion_1_0 : good1 0 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_0_0 (strip_join h1_0_5 (strip_join h1_0_10 (strip_join h1_0_16 (strip_join h1_0_23 h1_0_33)))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_1_0 : billStrip 1 1 0 5=2807897 := by decide+kernel
private theorem h1_1_5 : billStrip 1 1 5 5=2644774 := by decide+kernel
private theorem h1_1_10 : billStrip 1 1 10 6=2969821 := by decide+kernel
private theorem h1_1_16 : billStrip 1 1 16 8=3588677 := by decide+kernel
private theorem h1_1_24 : billStrip 1 1 24 12=4390618 := by decide+kernel
private theorem h1_1_36 : billStrip 1 1 36 13=1908470 := by decide+kernel
theorem portion_1_1 : good1 1 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_1_0 (strip_join h1_1_5 (strip_join h1_1_10 (strip_join h1_1_16 (strip_join h1_1_24 h1_1_36)))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_2_0 : billStrip 1 2 0 5=2788567 := by decide+kernel
private theorem h1_2_5 : billStrip 1 2 5 6=3122656 := by decide+kernel
private theorem h1_2_11 : billStrip 1 2 11 7=3346379 := by decide+kernel
private theorem h1_2_18 : billStrip 1 2 18 9=3784700 := by decide+kernel
private theorem h1_2_27 : billStrip 1 2 27 20=4517862 := by decide+kernel
theorem portion_1_2 : good1 2 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_2_0 (strip_join h1_2_5 (strip_join h1_2_11 (strip_join h1_2_18 h1_2_27))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

end Aster71.Contact.Mix.Quota.quartic
