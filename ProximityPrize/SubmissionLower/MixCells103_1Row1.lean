import ProximityPrize.SubmissionLower.MixCells103_0Row2
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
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
private theorem h1_3_0 : billStrip 1 3 0 5=2768297 := by decide+kernel
private theorem h1_3_5 : billStrip 1 3 5 6=3088718 := by decide+kernel
private theorem h1_3_11 : billStrip 1 3 11 7=3291071 := by decide+kernel
private theorem h1_3_18 : billStrip 1 3 18 10=4050233 := by decide+kernel
private theorem h1_3_28 : billStrip 1 3 28 18=3549754 := by decide+kernel
theorem portion_1_3 : good1 3 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_3_0 (strip_join h1_3_5 (strip_join h1_3_11 (strip_join h1_3_18 h1_3_28))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_4_0 : billStrip 1 4 0 5=2746707 := by decide+kernel
private theorem h1_4_5 : billStrip 1 4 5 6=3052008 := by decide+kernel
private theorem h1_4_11 : billStrip 1 4 11 8=3661844 := by decide+kernel
private theorem h1_4_19 : billStrip 1 4 19 12=4466316 := by decide+kernel
private theorem h1_4_31 : billStrip 1 4 31 13=2008001 := by decide+kernel
theorem portion_1_4 : good1 4 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_4_0 (strip_join h1_4_5 (strip_join h1_4_11 (strip_join h1_4_19 h1_4_31))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_5_0 : billStrip 1 5 0 6=3244973 := by decide+kernel
private theorem h1_5_6 : billStrip 1 5 6 7=3435068 := by decide+kernel
private theorem h1_5_13 : billStrip 1 5 13 9=3853055 := by decide+kernel
private theorem h1_5_22 : billStrip 1 5 22 21=4586838 := by decide+kernel
theorem portion_1_5 : good1 5 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_5_0 (strip_join h1_5_6 (strip_join h1_5_13 h1_5_22)))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_6_0 : billStrip 1 6 0 6=3213381 := by decide+kernel
private theorem h1_6_6 : billStrip 1 6 6 7=3379656 := by decide+kernel
private theorem h1_6_13 : billStrip 1 6 13 10=4116677 := by decide+kernel
private theorem h1_6_23 : billStrip 1 6 23 18=3687299 := by decide+kernel
theorem portion_1_6 : good1 6 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_6_0 (strip_join h1_6_6 (strip_join h1_6_13 h1_6_23)))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_7_0 : billStrip 1 7 0 6=3178729 := by decide+kernel
private theorem h1_7_6 : billStrip 1 7 6 8=3760161 := by decide+kernel
private theorem h1_7_14 : billStrip 1 7 14 12=4527104 := by decide+kernel
private theorem h1_7_26 : billStrip 1 7 26 14=2209801 := by decide+kernel
theorem portion_1_7 : good1 7 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_7_0 (strip_join h1_7_6 (strip_join h1_7_14 h1_7_26)))
  simp only [billStrip,Nat.zero_add] at he
  exact he

end Aster71.Contact.Mix.Quota.quartic
