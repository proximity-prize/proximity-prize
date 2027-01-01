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
private theorem h1_8_0 : billStrip 1 8 0 6=3140561 := by decide+kernel
private theorem h1_8_6 : billStrip 1 8 6 8=3682257 := by decide+kernel
private theorem h1_8_14 : billStrip 1 8 14 13=4603503 := by decide+kernel
private theorem h1_8_27 : billStrip 1 8 27 11=1530520 := by decide+kernel
theorem portion_1_8 : good1 8 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_8_0 (strip_join h1_8_6 (strip_join h1_8_14 h1_8_27)))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_9_0 : billStrip 1 9 0 7=3581565 := by decide+kernel
private theorem h1_9_7 : billStrip 1 9 7 9=3915279 := by decide+kernel
private theorem h1_9_16 : billStrip 1 9 16 21=4743635 := by decide+kernel
theorem portion_1_9 : good1 9 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_9_0 (strip_join h1_9_7 h1_9_16))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_10_0 : billStrip 1 10 0 7=3525369 := by decide+kernel
private theorem h1_10_7 : billStrip 1 10 7 10=4171685 := by decide+kernel
private theorem h1_10_17 : billStrip 1 10 17 18=3769348 := by decide+kernel
theorem portion_1_10 : good1 10 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_10_0 (strip_join h1_10_7 h1_10_17))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_11_0 : billStrip 1 11 0 8=3915452 := by decide+kernel
private theorem h1_11_8 : billStrip 1 11 8 12=4568392 := by decide+kernel
private theorem h1_11_20 : billStrip 1 11 20 14=2209665 := by decide+kernel
theorem portion_1_11 : good1 11 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_11_0 (strip_join h1_11_8 h1_11_20))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_12_0 : billStrip 1 12 0 8=3834860 := by decide+kernel
private theorem h1_12_8 : billStrip 1 12 8 13=4653674 := by decide+kernel
private theorem h1_12_21 : billStrip 1 12 21 11=1433628 := by decide+kernel
theorem portion_1_12 : good1 12 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_12_0 (strip_join h1_12_8 h1_12_21))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_13_0 : billStrip 1 13 0 9=4160543 := by decide+kernel
private theorem h1_13_9 : billStrip 1 13 9 22=4992503 := by decide+kernel
theorem portion_1_13 : good1 13 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_13_0 h1_13_9)
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h1_14_0 : billStrip 1 14 0 9=4048049 := by decide+kernel
private theorem h1_14_9 : billStrip 1 14 9 20=4446438 := by decide+kernel
theorem portion_1_14 : good1 14 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h1_14_0 h1_14_9)
  simp only [billStrip,Nat.zero_add] at he
  exact he

end Aster71.Contact.Mix.Quota.quartic
