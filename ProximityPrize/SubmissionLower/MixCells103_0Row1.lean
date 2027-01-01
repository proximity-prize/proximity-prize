import ProximityPrize.SubmissionLower.MixCells103_0Row2
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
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
private theorem h0_0_0 : billStrip 0 0 0 4=2330185 := by decide+kernel
private theorem h0_0_4 : billStrip 0 0 4 5=2772590 := by decide+kernel
private theorem h0_0_9 : billStrip 0 0 9 5=2627371 := by decide+kernel
private theorem h0_0_14 : billStrip 0 0 14 6=2960537 := by decide+kernel
private theorem h0_0_20 : billStrip 0 0 20 8=3608868 := by decide+kernel
private theorem h0_0_28 : billStrip 0 0 28 13=4711745 := by decide+kernel
private theorem h0_0_41 : billStrip 0 0 41 11=1327470 := by decide+kernel
theorem portion_0_0 : good0 0 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h0_0_0 (strip_join h0_0_4 (strip_join h0_0_9 (strip_join h0_0_14 (strip_join h0_0_20 (strip_join h0_0_28 h0_0_41))))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h0_1_0 : billStrip 0 1 0 4=2315867 := by decide+kernel
private theorem h0_1_4 : billStrip 0 1 4 5=2750815 := by decide+kernel
private theorem h0_1_9 : billStrip 0 1 9 6=3102802 := by decide+kernel
private theorem h0_1_15 : billStrip 0 1 15 7=3338017 := by decide+kernel
private theorem h0_1_22 : billStrip 0 1 22 10=4195997 := by decide+kernel
private theorem h0_1_32 : billStrip 0 1 32 19=3872306 := by decide+kernel
theorem portion_0_1 : good0 1 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h0_1_0 (strip_join h0_1_4 (strip_join h0_1_9 (strip_join h0_1_15 (strip_join h0_1_22 h0_1_32)))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h0_2_0 : billStrip 0 2 0 5=2860325 := by decide+kernel
private theorem h0_2_5 : billStrip 0 2 5 5=2695274 := by decide+kernel
private theorem h0_2_10 : billStrip 0 2 10 6=3030223 := by decide+kernel
private theorem h0_2_16 : billStrip 0 2 16 8=3669491 := by decide+kernel
private theorem h0_2_24 : billStrip 0 2 24 12=4526709 := by decide+kernel
private theorem h0_2_36 : billStrip 0 2 36 13=2033295 := by decide+kernel
theorem portion_0_2 : good0 2 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h0_2_0 (strip_join h0_2_5 (strip_join h0_2_10 (strip_join h0_2_16 (strip_join h0_2_24 h0_2_36)))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

end Aster71.Contact.Mix.Quota.quartic
end
section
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
private theorem h0_3_0 : billStrip 0 3 0 5=2841360 := by decide+kernel
private theorem h0_3_5 : billStrip 0 3 5 6=3183495 := by decide+kernel
private theorem h0_3_11 : billStrip 0 3 11 7=3417568 := by decide+kernel
private theorem h0_3_18 : billStrip 0 3 18 9=3878135 := by decide+kernel
private theorem h0_3_27 : billStrip 0 3 27 21=4736181 := by decide+kernel
theorem portion_0_3 : good0 3 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h0_3_0 (strip_join h0_3_5 (strip_join h0_3_11 (strip_join h0_3_18 h0_3_27))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h0_4_0 : billStrip 0 4 0 5=2821490 := by decide+kernel
private theorem h0_4_5 : billStrip 0 4 5 6=3150070 := by decide+kernel
private theorem h0_4_11 : billStrip 0 4 11 7=3362968 := by decide+kernel
private theorem h0_4_18 : billStrip 0 4 18 10=4157537 := by decide+kernel
private theorem h0_4_28 : billStrip 0 4 28 18=3735011 := by decide+kernel
theorem portion_0_4 : good0 4 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h0_4_0 (strip_join h0_4_5 (strip_join h0_4_11 (strip_join h0_4_18 h0_4_28))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h0_5_0 : billStrip 0 5 0 5=2800335 := by decide+kernel
private theorem h0_5_5 : billStrip 0 5 5 6=3113915 := by decide+kernel
private theorem h0_5_11 : billStrip 0 5 11 8=3744974 := by decide+kernel
private theorem h0_5_19 : billStrip 0 5 19 12=4603309 := by decide+kernel
private theorem h0_5_31 : billStrip 0 5 31 14=2133106 := by decide+kernel
theorem portion_0_5 : good0 5 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h0_5_0 (strip_join h0_5_5 (strip_join h0_5_11 (strip_join h0_5_19 h0_5_31))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h0_6_0 : billStrip 0 6 0 5=2777515 := by decide+kernel
private theorem h0_6_5 : billStrip 0 6 5 6=3074574 := by decide+kernel
private theorem h0_6_11 : billStrip 0 6 11 8=3669082 := by decide+kernel
private theorem h0_6_19 : billStrip 0 6 19 13=4713435 := by decide+kernel
private theorem h0_6_32 : billStrip 0 6 32 11=1327475 := by decide+kernel
theorem portion_0_6 : good0 6 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h0_6_0 (strip_join h0_6_5 (strip_join h0_6_11 (strip_join h0_6_19 h0_6_32))))
  simp only [billStrip,Nat.zero_add] at he
  exact he

private theorem h0_7_0 : billStrip 0 7 0 6=3278686 := by decide+kernel
private theorem h0_7_6 : billStrip 0 7 6 7=3453271 := by decide+kernel
private theorem h0_7_13 : billStrip 0 7 13 10=4225215 := by decide+kernel
private theorem h0_7_23 : billStrip 0 7 23 19=3872675 := by decide+kernel
theorem portion_0_7 : good0 7 := by
  refine ⟨by decide+kernel,?_⟩
  have he := (strip_join h0_7_0 (strip_join h0_7_6 (strip_join h0_7_13 h0_7_23)))
  simp only [billStrip,Nat.zero_add] at he
  exact he

end Aster71.Contact.Mix.Quota.quartic
end
