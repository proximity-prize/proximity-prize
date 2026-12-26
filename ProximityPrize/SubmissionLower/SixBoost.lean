import ProximityPrize.SubmissionLower.Bentmix6_12
import ProximityPrize.SubmissionLower.SixSlit
import ProximityPrize.SubmissionLower.SixResidual
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
theorem pair_first6x11_5_6_climb : JointPlan 11 6 161000000000000000 6 5 4755000000000000 :=
  planned (x:=13386251654) (y:=4739537637) route11_17_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x11_5_7_climb : JointPlan 11 6 161000000000000000 7 5 4755000000000000 :=
  planned (x:=13380114022) (y:=4569251473) route11_18_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x11_5_8_climb : JointPlan 11 6 161000000000000000 8 5 4755000000000000 :=
  planned (x:=13373976391) (y:=4458965310) route11_19_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x12_5_6_climb : JointPlan 12 6 164000000000000000 6 5 4585000000000000 :=
  planned (x:=13380114022) (y:=4569251473) route11_18_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x12_5_7_climb : JointPlan 12 6 164000000000000000 7 5 4585000000000000 :=
  planned (x:=13373976391) (y:=4458965310) route11_19_paid (by decide +kernel) (by decide +kernel)
end Aster71.Swell
end

noncomputable section
namespace Aster71.Biv
open Contact

def nearTwinData : List TwinStep := [
  ⟨2165136,5123,2139,3938,12,149,1,414393,54118328085374⟩,
  ⟨3210876,4299,2139,3365,11,152,1,320690,42685303045015⟩]

theorem nearTwin : TwinPlan 12 6 13440000000000000 186 79 :=
  twinTest.sound (xs:=nearTwinData) (by decide +kernel)
end Aster71.Biv
end

noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
theorem bill_step11 : Bill 11 6 169800000000000000 161000000000000000 := by
  refine ⟨climb11,186,80,[⟨6,5,4755000000000000,Or.inl Swell.pair_first6x11_5_6_climb⟩,⟨7,5,4755000000000000,Or.inl Swell.pair_first6x11_5_7_climb⟩,⟨8,5,4755000000000000,Or.inl Swell.pair_first6x11_5_8_climb⟩],
    via [1259298329245188620288, 300239975157760, 0],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.twin_6_11⟩,Passclimb11.valid,via_ok _,?_⟩
  decide +kernel

theorem bill_step12 : Bill 12 6 172800000000000000 164000000000000000 := by
  refine ⟨climb12,186,79,[⟨6,5,4585000000000000,Or.inl Swell.pair_first6x12_5_6_climb⟩,⟨7,5,4585000000000000,Or.inl Swell.pair_first6x12_5_7_climb⟩],
    via [78706164269521960960, 18764998447104, 65536],Or.inr ⟨by decide,by decide,13440000000000000,by decide,Biv.nearTwin⟩,
    ⟨Passclimb12.valid.globalCheck,fun b u hu hb ha hv hl =>
      Passclimb12.valid.charge b u hu hb ha (hv.trans (show 79 ≤ 80 by decide)) hl⟩,
    via_ok _,?_⟩
  decide +kernel

end Aster71.Tests
end
