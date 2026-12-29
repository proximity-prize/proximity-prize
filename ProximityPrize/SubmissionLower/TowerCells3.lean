import ProximityPrize.SubmissionLower.TowerStair
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem longFee9 : Tilt.bill 144500 63000 18401 25200 36802 182703 107381 = 22851370389897568693879 + Hinge.correction 144500 63000 25200 107381 := by
  have hg : Guards 144500 63000 18401 25200 36802 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 18401 25200 36802 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22851370389897568693879) (C:=147554194686580256320) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume9 : Tilt.volume 144500 63000 18401 25200 36802 182703 132078 (107381*178324) = 6028541561403318754339383744 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem longFee10 : Tilt.bill 144500 63000 16937 25200 33875 182703 107381 = 22345441863839620581870 + Hinge.correction 144500 63000 25200 107381 := by
  have hg : Guards 144500 63000 16937 25200 33875 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16937 25200 33875 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22345441863839620581870) (C:=514138273255997559225) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume10 : Tilt.volume 144500 63000 16937 25200 33875 182703 132078 (107381*178324) = 5895076014488260885919636096 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
