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

theorem longFee0 : Tilt.bill 144500 63000 14994 28867 29988 182703 107381 = 21285270815761997620369 + Hinge.correction 144500 63000 28867 107381 := by
  have hg : Guards 144500 63000 14994 28867 29988 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 14994 28867 29988 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21285270815761997620369) (C:=1672843308629971197909) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume0 : Tilt.volume 144500 63000 14994 28867 29988 182703 132078 (107381*178324) = 5612471893006772311725201652 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem longFee1 : Tilt.bill 144500 63000 15561 28048 31122 182703 107381 = 21806181245951054580633 + Hinge.correction 144500 63000 28048 107381 := by
  have hg : Guards 144500 63000 15561 28048 31122 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15561 28048 31122 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21806181245951054580633) (C:=1253622389426267292318) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume1 : Tilt.volume 144500 63000 15561 28048 31122 182703 132078 (107381*178324) = 5751868103065754613875792896 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem longFee2 : Tilt.bill 144500 63000 14994 28048 29988 182703 107381 = 21263366843679431427295 + Hinge.correction 144500 63000 28048 107381 := by
  have hg : Guards 144500 63000 14994 28048 29988 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 14994 28048 29988 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21263366843679431427295) (C:=1644192221807343787950) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume2 : Tilt.volume 144500 63000 14994 28048 29988 182703 132078 (107381*178324) = 5606701456644302178798739672 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
