import ProximityPrize.SubmissionLower.StairPanels
/- TowerCells0 -/
set_option linter.all false
section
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
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume0 : Tilt.volume 144500 63000 14994 28867 29988 182703 132062 (107381*178315) = 5612763596447953577390454708 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

theorem longFee1 : Tilt.bill 144500 63000 15561 28048 31122 182703 107381 = 21806181245951054580633 + Hinge.correction 144500 63000 28048 107381 := by
  have hg : Guards 144500 63000 15561 28048 31122 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15561 28048 31122 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21806181245951054580633) (C:=1253622389426267292318) hg hr (by decide) (by decide) (by decide)
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume1 : Tilt.volume 144500 63000 15561 28048 31122 182703 132062 (107381*178315) = 5752166848528234362435561975 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

theorem longFee2 : Tilt.bill 144500 63000 14994 28048 29988 182703 107381 = 21263366843679431427295 + Hinge.correction 144500 63000 28048 107381 := by
  have hg : Guards 144500 63000 14994 28048 29988 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 14994 28048 29988 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21263366843679431427295) (C:=1644192221807343787950) hg hr (by decide) (by decide) (by decide)
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume2 : Tilt.volume 144500 63000 14994 28048 29988 182703 132062 (107381*178315) = 5606992825121852433812892543 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

end Aster71.Bevel.Tilt.Stair
end
end

/- TowerCells1 -/
set_option linter.all false
section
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

theorem longFee3 : Tilt.bill 144500 63000 16141 27174 32283 182703 107381 = 22198422499653953230303 + Hinge.correction 144500 63000 27174 107381 := by
  have hg : Guards 144500 63000 16141 27174 32283 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16141 27174 32283 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22198422499653953230303) (C:=900649876323945201286) hg hr (by decide) (by decide) (by decide)
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume3 : Tilt.volume 144500 63000 16141 27174 32283 182703 132062 (107381*178315) = 5856869692889386111345498084 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

theorem longFee4 : Tilt.bill 144500 63000 15561 27174 31122 182703 107381 = 21745722320836062005904 + Hinge.correction 144500 63000 27174 107381 := by
  have hg : Guards 144500 63000 15561 27174 31122 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15561 27174 31122 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21745722320836062005904) (C:=1226340624151460480178) hg hr (by decide) (by decide) (by decide)
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume4 : Tilt.volume 144500 63000 15561 27174 31122 182703 132062 (107381*178315) = 5736147947263326060598598046 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

theorem longFee5 : Tilt.bill 144500 63000 16737 26228 33474 182703 107381 = 22446144451442581317754 + Hinge.correction 144500 63000 26228 107381 := by
  have hg : Guards 144500 63000 16737 26228 33474 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16737 26228 33474 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22446144451442581317754) (C:=611943982788203550161) hg hr (by decide) (by decide) (by decide)
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume5 : Tilt.volume 144500 63000 16737 26228 33474 182703 132062 (107381*178315) = 5922638900961583799985897755 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

end Aster71.Bevel.Tilt.Stair
end
end
/- TowerCells2 -/
set_option linter.all false
section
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

theorem longFee6 : Tilt.bill 144500 63000 16141 26228 32283 182703 107381 = 22080843619097167108984 + Hinge.correction 144500 63000 26228 107381 := by
  have hg : Guards 144500 63000 16141 26228 32283 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16141 26228 32283 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22080843619097167108984) (C:=874027800239912378486) hg hr (by decide) (by decide) (by decide)
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume6 : Tilt.volume 144500 63000 16141 26228 32283 182703 132062 (107381*178315) = 5825535500866395029398191269 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

theorem longFee7 : Tilt.bill 144500 63000 16937 25525 33875 182703 107381 = 22417987286513289591285 + Hinge.correction 144500 63000 25525 107381 := by
  have hg : Guards 144500 63000 16937 25525 33875 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16937 25525 33875 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22417987286513289591285) (C:=522322230115101929790) hg hr (by decide) (by decide) (by decide)
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume7 : Tilt.volume 144500 63000 16937 25525 33875 182703 132062 (107381*178315) = 5914852867829453108360891187 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

theorem longFee8 : Tilt.bill 144500 63000 16737 25525 33474 182703 107381 = 22315970054884811903419 + Hinge.correction 144500 63000 25525 107381 := by
  have hg : Guards 144500 63000 16737 25525 33474 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16737 25525 33474 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22315970054884811903419) (C:=595363481055235749576) hg hr (by decide) (by decide) (by decide)
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume8 : Tilt.volume 144500 63000 16737 25525 33474 182703 132062 (107381*178315) = 5887798128596774975719545427 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

end Aster71.Bevel.Tilt.Stair
end
end

/- TowerCells3 -/
set_option linter.all false
section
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
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume9 : Tilt.volume 144500 63000 18401 25200 36802 182703 132062 (107381*178315) = 6028853093036454404954287515 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

theorem longFee10 : Tilt.bill 144500 63000 16937 25200 33875 182703 107381 = 22345441863839620581870 + Hinge.correction 144500 63000 25200 107381 := by
  have hg : Guards 144500 63000 16937 25200 33875 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16937 25200 33875 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22345441863839620581870) (C:=514138273255997559225) hg hr (by decide) (by decide) (by decide)
    (by rw [Pine71.Bevel.Tilt.StairPanels.packed_same]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume10 : Tilt.volume 144500 63000 16937 25200 33875 182703 132062 (107381*178315) = 5895381161775660288563677437 :=
  by
    rw [Pine71.Bevel.Tilt.StairPanels.fastVolume]
    · decide +kernel
    · unfold Pine71.Bevel.Tilt.StairPanels.Valid; decide
    · decide

end Aster71.Bevel.Tilt.Stair
end
end

