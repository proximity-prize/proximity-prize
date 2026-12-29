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

theorem longFee6 : Tilt.bill 144500 63000 16141 26228 32283 182703 107381 = 22080843619097167108984 + Hinge.correction 144500 63000 26228 107381 := by
  have hg : Guards 144500 63000 16141 26228 32283 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16141 26228 32283 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22080843619097167108984) (C:=874027800239912378486) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume6 : Tilt.volume 144500 63000 16141 26228 32283 182703 132078 (107381*178324) = 5825233410033335911700428488 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem longFee7 : Tilt.bill 144500 63000 16937 25525 33875 182703 107381 = 22417987286513289591285 + Hinge.correction 144500 63000 25525 107381 := by
  have hg : Guards 144500 63000 16937 25525 33875 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16937 25525 33875 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22417987286513289591285) (C:=522322230115101929790) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume7 : Tilt.volume 144500 63000 16937 25525 33875 182703 132078 (107381*178324) = 5914546633261322374323809846 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem longFee8 : Tilt.bill 144500 63000 16737 25525 33474 182703 107381 = 22315970054884811903419 + Hinge.correction 144500 63000 25525 107381 := by
  have hg : Guards 144500 63000 16737 25525 33474 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16737 25525 33474 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22315970054884811903419) (C:=595363481055235749576) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume8 : Tilt.volume 144500 63000 16737 25525 33474 182703 132078 (107381*178324) = 5887493211132140213579285436 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
