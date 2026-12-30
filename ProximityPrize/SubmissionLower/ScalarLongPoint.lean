import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.ScalarLongReserve
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Bevel.Tilt.Stair.Scalar7116
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem longVolume6 : Tilt.volume 144500 63000 16141 26228 32283 182703 131071 (107381*178315) = 5888822741033060406610611487 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longVolume7 : Tilt.volume 144500 63000 16937 25525 33875 182703 131071 (107381*178315) = 5979058629015970382526205486 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longVolume8 : Tilt.volume 144500 63000 16737 25525 33474 182703 131071 (107381*178315) = 5951719088388436957374822431 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longVolume3 : Tilt.volume 144500 63000 16141 27174 32283 182703 131071 (107381*178315) = 5920513486472602841276858082 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longVolume4 : Tilt.volume 144500 63000 15561 27174 31122 182703 131071 (107381*178315) = 5798503484526484092598443058 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longVolume5 : Tilt.volume 144500 63000 16737 26228 33474 182703 131071 (107381*178315) = 5986954134189204339808824395 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longVolume0 : Tilt.volume 144500 63000 14994 28867 29988 182703 131071 (107381*178315) = 5673807934409510715630728714 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longVolume1 : Tilt.volume 144500 63000 15561 28048 31122 182703 131071 (107381*178315) = 5814705786221655498521064305 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longVolume2 : Tilt.volume 144500 63000 14994 28048 29988 182703 131071 (107381*178315) = 5667970679343746188867142669 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longVolume9 : Tilt.volume 144500 63000 18401 25200 36802 182703 131071 (107381*178315) = 6094232080031154512483106765 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longVolume10 : Tilt.volume 144500 63000 16937 25200 33875 182703 131071 (107381*178315) = 5959367153866609891048823611 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem vol0 : volume 144500 63000 run0 182703 131071 (107381*178315) = 5673807934409510715630728714 := by
  rw [run0,volumeBase,longVolume0]

theorem vol1 : volume 144500 63000 run1 182703 131071 (107381*178315) = 5820543041287420025284650350 := by
  exact volumeSolve run0 run1 15561 28048 31122 14994 29988
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol0 longVolume1 longVolume2 (by decide +kernel)

theorem vol2 : volume 144500 63000 run2 182703 131071 (107381*178315) = 5942553043233538773963065374 := by
  exact volumeSolve run1 run2 16141 27174 32283 15561 31122
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol1 longVolume3 longVolume4 (by decide +kernel)

theorem vol3 : volume 144500 63000 run3 182703 131071 (107381*178315) = 6040684436389682707161278282 := by
  exact volumeSolve run2 run3 16737 26228 33474 16141 32283
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol2 longVolume5 longVolume6 (by decide +kernel)

theorem vol4 : volume 144500 63000 run4 182703 131071 (107381*178315) = 6068023977017216132312661337 := by
  exact volumeSolve run3 run4 16937 25525 33875 16737 33474
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol3 longVolume7 longVolume8 (by decide +kernel)

theorem vol5 : volume 144500 63000 run5 182703 131071 (107381*178315) = 6202888903181760753746944491 := by
  exact volumeSolve run4 run5 18401 25200 36802 16937 33875
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol4 longVolume9 longVolume10 (by decide +kernel)

theorem towerLarge [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144) :
    106983942012211325289210347 ≤ finrank k (vault pin msg 107381 144500 63000 63000 131071 (107381*178315)) :=
  facetBound (cutFrame:=run5) pin msg hi (by decide) fee5 vol5 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair.Scalar7116
end
