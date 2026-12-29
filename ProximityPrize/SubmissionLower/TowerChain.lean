import ProximityPrize.SubmissionLower.TowerCells0
import ProximityPrize.SubmissionLower.TowerCells1
import ProximityPrize.SubmissionLower.TowerCells2
import ProximityPrize.SubmissionLower.TowerCells3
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

def run0 : Cuts := base 14994 28867 29988 (by decide)
theorem fee0 : bill 144500 63000 run0 182703 107381 = 21285270815761997620369 := by
  have hc : 107381+63000 ≤ 144500+28867+1 := by decide
  rw [run0,billBase,longFee0,no_tail hc,Nat.add_zero]
theorem vol0 : volume 144500 63000 run0 182703 132078 (107381*178324) = 5612471893006772311725201652 := by
  rw [run0,volumeBase,longVolume0]

def run1 : Cuts := plus run0 15561 28048 31122 (by decide) (by decide) (by decide) (by decide)
theorem fee1 : bill 144500 63000 run1 182703 107381 = 21828085218033620773707 := by
  exact longSolve run0 run1 15561 28048 31122 14994 29988
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee0 longFee1 longFee2 (by decide +kernel)
theorem vol1 : volume 144500 63000 run1 182703 132078 (107381*178324) = 5757638539428224746802254876 := by
  exact volumeSolve run0 run1 15561 28048 31122 14994 29988
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol0 longVolume1 longVolume2 (by decide +kernel)

def run2 : Cuts := plus run1 16141 27174 32283 (by decide) (by decide) (by decide) (by decide)
theorem fee2 : bill 144500 63000 run2 182703 107381 = 22280785396851511998106 := by
  exact longSolve run1 run2 16141 27174 32283 15561 31122
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee1 longFee3 longFee4 (by decide +kernel)
theorem vol2 : volume 144500 63000 run2 182703 132078 (107381*178324) = 5878354243736815114285275712 := by
  exact volumeSolve run1 run2 16141 27174 32283 15561 31122
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol1 longVolume3 longVolume4 (by decide +kernel)

def run3 : Cuts := plus run2 16737 26228 33474 (by decide) (by decide) (by decide) (by decide)
theorem fee3 : bill 144500 63000 run3 182703 107381 = 22646086229196926206876 := by
  exact longSolve run2 run3 16737 26228 33474 16141 32283
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee2 longFee5 longFee6 (by decide +kernel)
theorem vol3 : volume 144500 63000 run3 182703 132078 (107381*178324) = 5975452861929838631491393260 := by
  exact volumeSolve run2 run3 16737 26228 33474 16141 32283
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol2 longVolume5 longVolume6 (by decide +kernel)

def run4 : Cuts := plus run3 16937 25525 33875 (by decide) (by decide) (by decide) (by decide)
theorem fee4 : bill 144500 63000 run4 182703 107381 = 22748103460825403894742 := by
  exact longSolve run3 run4 16937 25525 33875 16737 33474
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee3 longFee7 longFee8 (by decide +kernel)
theorem vol4 : volume 144500 63000 run4 182703 132078 (107381*178324) = 6002506284059020792235917670 := by
  exact volumeSolve run3 run4 16937 25525 33875 16737 33474
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol3 longVolume7 longVolume8 (by decide +kernel)

def run5 : Cuts := plus run4 18401 25200 36802 (by decide) (by decide) (by decide) (by decide)
theorem fee5 : bill 144500 63000 run5 182703 107381 = 23254031986883352006751 := by
  exact longSolve run4 run5 18401 25200 36802 16937 33875
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee4 longFee9 longFee10 (by decide +kernel)
theorem vol5 : volume 144500 63000 run5 182703 132078 (107381*178324) = 6135971830974078660655665318 := by
  exact volumeSolve run4 run5 18401 25200 36802 16937 33875
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol4 longVolume9 longVolume10 (by decide +kernel)

theorem towerLarge [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144) :
    40066869804529232197931174 ≤ finrank k (vault pin msg 107381 144500 63000 63000 132078 (107381*178324)) :=
  facetBound (cutFrame:=run5) pin msg hi (by decide) fee5 vol5 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
