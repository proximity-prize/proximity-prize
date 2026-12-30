import ProximityPrize.SubmissionLower.GridSums115
import ProximityPrize.SubmissionLower.TowerSeeds
set_option Elab.async false
set_option linter.all false

namespace Aster71.Bevel.Tilt
set_option maxHeartbeats 2400000
private def mt115 (x y : ℕ) := if Nat.ble x y then x else y
private theorem mt115_eq (x y : ℕ) : mt115 x y = min x y := by
  simp only [mt115, Nat.ble_eq]
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (Nat.le_of_not_ge ‹_›)).symm

private def mass115 (a w z p R L d n g : ℕ) :=
  let h := mt115 g p
  let s := mt115 R (Nat.sub w g)
  let e := mt115 (Nat.sub a g) (Nat.sub L (Nat.mul 2 g))
  let l := mt115 z (mt115 h (Nat.div s 2))
  let r := mt115 (Nat.add l 1) (Nat.sub (Nat.add s 1) h)
  let m := Nat.div (Nat.sub
    (Nat.add (Nat.add (Nat.mul (Nat.mul 2 (Nat.add h 1)) r) (Nat.mul r (Nat.sub r 1)))
      (Nat.mul (Nat.mul 2 (Nat.add s 1)) (Nat.sub (Nat.add l 1) r)))
    (Nat.mul (Nat.mul 2 l) (Nat.add l 1))) 2
  Nat.mul m (Nat.sub (Nat.mul (Nat.add e 1) (Nat.sub n (Nat.mul d g)))
    (Nat.mul d (Nat.div (Nat.mul (Nat.add e 1) e) 2)))

private theorem mass115_eq (a w z p R L d n g : ℕ) :
    mass115 a w z p R L d n g = massAt a w z p R L d n g := by
  simp only [mass115, mt115_eq]
  rfl

private def tally115 (f : ℕ → ℕ) (s k : ℕ) : ℕ :=
  Nat.rec 0 (fun i v => Nat.add v (f (Nat.add s i))) k

private theorem tally115_eq (f : ℕ → ℕ) (s k : ℕ) :
    tally115 f s k = tally f s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tally, ← ih]; rfl

def area115 (a w z p R L d n : ℕ) :=
  let f := mass115 a w z p R L d n
  let j := Nat.div (Nat.add w 1) 256
  Nat.add (tally115 (fun i => tally115 f (Nat.mul i 256) 256) 0 j)
    (tally115 f (Nat.mul j 256) (Nat.mod (Nat.add w 1) 256))

theorem area115_eq (a w z p R L d n : ℕ) :
    rectangle (massAt a w z p R L d n) (w+1) 256 = area115 a w z p R L d n := by
  simp only [area115, tally115_eq, show mass115 a w z p R L d n = massAt a w z p R L d n
    from funext (mass115_eq a w z p R L d n)]
  rfl
end Aster71.Bevel.Tilt

section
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
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume6 : Tilt.volume 144500 63000 16141 26228 32283 182703 132078 (107381*178315) = 5824513708895994781128364101 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee7 : Tilt.bill 144500 63000 16937 25525 33875 182703 107381 = 22417987286513289591285 + Hinge.correction 144500 63000 25525 107381 := by
  have hg : Guards 144500 63000 16937 25525 33875 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16937 25525 33875 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22417987286513289591285) (C:=522322230115101929790) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume7 : Tilt.volume 144500 63000 16937 25525 33875 182703 132078 (107381*178315) = 5913816246054494201815336163 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee8 : Tilt.bill 144500 63000 16737 25525 33474 182703 107381 = 22315970054884811903419 + Hinge.correction 144500 63000 25525 107381 := by
  have hg : Guards 144500 63000 16737 25525 33474 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16737 25525 33474 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22315970054884811903419) (C:=595363481055235749576) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume8 : Tilt.volume 144500 63000 16737 25525 33474 182703 132078 (107381*178315) = 5886766105027989313049026323 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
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
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume3 : Tilt.volume 144500 63000 16141 27174 32283 182703 132078 (107381*178315) = 5855842144254339221659421636 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee4 : Tilt.bill 144500 63000 15561 27174 31122 182703 107381 = 21745722320836062005904 + Hinge.correction 144500 63000 27174 107381 := by
  have hg : Guards 144500 63000 15561 27174 31122 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15561 27174 31122 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21745722320836062005904) (C:=1226340624151460480178) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume4 : Tilt.volume 144500 63000 15561 27174 31122 182703 132078 (107381*178315) = 5735141197923053075218176734 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee5 : Tilt.bill 144500 63000 16737 26228 33474 182703 107381 = 22446144451442581317754 + Hinge.correction 144500 63000 26228 107381 := by
  have hg : Guards 144500 63000 16737 26228 33474 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16737 26228 33474 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22446144451442581317754) (C:=611943982788203550161) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume5 : Tilt.volume 144500 63000 16737 26228 33474 182703 132078 (107381*178315) = 5921600511726829078858585115 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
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
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume0 : Tilt.volume 144500 63000 14994 28867 29988 182703 132078 (107381*178315) = 5611778016823952654875980052 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee1 : Tilt.bill 144500 63000 15561 28048 31122 182703 107381 = 21806181245951054580633 + Hinge.correction 144500 63000 28048 107381 := by
  have hg : Guards 144500 63000 15561 28048 31122 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15561 28048 31122 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21806181245951054580633) (C:=1253622389426267292318) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume1 : Tilt.volume 144500 63000 15561 28048 31122 182703 132078 (107381*178315) = 5751157138131569641772223895 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee2 : Tilt.bill 144500 63000 14994 28048 29988 182703 107381 = 21263366843679431427295 + Hinge.correction 144500 63000 28048 107381 := by
  have hg : Guards 144500 63000 14994 28048 29988 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 14994 28048 29988 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21263366843679431427295) (C:=1644192221807343787950) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume2 : Tilt.volume 144500 63000 14994 28048 29988 182703 132078 (107381*178315) = 5606008318898290072480028767 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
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
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume9 : Tilt.volume 144500 63000 18401 25200 36802 182703 132078 (107381*178315) = 6027797529169738762451299515 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee10 : Tilt.bill 144500 63000 16937 25200 33875 182703 107381 = 22345441863839620581870 + Hinge.correction 144500 63000 25200 107381 := by
  have hg : Guards 144500 63000 16937 25200 33875 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16937 25200 33875 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22345441863839620581870) (C:=514138273255997559225) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume10 : Tilt.volume 144500 63000 16937 25200 33875 182703 132078 (107381*178315) = 5894348088240387641096712413 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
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
theorem vol0 : volume 144500 63000 run0 182703 132078 (107381*178315) = 5611778016823952654875980052 := by
  rw [run0,volumeBase,longVolume0]

def run1 : Cuts := plus run0 15561 28048 31122 (by decide) (by decide) (by decide) (by decide)
theorem fee1 : bill 144500 63000 run1 182703 107381 = 21828085218033620773707 := by
  exact longSolve run0 run1 15561 28048 31122 14994 29988
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee0 longFee1 longFee2 (by decide +kernel)
theorem vol1 : volume 144500 63000 run1 182703 132078 (107381*178315) = 5756926836057232224168175180 := by
  exact volumeSolve run0 run1 15561 28048 31122 14994 29988
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol0 longVolume1 longVolume2 (by decide +kernel)

def run2 : Cuts := plus run1 16141 27174 32283 (by decide) (by decide) (by decide) (by decide)
theorem fee2 : bill 144500 63000 run2 182703 107381 = 22280785396851511998106 := by
  exact longSolve run1 run2 16141 27174 32283 15561 31122
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee1 longFee3 longFee4 (by decide +kernel)
theorem vol2 : volume 144500 63000 run2 182703 132078 (107381*178315) = 5877627782388518370609420082 := by
  exact volumeSolve run1 run2 16141 27174 32283 15561 31122
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol1 longVolume3 longVolume4 (by decide +kernel)

def run3 : Cuts := plus run2 16737 26228 33474 (by decide) (by decide) (by decide) (by decide)
theorem fee3 : bill 144500 63000 run3 182703 107381 = 22646086229196926206876 := by
  exact longSolve run2 run3 16737 26228 33474 16141 32283
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee2 longFee5 longFee6 (by decide +kernel)
theorem vol3 : volume 144500 63000 run3 182703 132078 (107381*178315) = 5974714585219352668339641096 := by
  exact volumeSolve run2 run3 16737 26228 33474 16141 32283
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol2 longVolume5 longVolume6 (by decide +kernel)

def run4 : Cuts := plus run3 16937 25525 33875 (by decide) (by decide) (by decide) (by decide)
theorem fee4 : bill 144500 63000 run4 182703 107381 = 22748103460825403894742 := by
  exact longSolve run3 run4 16937 25525 33875 16737 33474
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee3 longFee7 longFee8 (by decide +kernel)
theorem vol4 : volume 144500 63000 run4 182703 132078 (107381*178315) = 6001764726245857557105950936 := by
  exact volumeSolve run3 run4 16937 25525 33875 16737 33474
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol3 longVolume7 longVolume8 (by decide +kernel)

def run5 : Cuts := plus run4 18401 25200 36802 (by decide) (by decide) (by decide) (by decide)
theorem fee5 : bill 144500 63000 run5 182703 107381 = 23254031986883352006751 := by
  exact longSolve run4 run5 18401 25200 36802 16937 33875
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee4 longFee9 longFee10 (by decide +kernel)
theorem vol5 : volume 144500 63000 run5 182703 132078 (107381*178315) = 6135214167175208678460538038 := by
  exact volumeSolve run4 run5 18401 25200 36802 16937 33875
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol4 longVolume9 longVolume10 (by decide +kernel)

theorem towerLarge [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144) :
    39309206005659250002803894 ≤ finrank k (vault pin msg 107381 144500 63000 63000 132078 (107381*178315)) :=
  facetBound (cutFrame:=run5) pin msg hi (by decide) fee5 vol5 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

def cuttowerSmall : Cuts := ⟨840,955,1320,1481,1680,1910,by decide,by decide,by decide,by decide⟩

theorem towerSmallVolumeA : Tilt.volume 7619 3284 840 1481 1680 9622 132078 (5656*178315-0) = 2328160071274238908742 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem towerSmallVolumeB : Tilt.volume 7619 3284 955 1320 1910 9622 132078 (5656*178315-0) = 2389666679893404363226 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem towerSmallVolumeI : Tilt.volume 7619 3284 840 1320 1680 9622 132078 (5656*178315-0) = 2289344802511568539682 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem towerSmallVolume : volume 7619 3284 cuttowerSmall 9622 132078 (5656*178315-0) = 2428481948656074732286 := by
  have h := volumeSplit 7619 3284 cuttowerSmall 9622 132078 (5656*178315-0)
  rw [show cuttowerSmall.z = 840 from rfl,show cuttowerSmall.zBound = 955 from rfl,
    show cuttowerSmall.p = 1320 from rfl,show cuttowerSmall.P = 1481 from rfl,
    show cuttowerSmall.r = 1680 from rfl,show cuttowerSmall.R = 1910 from rfl,
    towerSmallVolumeA,towerSmallVolumeB,towerSmallVolumeI] at h
  exact splitSolve h (by decide +kernel)

theorem towerSmallFee5656A : Tilt.bill 7619 3284 840 1481 1680 9622 5656 = 8828102351078527 := by
  have hg : Guards 7619 3284 840 1481 1680 1281 5656 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 840 1481 1680 5656 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=8828102351078527) (C:=369548323360783) hg hr (by decide) (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5656B : Tilt.bill 7619 3284 955 1320 1910 9622 5656 = 9061630766044181 := by
  have hg : Guards 7619 3284 955 1320 1910 1281 5656 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 955 1320 1910 5656 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=9061630766044181) (C:=63934959467082) hg hr (by decide) (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5656I : Tilt.bill 7619 3284 840 1320 1680 9622 5656 = 8682458343698355 := by
  have hg : Guards 7619 3284 840 1320 1680 1281 5656 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 840 1320 1680 5656 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=8682458343698355) (C:=335543245732737) hg hr (by decide) (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5656 : bill 7619 3284 cuttowerSmall 9622 5656 = 9207274773424353 := by
  have h := billSplit 7619 3284 cuttowerSmall 9622 5656
  rw [show cuttowerSmall.z = 840 from rfl,show cuttowerSmall.zBound = 955 from rfl,
    show cuttowerSmall.p = 1320 from rfl,show cuttowerSmall.P = 1481 from rfl,
    show cuttowerSmall.r = 1680 from rfl,show cuttowerSmall.R = 1910 from rfl,
    towerSmallFee5656A,towerSmallFee5656B,towerSmallFee5656I] at h
  exact splitSolve h (by decide +kernel)

theorem towerSmall [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144) :
    14850110451521139454 ≤ finrank k (vault pin msg 5656 7619 3284 3284 132078 (5656*178315)) :=
  facetBound (cutFrame:=cuttowerSmall) pin msg hi (by decide) towerSmallFee5656 towerSmallVolume (by decide +kernel)

end Aster71.Bevel.Tilt.Mix
end
end
