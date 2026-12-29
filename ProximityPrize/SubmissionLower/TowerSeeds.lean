import ProximityPrize.SubmissionLower.TowerQuadSeed
import ProximityPrize.SubmissionLower.TowerQuadLeft
import ProximityPrize.SubmissionLower.TowerQuadRight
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

theorem RightFee143Box0 : Tilt.bill 197 84 19 38 38 247 143 = 99247738 := by
  have hg : Guards 197 84 19 38 38 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 38 38 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=99247738) (C:=10301340) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box1 : Tilt.bill 197 84 20 37 40 247 143 = 102981894 := by
  have hg : Guards 197 84 20 37 40 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 37 40 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=102981894) (C:=7399684) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box2 : Tilt.bill 197 84 19 37 38 247 143 = 99195724 := by
  have hg : Guards 197 84 19 37 38 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 37 38 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=99195724) (C:=10085664) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box3 : Tilt.bill 197 84 20 36 41 247 143 = 104311822 := by
  have hg : Guards 197 84 20 36 41 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 41 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=104311822) (C:=5678112) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box4 : Tilt.bill 197 84 20 36 40 247 143 = 102761106 := by
  have hg : Guards 197 84 20 36 40 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 40 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=102761106) (C:=7228828) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box5 : Tilt.bill 197 84 21 35 42 247 143 = 105366579 := by
  have hg : Guards 197 84 21 35 42 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 35 42 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=105366579) (C:=4951313) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box6 : Tilt.bill 197 84 20 35 41 247 143 = 103945554 := by
  have hg : Guards 197 84 20 35 41 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 35 41 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=103945554) (C:=5505296) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box7 : Tilt.bill 197 84 21 34 43 247 143 = 105988341 := by
  have hg : Guards 197 84 21 34 43 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 43 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=105988341) (C:=3619311) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box8 : Tilt.bill 197 84 21 34 42 247 143 = 104831171 := by
  have hg : Guards 197 84 21 34 42 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 42 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=104831171) (C:=4776481) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box9 : Tilt.bill 197 84 23 33 47 281 143 = 108725996 + Hinge.correction 197 84 33 143 := by
  have hg : Guards 197 84 23 33 47 0 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 23 33 47 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=108725996) (C:=1283712) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee143Box10 : Tilt.bill 197 84 21 33 43 281 143 = 105422139 + Hinge.correction 197 84 33 143 := by
  have hg : Guards 197 84 21 33 43 0 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 33 43 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=105422139) (C:=3442407) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee143Run0 : bill 197 84 cutRight0 247 143 = 99247738 := by
  rw [cutRight0,billBase,RightFee143Box0]

theorem RightFee143Run1 : bill 197 84 cutRight1 247 143 = 103033908 := by
  exact billSolve cutRight0 cutRight1 20 37 40 19 38
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee143Run0 RightFee143Box1 RightFee143Box2 (by decide +kernel)

theorem RightFee143Run2 : bill 197 84 cutRight2 247 143 = 104584624 := by
  exact billSolve cutRight1 cutRight2 20 36 41 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee143Run1 RightFee143Box3 RightFee143Box4 (by decide +kernel)

theorem RightFee143Run3 : bill 197 84 cutRight3 247 143 = 106005649 := by
  exact billSolve cutRight2 cutRight3 21 35 42 20 41
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee143Run2 RightFee143Box5 RightFee143Box6 (by decide +kernel)

theorem RightFee143Run4 : bill 197 84 cutRight4 247 143 = 107162819 := by
  exact billSolve cutRight3 cutRight4 21 34 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee143Run3 RightFee143Box7 RightFee143Box8 (by decide +kernel)

theorem RightFee143 : bill 197 84 cutRight 247 143 = 110466676 := by
  exact adjustSolve cutRight4 cutRight 23 33 47 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=197) (w:=84) (y:=34) (m:=143)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    RightFee143Run4 RightFee143Box9 RightFee143Box10 (by decide +kernel)

theorem RightFee142Box0 : Tilt.bill 197 84 19 38 38 247 142 = 97567116 := by
  have hg : Guards 197 84 19 38 38 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 38 38 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=97567116) (C:=10124275) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box1 : Tilt.bill 197 84 20 37 40 247 142 = 101236523 := by
  have hg : Guards 197 84 20 37 40 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 37 40 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=101236523) (C:=7273214) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box2 : Tilt.bill 197 84 19 37 38 247 142 = 97516011 := by
  have hg : Guards 197 84 19 37 38 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 37 38 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=97516011) (C:=9912295) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box3 : Tilt.bill 197 84 20 36 41 247 142 = 102543547 := by
  have hg : Guards 197 84 20 36 41 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 41 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=102543547) (C:=5581322) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box4 : Tilt.bill 197 84 20 36 40 247 142 = 101019599 := by
  have hg : Guards 197 84 20 36 40 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 40 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=101019599) (C:=7105270) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box5 : Tilt.bill 197 84 21 35 42 247 142 = 103580297 := by
  have hg : Guards 197 84 21 35 42 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 35 42 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=103580297) (C:=4867185) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box6 : Tilt.bill 197 84 20 35 41 247 142 = 102183712 := by
  have hg : Guards 197 84 20 35 41 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 35 41 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=102183712) (C:=5411446) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box7 : Tilt.bill 197 84 21 34 43 247 142 = 104191653 := by
  have hg : Guards 197 84 21 34 43 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 43 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=104191653) (C:=3557989) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box8 : Tilt.bill 197 84 21 34 42 247 142 = 103054321 := by
  have hg : Guards 197 84 21 34 42 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 42 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=103054321) (C:=4695321) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box9 : Tilt.bill 197 84 23 33 47 281 142 = 106877074 + Hinge.correction 197 84 33 142 := by
  have hg : Guards 197 84 23 33 47 0 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 23 33 47 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=106877074) (C:=1262245) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee142Box10 : Tilt.bill 197 84 21 33 43 281 142 = 103629376 + Hinge.correction 197 84 33 142 := by
  have hg : Guards 197 84 21 33 43 0 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 33 43 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=103629376) (C:=3384081) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee142Run0 : bill 197 84 cutRight0 247 142 = 97567116 := by
  rw [cutRight0,billBase,RightFee142Box0]

theorem RightFee142Run1 : bill 197 84 cutRight1 247 142 = 101287628 := by
  exact billSolve cutRight0 cutRight1 20 37 40 19 38
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee142Run0 RightFee142Box1 RightFee142Box2 (by decide +kernel)

theorem RightFee142Run2 : bill 197 84 cutRight2 247 142 = 102811576 := by
  exact billSolve cutRight1 cutRight2 20 36 41 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee142Run1 RightFee142Box3 RightFee142Box4 (by decide +kernel)

theorem RightFee142Run3 : bill 197 84 cutRight3 247 142 = 104208161 := by
  exact billSolve cutRight2 cutRight3 21 35 42 20 41
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee142Run2 RightFee142Box5 RightFee142Box6 (by decide +kernel)

theorem RightFee142Run4 : bill 197 84 cutRight4 247 142 = 105345493 := by
  exact billSolve cutRight3 cutRight4 21 34 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee142Run3 RightFee142Box7 RightFee142Box8 (by decide +kernel)

theorem RightFee142 : bill 197 84 cutRight 247 142 = 108593191 := by
  exact adjustSolve cutRight4 cutRight 23 33 47 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=197) (w:=84) (y:=34) (m:=142)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    RightFee142Run4 RightFee142Box9 RightFee142Box10 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
