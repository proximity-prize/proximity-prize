import ProximityPrize.SubmissionLower.TowerFork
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

theorem RightVolumeBox0 : Tilt.volume 197 84 19 38 38 247 132078 (147*178324-132078) = 27394719979614 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox1 : Tilt.volume 197 84 20 37 40 247 132078 (147*178324-132078) = 28445768855610 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox2 : Tilt.volume 197 84 19 37 38 247 132078 (147*178324-132078) = 27380257303758 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox3 : Tilt.volume 197 84 20 36 41 247 132078 (147*178324-132078) = 28819294999524 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox4 : Tilt.volume 197 84 20 36 40 247 132078 (147*178324-132078) = 28384163949324 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox5 : Tilt.volume 197 84 21 35 42 247 132078 (147*178324-132078) = 29114663918874 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox6 : Tilt.volume 197 84 20 35 41 247 132078 (147*178324-132078) = 28716592982064 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox7 : Tilt.volume 197 84 21 34 43 247 132078 (147*178324-132078) = 29287310574684 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox8 : Tilt.volume 197 84 21 34 42 247 132078 (147*178324-132078) = 28963883539662 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox9 : Tilt.volume 197 84 23 33 47 247 132078 (147*178324-132078) = 29999841247662 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox10 : Tilt.volume 197 84 21 33 43 247 132078 (147*178324-132078) = 29081380653444 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeRun0 : volume 197 84 cutRight0 247 132078 (147*178324-132078) = 27394719979614 := by
  rw [cutRight0,volumeBase,RightVolumeBox0]

theorem RightVolumeRun1 : volume 197 84 cutRight1 247 132078 (147*178324-132078) = 28460231531466 := by
  exact volumeSolve cutRight0 cutRight1 20 37 40 19 38
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun0 RightVolumeBox1 RightVolumeBox2 (by decide +kernel)

theorem RightVolumeRun2 : volume 197 84 cutRight2 247 132078 (147*178324-132078) = 28895362581666 := by
  exact volumeSolve cutRight1 cutRight2 20 36 41 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun1 RightVolumeBox3 RightVolumeBox4 (by decide +kernel)

theorem RightVolumeRun3 : volume 197 84 cutRight3 247 132078 (147*178324-132078) = 29293433518476 := by
  exact volumeSolve cutRight2 cutRight3 21 35 42 20 41
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun2 RightVolumeBox5 RightVolumeBox6 (by decide +kernel)

theorem RightVolumeRun4 : volume 197 84 cutRight4 247 132078 (147*178324-132078) = 29616860553498 := by
  exact volumeSolve cutRight3 cutRight4 21 34 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun3 RightVolumeBox7 RightVolumeBox8 (by decide +kernel)

theorem RightVolume : volume 197 84 cutRight 247 132078 (147*178324-132078) = 30535321147716 := by
  exact volumeSolve cutRight4 cutRight 23 33 47 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun4 RightVolumeBox9 RightVolumeBox10 (by decide +kernel)

theorem RightFee147Box0 : Tilt.bill 197 84 19 38 38 247 147 = 106126233 := by
  have hg : Guards 197 84 19 38 38 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 38 38 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=106126233) (C:=11026050) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box1 : Tilt.bill 197 84 20 37 40 247 147 = 110125415 := by
  have hg : Guards 197 84 20 37 40 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 37 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=110125415) (C:=7917224) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box2 : Tilt.bill 197 84 19 37 38 247 147 = 106070493 := by
  have hg : Guards 197 84 19 37 38 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 37 38 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=106070493) (C:=10795230) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box3 : Tilt.bill 197 84 20 36 41 247 147 = 111549059 := by
  have hg : Guards 197 84 20 36 41 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 41 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=111549059) (C:=6074172) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box4 : Tilt.bill 197 84 20 36 40 247 147 = 109888791 := by
  have hg : Guards 197 84 20 36 40 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=109888791) (C:=7734440) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box5 : Tilt.bill 197 84 21 35 42 247 147 = 112677464 := by
  have hg : Guards 197 84 21 35 42 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 35 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=112677464) (C:=5295515) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box6 : Tilt.bill 197 84 20 35 41 247 147 = 111156429 := by
  have hg : Guards 197 84 20 35 41 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 35 41 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=111156429) (C:=5889316) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box7 : Tilt.bill 197 84 21 34 43 247 147 = 113341750 := by
  have hg : Guards 197 84 21 34 43 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=113341750) (C:=3870189) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box8 : Tilt.bill 197 84 21 34 42 247 147 = 112103408 := by
  have hg : Guards 197 84 21 34 42 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=112103408) (C:=5108531) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box9 : Tilt.bill 197 84 23 33 47 281 147 = 116291315 + Hinge.correction 197 84 33 147 := by
  have hg : Guards 197 84 23 33 47 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 23 33 47 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=116291315) (C:=1371510) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee147Box10 : Tilt.bill 197 84 21 33 43 281 147 = 112757722 + Hinge.correction 197 84 33 147 := by
  have hg : Guards 197 84 21 33 43 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 33 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=112757722) (C:=3681021) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee147Run0 : bill 197 84 cutRight0 247 147 = 106126233 := by
  rw [cutRight0,billBase,RightFee147Box0]

theorem RightFee147Run1 : bill 197 84 cutRight1 247 147 = 110181155 := by
  exact billSolve cutRight0 cutRight1 20 37 40 19 38
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run0 RightFee147Box1 RightFee147Box2 (by decide +kernel)

theorem RightFee147Run2 : bill 197 84 cutRight2 247 147 = 111841423 := by
  exact billSolve cutRight1 cutRight2 20 36 41 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run1 RightFee147Box3 RightFee147Box4 (by decide +kernel)

theorem RightFee147Run3 : bill 197 84 cutRight3 247 147 = 113362458 := by
  exact billSolve cutRight2 cutRight3 21 35 42 20 41
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run2 RightFee147Box5 RightFee147Box6 (by decide +kernel)

theorem RightFee147Run4 : bill 197 84 cutRight4 247 147 = 114600800 := by
  exact billSolve cutRight3 cutRight4 21 34 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run3 RightFee147Box7 RightFee147Box8 (by decide +kernel)

theorem RightFee147 : bill 197 84 cutRight 247 147 = 118134393 := by
  exact adjustSolve cutRight4 cutRight 23 33 47 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=197) (w:=84) (y:=34) (m:=147)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    RightFee147Run4 RightFee147Box9 RightFee147Box10 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
