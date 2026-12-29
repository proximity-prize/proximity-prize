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

theorem SeedVolumeBox0 : Tilt.volume 251 109 25 49 50 314 132078 (186*178324-0) = 94012225350600 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox1 : Tilt.volume 251 109 26 48 52 314 132078 (186*178324-0) = 96712237261254 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox2 : Tilt.volume 251 109 25 48 50 314 132078 (186*178324-0) = 93953042972736 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox3 : Tilt.volume 251 109 26 47 53 314 132078 (186*178324-0) = 97735695623904 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox4 : Tilt.volume 251 109 26 47 52 314 132078 (186*178324-0) = 96556779604644 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox5 : Tilt.volume 251 109 27 46 54 314 132078 (186*178324-0) = 98600792393004 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox6 : Tilt.volume 251 109 26 46 53 314 132078 (186*178324-0) = 97498876333014 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox7 : Tilt.volume 251 109 27 45 55 314 132078 (186*178324-0) = 99215628369540 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox8 : Tilt.volume 251 109 27 45 54 314 132078 (186*178324-0) = 98271484576944 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox9 : Tilt.volume 251 109 30 44 61 314 132078 (186*178324-0) = 102760580116026 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox10 : Tilt.volume 251 109 27 44 55 314 132078 (186*178324-0) = 98782591896516 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeRun0 : volume 251 109 cutSeed0 314 132078 (186*178324-0) = 94012225350600 := by
  rw [cutSeed0,volumeBase,SeedVolumeBox0]

theorem SeedVolumeRun1 : volume 251 109 cutSeed1 314 132078 (186*178324-0) = 96771419639118 := by
  exact volumeSolve cutSeed0 cutSeed1 26 48 52 25 50
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun0 SeedVolumeBox1 SeedVolumeBox2 (by decide +kernel)

theorem SeedVolumeRun2 : volume 251 109 cutSeed2 314 132078 (186*178324-0) = 97950335658378 := by
  exact volumeSolve cutSeed1 cutSeed2 26 47 53 26 52
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun1 SeedVolumeBox3 SeedVolumeBox4 (by decide +kernel)

theorem SeedVolumeRun3 : volume 251 109 cutSeed3 314 132078 (186*178324-0) = 99052251718368 := by
  exact volumeSolve cutSeed2 cutSeed3 27 46 54 26 53
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun2 SeedVolumeBox5 SeedVolumeBox6 (by decide +kernel)

theorem SeedVolumeRun4 : volume 251 109 cutSeed4 314 132078 (186*178324-0) = 99996395510964 := by
  exact volumeSolve cutSeed3 cutSeed4 27 45 55 27 54
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun3 SeedVolumeBox7 SeedVolumeBox8 (by decide +kernel)

theorem SeedVolume : volume 251 109 cutSeed 314 132078 (186*178324-0) = 103974383730474 := by
  exact volumeSolve cutSeed4 cutSeed 30 44 61 27 55
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun4 SeedVolumeBox9 SeedVolumeBox10 (by decide +kernel)

theorem SeedFee186Box0 : Tilt.bill 251 109 25 49 50 314 186 = 359076253 := by
  have hg : Guards 251 109 25 49 50 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 25 49 50 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=359076253) (C:=34481010) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box1 : Tilt.bill 251 109 26 48 52 314 186 = 369198521 := by
  have hg : Guards 251 109 26 48 52 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 48 52 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=369198521) (C:=26567350) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box2 : Tilt.bill 251 109 25 48 50 314 186 = 358851383 := by
  have hg : Guards 251 109 25 48 50 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 25 48 50 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=358851383) (C:=33922760) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box3 : Tilt.bill 251 109 26 47 53 314 186 = 373039861 := by
  have hg : Guards 251 109 26 47 53 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 47 53 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=373039861) (C:=21673735) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box4 : Tilt.bill 251 109 26 47 52 314 186 = 368609521 := by
  have hg : Guards 251 109 26 47 52 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 47 52 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=368609521) (C:=26104075) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box5 : Tilt.bill 251 109 27 46 54 314 186 = 376291788 := by
  have hg : Guards 251 109 27 46 54 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 46 54 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=376291788) (C:=19552595) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box6 : Tilt.bill 251 109 26 46 53 314 186 = 372146143 := by
  have hg : Guards 251 109 26 46 53 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 46 53 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=372146143) (C:=21206365) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box7 : Tilt.bill 251 109 27 45 55 360 186 = 379378690 + Hinge.correction 251 109 45 186 := by
  have hg : Guards 251 109 27 45 55 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 45 55 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=379378690) (C:=15523302) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Box8 : Tilt.bill 251 109 27 45 54 360 186 = 375820952 + Hinge.correction 251 109 45 186 := by
  have hg : Guards 251 109 27 45 54 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 45 54 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=375820952) (C:=19081040) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Box9 : Tilt.bill 251 109 30 44 61 360 186 = 392827678 + Hinge.correction 251 109 44 186 := by
  have hg : Guards 251 109 30 44 61 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 30 44 61 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=392827678) (C:=4869393) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Box10 : Tilt.bill 251 109 27 44 55 360 186 = 377755640 + Hinge.correction 251 109 44 186 := by
  have hg : Guards 251 109 27 44 55 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 44 55 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=377755640) (C:=15047472) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Run0 : bill 251 109 cutSeed0 314 186 = 359076253 := by
  rw [cutSeed0,billBase,SeedFee186Box0]

theorem SeedFee186Run1 : bill 251 109 cutSeed1 314 186 = 369423391 := by
  exact billSolve cutSeed0 cutSeed1 26 48 52 25 50
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedFee186Run0 SeedFee186Box1 SeedFee186Box2 (by decide +kernel)

theorem SeedFee186Run2 : bill 251 109 cutSeed2 314 186 = 373853731 := by
  exact billSolve cutSeed1 cutSeed2 26 47 53 26 52
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedFee186Run1 SeedFee186Box3 SeedFee186Box4 (by decide +kernel)

theorem SeedFee186Run3 : bill 251 109 cutSeed3 314 186 = 377999376 := by
  exact billSolve cutSeed2 cutSeed3 27 46 54 26 53
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedFee186Run2 SeedFee186Box5 SeedFee186Box6 (by decide +kernel)

theorem SeedFee186Run4 : bill 251 109 cutSeed4 314 186 = 381557114 := by
  exact adjustSolve cutSeed3 cutSeed4 27 45 55 27 54
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=251) (w:=109) (y:=46) (m:=186)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    SeedFee186Run3 SeedFee186Box7 SeedFee186Box8 (by decide +kernel)

theorem SeedFee186 : bill 251 109 cutSeed 314 186 = 396629152 := by
  exact adjustSolve cutSeed4 cutSeed 30 44 61 27 55
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=251) (w:=109) (y:=46) (m:=186)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    SeedFee186Run4 SeedFee186Box9 SeedFee186Box10 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
