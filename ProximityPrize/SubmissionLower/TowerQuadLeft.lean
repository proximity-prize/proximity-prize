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

theorem LeftVolumeBox0 : Tilt.volume 198 87 20 39 40 249 132078 (147*178324-0) = 30556211302860 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox1 : Tilt.volume 198 87 21 38 42 249 132078 (147*178324-0) = 31591292329866 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox2 : Tilt.volume 198 87 20 38 40 249 132078 (147*178324-0) = 30525780778014 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox3 : Tilt.volume 198 87 21 37 43 249 132078 (147*178324-0) = 31945654149276 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox4 : Tilt.volume 198 87 21 37 42 249 132078 (147*178324-0) = 31510523099076 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox5 : Tilt.volume 198 87 22 36 44 249 132078 (147*178324-0) = 32218660683672 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox6 : Tilt.volume 198 87 21 36 43 249 132078 (147*178324-0) = 31820589746862 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox7 : Tilt.volume 198 87 22 35 45 249 132078 (147*178324-0) = 32365745044986 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox8 : Tilt.volume 198 87 22 35 44 249 132078 (147*178324-0) = 32042318009964 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox9 : Tilt.volume 198 87 24 34 49 249 132078 (147*178324-0) = 33049511462862 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox10 : Tilt.volume 198 87 22 34 45 249 132078 (147*178324-0) = 32131050868644 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeRun0 : volume 198 87 cutLeft0 249 132078 (147*178324-0) = 30556211302860 := by
  rw [cutLeft0,volumeBase,LeftVolumeBox0]

theorem LeftVolumeRun1 : volume 198 87 cutLeft1 249 132078 (147*178324-0) = 31621722854712 := by
  exact volumeSolve cutLeft0 cutLeft1 21 38 42 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun0 LeftVolumeBox1 LeftVolumeBox2 (by decide +kernel)

theorem LeftVolumeRun2 : volume 198 87 cutLeft2 249 132078 (147*178324-0) = 32056853904912 := by
  exact volumeSolve cutLeft1 cutLeft2 21 37 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun1 LeftVolumeBox3 LeftVolumeBox4 (by decide +kernel)

theorem LeftVolumeRun3 : volume 198 87 cutLeft3 249 132078 (147*178324-0) = 32454924841722 := by
  exact volumeSolve cutLeft2 cutLeft3 22 36 44 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun2 LeftVolumeBox5 LeftVolumeBox6 (by decide +kernel)

theorem LeftVolumeRun4 : volume 198 87 cutLeft4 249 132078 (147*178324-0) = 32778351876744 := by
  exact volumeSolve cutLeft3 cutLeft4 22 35 45 22 44
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun3 LeftVolumeBox7 LeftVolumeBox8 (by decide +kernel)

theorem LeftVolume : volume 198 87 cutLeft 249 132078 (147*178324-0) = 33696812470962 := by
  exact volumeSolve cutLeft4 cutLeft 24 34 49 22 45
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun4 LeftVolumeBox9 LeftVolumeBox10 (by decide +kernel)

theorem LeftFee147Box0 : Tilt.bill 198 87 20 39 40 249 147 = 116912667 := by
  have hg : Guards 198 87 20 39 40 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 20 39 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=116912667) (C:=10886365) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box1 : Tilt.bill 198 87 21 38 42 249 147 = 120798383 := by
  have hg : Guards 198 87 21 38 42 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 38 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=120798383) (C:=7817654) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box2 : Tilt.bill 198 87 20 38 40 249 147 = 116796942 := by
  have hg : Guards 198 87 20 38 40 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 20 38 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=116796942) (C:=10658065) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box3 : Tilt.bill 198 87 21 37 43 249 147 = 122130947 := by
  have hg : Guards 198 87 21 37 43 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 37 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=122130947) (C:=5998292) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box4 : Tilt.bill 198 87 21 37 42 249 147 = 120492353 := by
  have hg : Guards 198 87 21 37 42 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 37 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=120492353) (C:=7636886) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box5 : Tilt.bill 198 87 22 36 44 249 147 = 123160577 := by
  have hg : Guards 198 87 22 36 44 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 36 44 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=123160577) (C:=5229229) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box6 : Tilt.bill 198 87 21 36 43 249 147 = 121659406 := by
  have hg : Guards 198 87 21 36 43 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 36 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=121659406) (C:=5815508) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box7 : Tilt.bill 198 87 22 35 45 285 147 = 123978787 + Hinge.correction 198 87 35 147 := by
  have hg : Guards 198 87 22 35 45 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 35 45 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=123978787) (C:=3822060) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Box8 : Tilt.bill 198 87 22 35 44 285 147 = 122756474 + Hinge.correction 198 87 35 147 := by
  have hg : Guards 198 87 22 35 44 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 35 44 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=122756474) (C:=5044373) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Box9 : Tilt.bill 198 87 24 34 49 285 147 = 126589372 + Hinge.correction 198 87 34 147 := by
  have hg : Guards 198 87 24 34 49 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 24 34 49 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=126589372) (C:=1354780) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Box10 : Tilt.bill 198 87 22 34 45 285 147 = 123100954 + Hinge.correction 198 87 34 147 := by
  have hg : Guards 198 87 22 34 45 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 34 45 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=123100954) (C:=3635076) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Run0 : bill 198 87 cutLeft0 249 147 = 116912667 := by
  rw [cutLeft0,billBase,LeftFee147Box0]

theorem LeftFee147Run1 : bill 198 87 cutLeft1 249 147 = 120914108 := by
  exact billSolve cutLeft0 cutLeft1 21 38 42 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftFee147Run0 LeftFee147Box1 LeftFee147Box2 (by decide +kernel)

theorem LeftFee147Run2 : bill 198 87 cutLeft2 249 147 = 122552702 := by
  exact billSolve cutLeft1 cutLeft2 21 37 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftFee147Run1 LeftFee147Box3 LeftFee147Box4 (by decide +kernel)

theorem LeftFee147Run3 : bill 198 87 cutLeft3 249 147 = 124053873 := by
  exact billSolve cutLeft2 cutLeft3 22 36 44 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftFee147Run2 LeftFee147Box5 LeftFee147Box6 (by decide +kernel)

theorem LeftFee147Run4 : bill 198 87 cutLeft4 249 147 = 125276186 := by
  exact adjustSolve cutLeft3 cutLeft4 22 35 45 22 44
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=198) (w:=87) (y:=36) (m:=147)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    LeftFee147Run3 LeftFee147Box7 LeftFee147Box8 (by decide +kernel)

theorem LeftFee147 : bill 198 87 cutLeft 249 147 = 128764604 := by
  exact adjustSolve cutLeft4 cutLeft 24 34 49 22 45
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=198) (w:=87) (y:=36) (m:=147)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    LeftFee147Run4 LeftFee147Box9 LeftFee147Box10 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
