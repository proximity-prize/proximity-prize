import ProximityPrize.SubmissionLower.GridSums115
import ProximityPrize.SubmissionLower.TowerSeeds
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Bevel.Tilt.Mix.Scalar7116
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

def cuttowerSmall : Cuts := ⟨840,955,1320,1481,1680,1910,by decide,by decide,by decide,by decide⟩

theorem towerSmallVolumeA : Tilt.volume 7619 3284 840 1481 1680 9622 131071 (5645*178315-0) = 2342767297716842198674 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem towerSmallVolumeB : Tilt.volume 7619 3284 955 1320 1910 9622 131071 (5645*178315-0) = 2404616994059886223087 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem towerSmallVolumeI : Tilt.volume 7619 3284 840 1320 1680 9622 131071 (5645*178315-0) = 2303694006777304734204 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem towerSmallVolume : volume 7619 3284 cuttowerSmall 9622 131071 (5645*178315-0) = 2443690284999423687557 := by
  have h := volumeSplit 7619 3284 cuttowerSmall 9622 131071 (5645*178315-0)
  rw [show cuttowerSmall.z = 840 from rfl,show cuttowerSmall.zBound = 955 from rfl,
    show cuttowerSmall.p = 1320 from rfl,show cuttowerSmall.P = 1481 from rfl,
    show cuttowerSmall.r = 1680 from rfl,show cuttowerSmall.R = 1910 from rfl,
    towerSmallVolumeA,towerSmallVolumeB,towerSmallVolumeI] at h
  exact splitSolve h (by decide +kernel)

theorem towerSmallFee5645A : Tilt.bill 7619 3284 840 1481 1680 9622 5645 = 8785917461846931 := by
  have hg : Guards 7619 3284 840 1481 1680 1281 5645 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 840 1481 1680 5645 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=8785917461846931) (C:=367787331368276) hg hr (by decide) (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5645B : Tilt.bill 7619 3284 955 1320 1910 9622 5645 = 9018355287480775 := by
  have hg : Guards 7619 3284 955 1320 1910 1281 5645 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 955 1320 1910 5645 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=9018355287480775) (C:=63636126872417) hg hr (by decide) (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5645I : Tilt.bill 7619 3284 840 1320 1680 9622 5645 = 8640990587905319 := by
  have hg : Guards 7619 3284 840 1320 1680 1281 5645 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 840 1320 1680 5645 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=8640990587905319) (C:=333944152567166) hg hr (by decide) (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5645 : bill 7619 3284 cuttowerSmall 9622 5645 = 9163282161422387 := by
  have h := billSplit 7619 3284 cuttowerSmall 9622 5645
  rw [show cuttowerSmall.z = 840 from rfl,show cuttowerSmall.zBound = 955 from rfl,
    show cuttowerSmall.p = 1320 from rfl,show cuttowerSmall.P = 1481 from rfl,
    show cuttowerSmall.r = 1680 from rfl,show cuttowerSmall.R = 1910 from rfl,
    towerSmallFee5645A,towerSmallFee5645B,towerSmallFee5645I] at h
  exact splitSolve h (by decide +kernel)

theorem towerSmall [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144) :
    41590846075513469829 ≤ finrank k (vault pin msg 5645 7619 3284 3284 131071 (5645*178315)) :=
  facetBound (cutFrame:=cuttowerSmall) pin msg hi (by decide) towerSmallFee5645 towerSmallVolume (by decide +kernel)

end Aster71.Bevel.Tilt.Mix.Scalar7116
end
