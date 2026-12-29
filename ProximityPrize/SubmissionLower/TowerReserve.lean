import ProximityPrize.SubmissionLower.TowerChain
import ProximityPrize.SubmissionLower.TowerMix
set_option linter.all false
set_option Elab.async false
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

theorem towerSmallVolumeA : Tilt.volume 7619 3284 840 1481 1680 9622 132078 (5656*178324-0) = 2328447630553938062078 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem towerSmallVolumeB : Tilt.volume 7619 3284 955 1320 1910 9622 132078 (5656*178324-0) = 2389961455589484943402 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem towerSmallVolumeI : Tilt.volume 7619 3284 840 1320 1680 9622 132078 (5656*178324-0) = 2289627438815351392058 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem towerSmallVolume : volume 7619 3284 cuttowerSmall 9622 132078 (5656*178324-0) = 2428781647328071613422 := by
  have h := volumeSplit 7619 3284 cuttowerSmall 9622 132078 (5656*178324-0)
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
    (by decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5656B : Tilt.bill 7619 3284 955 1320 1910 9622 5656 = 9061630766044181 := by
  have hg : Guards 7619 3284 955 1320 1910 1281 5656 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 955 1320 1910 5656 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=9061630766044181) (C:=63934959467082) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5656I : Tilt.bill 7619 3284 840 1320 1680 9622 5656 = 8682458343698355 := by
  have hg : Guards 7619 3284 840 1320 1680 1281 5656 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 840 1320 1680 5656 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=8682458343698355) (C:=335543245732737) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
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
    15149809123518020590 ≤ finrank k (vault pin msg 5656 7619 3284 3284 132078 (5656*178324)) :=
  facetBound (cutFrame:=cuttowerSmall) pin msg hi (by decide) towerSmallFee5656 towerSmallVolume (by decide +kernel)

end Aster71.Bevel.Tilt.Mix
end
