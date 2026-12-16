import ProximityPrize.SubmissionLower.Arithmetic86
set_option autoImplicit false
-- Elaborate synchronously: async bodies here block on kernel checks, holding a thread each.
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY104_58:Shape:= ⟨722190554768511590400,3032770043547394560000,38037666015947980800⟩
def rootY104_58:Shape:= ⟨104,58,18⟩
def tY104_58al:Shape:= ⟨12177185803092841412,110278501268458724895,159733557080277341365⟩
theorem fY104_58al:Front rootY104_58 vY104_58 tY104_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (Front.join 12
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY104_58al:Back rootY104_58 tY104_58al 92 2 53:=
  (Back.join 27
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 40
    (Back.join 34
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 47
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY104_58ah:Shape:= ⟨6446967820480750934,112164673424467046400,174479570302238668800⟩
theorem fY104_58ah:Front rootY104_58 vY104_58 tY104_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (Front.join 33
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 50
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY104_58ah:Back rootY104_58 tY104_58ah 103 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY104_58bl:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fY104_58bl:Front rootY104_58 vY104_58 tY104_58bl 103 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY104_58bl:Back rootY104_58 tY104_58bl 13 2 39:=
  (Back.join 20
    (Back.join 11
    (Back.join 6
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 30
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY104_58bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fY104_58bh:Front rootY104_58 vY104_58 tY104_58bh 103 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY104_58bh:Back rootY104_58 tY104_58bh 13 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
theorem checkY104_58 (ha:Ray a):PairCheck rootY104_58 vY104_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY104_58 104 58 z ≤ dot vY104_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 104 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY104_58a :x.j ≤ 29
    · exact pair fY104_58al gY104_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY104_58ah gY104_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY104_58b :x.j ≤ 29
    · exact pair fY104_58bl gY104_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY104_58bh gY104_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY104_58:Packing rootY104_58 vY104_58:=
  ⟨checkY104_58 (Or.inl rfl),checkY104_58 (Or.inr (Or.inl rfl)),checkY104_58 (Or.inr (Or.inr rfl))⟩
def tY104_58:Pass86.Tag:=⟨rootY104_58,vY104_58,by decide,by decide,packY104_58⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY103_58:Shape:= ⟨722190554768511590400,3006604679603051980800,37741268496831897600⟩
def rootY103_58:Shape:= ⟨103,58,18⟩
def tY103_58al:Shape:= ⟨12177185803092841412,110278501268458724895,159733557080277341365⟩
theorem fY103_58al:Front rootY103_58 vY103_58 tY103_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (Front.join 12
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY103_58al:Back rootY103_58 tY103_58al 92 2 53:=
  (Back.join 27
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 40
    (Back.join 34
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 47
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY103_58ah:Shape:= ⟨6446967820480750934,111086107822638028800,172808205766313702400⟩
theorem fY103_58ah:Front rootY103_58 vY103_58 tY103_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (Front.join 33
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 50
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY103_58ah:Back rootY103_58 tY103_58ah 102 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY103_58bl:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fY103_58bl:Front rootY103_58 vY103_58 tY103_58bl 102 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY103_58bl:Back rootY103_58 tY103_58bl 12 2 36:=
  (Back.join 19
    (Back.join 10
    (Back.join 6
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 28
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY103_58bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fY103_58bh:Front rootY103_58 vY103_58 tY103_58bh 102 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY103_58bh:Back rootY103_58 tY103_58bh 12 2 28:=
  (Back.join 15
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
theorem checkY103_58 (ha:Ray a):PairCheck rootY103_58 vY103_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY103_58 103 58 z ≤ dot vY103_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 103 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY103_58a :x.j ≤ 29
    · exact pair fY103_58al gY103_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY103_58ah gY103_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY103_58b :x.j ≤ 29
    · exact pair fY103_58bl gY103_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY103_58bh gY103_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY103_58:Packing rootY103_58 vY103_58:=
  ⟨checkY103_58 (Or.inl rfl),checkY103_58 (Or.inr (Or.inl rfl)),checkY103_58 (Or.inr (Or.inr rfl))⟩
def tY103_58:Pass86.Tag:=⟨rootY103_58,vY103_58,by decide,by decide,packY103_58⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY120_58:Shape:= ⟨722190554768511590400,3451415866656875827200,42780026321805312000⟩
def rootY120_58:Shape:= ⟨120,58,18⟩
def tY120_58al:Shape:= ⟨12177185803092841412,117898321358124766871,171194283008003843012⟩
theorem fY120_58al:Front rootY120_58 vY120_58 tY120_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY120_58al:Back rootY120_58 tY120_58al 100 2 53:=
  (Back.join 27
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 40
    (Back.join 34
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 47
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY120_58ah:Shape:= ⟨6446967820480750934,129421723053731328000,201221402877038131200⟩
theorem fY120_58ah:Front rootY120_58 vY120_58 tY120_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY120_58ah:Back rootY120_58 tY120_58ah 119 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY120_58bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY120_58bll:Front rootY120_58 vY120_58 tY120_58bll 119 2 15:=
  (front (by unfold Three; decide +kernel))
theorem gY120_58bll:Back rootY120_58 tY120_58bll 29 2 49:=
  (Back.join 25
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (Back.join 46
    (back (by unfold Three; decide +kernel))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY120_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY120_58blh:Front rootY120_58 vY120_58 tY120_58blh 119 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY120_58blh:Back rootY120_58 tY120_58blh 29 2 42:=
  (Back.join 22
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY120_58bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fY120_58bh:Front rootY120_58 vY120_58 tY120_58bh 119 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY120_58bh:Back rootY120_58 tY120_58bh 29 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
theorem checkY120_58 (ha:Ray a):PairCheck rootY120_58 vY120_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY120_58 120 58 z ≤ dot vY120_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY120_58a :x.j ≤ 29
    · exact pair fY120_58al gY120_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY120_58ah gY120_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY120_58b :x.j ≤ 29
    · by_cases hY120_58bl :x.j ≤ 15
      · exact pair fY120_58bll gY120_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY120_58blh gY120_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY120_58bh gY120_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY120_58:Packing rootY120_58 vY120_58:=
  ⟨checkY120_58 (Or.inl rfl),checkY120_58 (Or.inr (Or.inl rfl)),checkY120_58 (Or.inr (Or.inr rfl))⟩
def tY120_58:Pass86.Tag:=⟨rootY120_58,vY120_58,by decide,by decide,packY120_58⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY142_54:Shape:= ⟨620690678769973248000,3694133031578893209600,96428027050313932800⟩
def rootY142_54:Shape:= ⟨142,54,16⟩
def tY142_54al:Shape:= ⟨11460900703220025600,124096469859391027200,182836392981863500800⟩
theorem fY142_54al:Front rootY142_54 vY142_54 tY142_54al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY142_54al:Back rootY142_54 tY142_54al 108 2 51:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 39
    (Back.join 33
    (Back.join 30
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 36
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 45
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY142_54ah:Shape:= ⟨5730710763630451200,153150166293969715200,237991422667387392000⟩
theorem fY142_54ah:Front rootY142_54 vY142_54 tY142_54ah 90 28 52:=
  (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY142_54ah:Back rootY142_54 tY142_54ah 141 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY142_54b:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY142_54b:Front rootY142_54 vY142_54 tY142_54b 141 2 52:=
  (Front.join 27
    (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (Front.join 48
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY142_54b:Back rootY142_54 tY142_54b 51 2 52:=
  (Back.join 27
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 40
    (Back.join 34
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 49
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY142_54 (ha:Ray a):PairCheck rootY142_54 vY142_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY142_54 142 54 z ≤ dot vY142_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY142_54a :x.j ≤ 27
    · exact pair fY142_54al gY142_54al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY142_54ah gY142_54ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY142_54b gY142_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY142_54:Packing rootY142_54 vY142_54:=
  ⟨checkY142_54 (Or.inl rfl),checkY142_54 (Or.inr (Or.inl rfl)),checkY142_54 (Or.inr (Or.inr rfl))⟩
def tY142_54:Pass86.Tag:=⟨rootY142_54,vY142_54,by decide,by decide,packY142_54⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY136_55:Shape:= ⟨645546951002450534400,3640242068190298828800,47818784146778726400⟩
def rootY136_55:Shape:= ⟨136,55,17⟩
def tY136_55all:Shape:= ⟨9312054722513675816,98874112171819433354,146066373191514240000⟩
theorem fY136_55all:Front rootY136_55 vY136_55 tY136_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY136_55all:Back rootY136_55 tY136_55all 86 2 39:=
  (Back.join 20
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 30
    (Back.join 25
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY136_55alh:Shape:= ⟨9312054722513675816,116956085735180437662,177822299374088601600⟩
theorem fY136_55alh:Front rootY136_55 vY136_55 tY136_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY136_55alh:Back rootY136_55 tY136_55alh 105 2 40:=
  (Back.join 21
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 31
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 36
    (Back.join 34
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY136_55ahl:Shape:= ⟨6446967820480750934,135893116664705433600,211249590092587929600⟩
theorem fY136_55ahl:Front rootY136_55 vY136_55 tY136_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY136_55ahl:Back rootY136_55 tY136_55ahl 125 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY136_55ahh:Shape:= ⟨2865873228782361600,146678772682995609600,227963235451837593600⟩
theorem fY136_55ahh:Front rootY136_55 vY136_55 tY136_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY136_55ahh:Back rootY136_55 tY136_55ahh 135 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY136_55blll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY136_55blll:Front rootY136_55 vY136_55 tY136_55blll 135 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY136_55blll:Back rootY136_55 tY136_55blll 45 2 47:=
  (Back.join 24
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 36
    (Back.join 30
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 42
    (Back.join 39
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY136_55bllh:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY136_55bllh:Front rootY136_55 vY136_55 tY136_55bllh 135 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY136_55bllh:Back rootY136_55 tY136_55bllh 45 2 46:=
  (Back.join 24
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (Back.join 30
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY136_55blh:Shape:= ⟨9312054722513675816,59855116587724634585,85437611115649287877⟩
theorem fY136_55blh:Front rootY136_55 vY136_55 tY136_55blh 135 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY136_55blh:Back rootY136_55 tY136_55blh 45 2 40:=
  (Back.join 21
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 31
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 36
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY136_55bhl:Shape:= ⟨6446967820480750934,54146341564196078934,78474471878451797334⟩
theorem fY136_55bhl:Front rootY136_55 vY136_55 tY136_55bhl 135 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY136_55bhl:Back rootY136_55 tY136_55bhl 45 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY136_55bhh:Shape:= ⟨2865873228782361600,49607868518384025600,77540427218590617600⟩
theorem fY136_55bhh:Front rootY136_55 vY136_55 tY136_55bhh 135 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY136_55bhh:Back rootY136_55 tY136_55bhh 45 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY136_55 (ha:Ray a):PairCheck rootY136_55 vY136_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY136_55 136 55 z ≤ dot vY136_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY136_55a :x.j ≤ 27
    · by_cases hY136_55al :x.j ≤ 14
      · exact pair fY136_55all gY136_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY136_55alh gY136_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY136_55ah :x.j ≤ 40
      · exact pair fY136_55ahl gY136_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY136_55ahh gY136_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY136_55b :x.j ≤ 27
    · by_cases hY136_55bl :x.j ≤ 14
      · by_cases hY136_55bll :x.j ≤ 8
        · exact pair fY136_55blll gY136_55blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY136_55bllh gY136_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY136_55blh gY136_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY136_55bh :x.j ≤ 40
      · exact pair fY136_55bhl gY136_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY136_55bhh gY136_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY136_55:Packing rootY136_55 vY136_55:=
  ⟨checkY136_55 (Or.inl rfl),checkY136_55 (Or.inr (Or.inl rfl)),checkY136_55 (Or.inr (Or.inr rfl))⟩
def tY136_55:Pass86.Tag:=⟨rootY136_55,vY136_55,by decide,by decide,packY136_55⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY147_53:Shape:= ⟨596723600080359014400,3742260680376562636800,73778290309735372800⟩
def rootY147_53:Shape:= ⟨147,53,16⟩
def tY147_53al:Shape:= ⟨11460900703220025600,125048785948769721600,184507757517788467200⟩
theorem fY147_53al:Front rootY147_53 vY147_53 tY147_53al 90 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY147_53al:Back rootY147_53 tY147_53al 109 2 50:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 38
    (Back.join 32
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 44
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY147_53ah:Shape:= ⟨5730710763630451200,158542994303114803200,246348245347012224000⟩
theorem fY147_53ah:Front rootY147_53 vY147_53 tY147_53ah 90 27 51:=
  (Front.join 39
    (Front.join 33
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY147_53ah:Back rootY147_53 tY147_53ah 146 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY147_53bl:Shape:= ⟨11460900703220025600,74576033211698918400,106419190417439347200⟩
theorem fY147_53bl:Front rootY147_53 vY147_53 tY147_53bl 146 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY147_53bl:Back rootY147_53 tY147_53bl 56 2 51:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 39
    (Back.join 33
    (Back.join 30
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 36
    (back (by unfold Three; decide +kernel))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 45
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY147_53bh:Shape:= ⟨5730710763630451200,63147228610857523200,95925437113765248000⟩
theorem fY147_53bh:Front rootY147_53 vY147_53 tY147_53bh 146 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY147_53bh:Back rootY147_53 tY147_53bh 56 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY147_53 (ha:Ray a):PairCheck rootY147_53 vY147_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY147_53 147 53 z ≤ dot vY147_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY147_53a :x.j ≤ 26
    · exact pair fY147_53al gY147_53al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY147_53ah gY147_53ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY147_53b :x.j ≤ 26
    · exact pair fY147_53bl gY147_53bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY147_53bh gY147_53bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY147_53:Packing rootY147_53 vY147_53:=
  ⟨checkY147_53 (Or.inl rfl),checkY147_53 (Or.inr (Or.inl rfl)),checkY147_53 (Or.inr (Or.inr rfl))⟩
def tY147_53:Pass86.Tag:=⟨rootY147_53,vY147_53,by decide,by decide,packY147_53⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY153_52:Shape:= ⟨573201118408555008000,3808575646632313344000,53153939490868224000⟩
def rootY153_52:Shape:= ⟨153,52,16⟩
def tY153_52all:Shape:= ⟨9312054722513675816,106487574724813540431,159437289478913971200⟩
theorem fY153_52all:Front rootY153_52 vY153_52 tY153_52all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52all:Back rootY153_52 tY153_52all 94 2 39:=
  (Back.join 20
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 30
    (Back.join 25
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY153_52alh:Shape:= ⟨8595777129542272000,122178698451656089600,189521851125563366400⟩
theorem fY153_52alh:Front rootY153_52 vY153_52 tY153_52alh 90 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52alh:Back rootY153_52 tY153_52alh 112 2 37:=
  (Back.join 19
    (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 15
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 28
    (Back.join 24
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 33
    (Back.join 31
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY153_52ah:Shape:= ⟨5730710763630451200,160700125506772838400,249690974418862156800⟩
theorem fY153_52ah:Front rootY153_52 vY153_52 tY153_52ah 90 27 50:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY153_52ah:Back rootY153_52 tY153_52ah 148 2 25:=
  (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY153_52bllllll:Shape:= ⟨10744616949412290560,78873738376271298560,113273666932919060480⟩
theorem fY153_52bllllll:Front rootY153_52 vY153_52 tY153_52bllllll 152 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52bllllll:Back rootY153_52 tY153_52bllllll 62 2 47:=
  (Back.join 24
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 36
    (Back.join 30
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 42
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY153_52blllllh:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fY153_52blllllh:Front rootY153_52 vY153_52 tY153_52blllllh 152 3 3:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52blllllh:Back rootY153_52 tY153_52blllllh 62 2 48:=
  (Back.join 25
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 37
    (Back.join 31
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 43
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 46
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY153_52bllllh:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fY153_52bllllh:Front rootY153_52 vY153_52 tY153_52bllllh 152 4 5:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52bllllh:Back rootY153_52 tY153_52bllllh 62 2 48:=
  (Back.join 25
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 37
    (Back.join 31
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 43
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 46
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY153_52blllh:Shape:= ⟨10744616949412290560,78873738376271298560,113273666932919060480⟩
theorem fY153_52blllh:Front rootY153_52 vY153_52 tY153_52blllh 152 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52blllh:Back rootY153_52 tY153_52blllh 62 2 46:=
  (Back.join 24
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 35
    (Back.join 30
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY153_52bllh:Shape:= ⟨10028334830112153600,77455184991227465143,111532637479562419200⟩
theorem fY153_52bllh:Front rootY153_52 vY153_52 tY153_52bllh 152 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52bllh:Back rootY153_52 tY153_52bllh 62 2 43:=
  (Back.join 22
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 33
    (Back.join 28
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (Back.join 36
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY153_52blh:Shape:= ⟨8595777129542272000,74608630167763609600,108050733006049177600⟩
theorem fY153_52blh:Front rootY153_52 vY153_52 tY153_52blh 152 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52blh:Back rootY153_52 tY153_52blh 62 2 37:=
  (Back.join 19
    (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 15
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 28
    (Back.join 24
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 33
    (Back.join 31
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY153_52bhl:Shape:= ⟨5730710763630451200,68844660120514483200,105953624329315046400⟩
theorem fY153_52bhl:Front rootY153_52 vY153_52 tY153_52bhl 152 27 38:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52bhl:Back rootY153_52 tY153_52bhl 62 2 25:=
  (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY153_52bhhl:Shape:= ⟨2865873228782361600,67943483749477324800,105953624329315046400⟩
theorem fY153_52bhhl:Front rootY153_52 vY153_52 tY153_52bhhl 152 39 44:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52bhhl:Back rootY153_52 tY153_52bhhl 62 2 13:=
  (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tY153_52bhhhl:Shape:= ⟨1433969331251712000,67943483749477324800,105953624329315046400⟩
theorem fY153_52bhhhl:Front rootY153_52 vY153_52 tY153_52bhhhl 152 45 47:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52bhhhl:Back rootY153_52 tY153_52bhhhl 62 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY153_52bhhhhlla:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fY153_52bhhhhlla:Front rootY153_52 vY153_52 tY153_52bhhhhlla 121 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52bhhhhlla:Back rootY153_52 tY153_52bhhhhlla 62 2 4:=
  (back (by unfold Three; decide +kernel))
def tY153_52bhhhhllb:Shape:= ⟨979771007352268800,34507950092777779200,54141323715641088000⟩
theorem fY153_52bhhhhllb:Front rootY153_52 vY153_52 tY153_52bhhhhllb 152 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52bhhhhllb:Back rootY153_52 tY153_52bhhhhllb 31 2 4:=
  (back (by unfold Three; decide +kernel))
def tY153_52bhhhhlh:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fY153_52bhhhhlh:Front rootY153_52 vY153_52 tY153_52bhhhhlh 152 49 49:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52bhhhhlh:Back rootY153_52 tY153_52bhhhhlh 62 2 3:=
  (back (by unfold Three; decide +kernel))
def tY153_52bhhhhh:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fY153_52bhhhhh:Front rootY153_52 vY153_52 tY153_52bhhhhh 152 50 50:=
  (front (by unfold Three; decide +kernel))
theorem gY153_52bhhhhh:Back rootY153_52 tY153_52bhhhhh 62 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY153_52 (ha:Ray a):PairCheck rootY153_52 vY153_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY153_52 153 52 z ≤ dot vY153_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY153_52a :x.j ≤ 26
    · by_cases hY153_52al :x.j ≤ 14
      · exact pair fY153_52all gY153_52all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY153_52alh gY153_52alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY153_52ah gY153_52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY153_52b :x.j ≤ 26
    · by_cases hY153_52bl :x.j ≤ 14
      · by_cases hY153_52bll :x.j ≤ 8
        · by_cases hY153_52blll :x.j ≤ 5
          · by_cases hY153_52bllll :x.j ≤ 3
            · by_cases hY153_52blllll :x.j ≤ 2
              · exact pair fY153_52bllllll gY153_52bllllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY153_52blllllh gY153_52blllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY153_52bllllh gY153_52bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY153_52blllh gY153_52blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY153_52bllh gY153_52bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY153_52blh gY153_52blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY153_52bh :x.j ≤ 38
      · exact pair fY153_52bhl gY153_52bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY153_52bhh :x.j ≤ 44
        · exact pair fY153_52bhhl gY153_52bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY153_52bhhh :x.j ≤ 47
          · exact pair fY153_52bhhhl gY153_52bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY153_52bhhhh :x.j ≤ 49
            · by_cases hY153_52bhhhhl :x.j ≤ 48
              · by_cases hY153_52bhhhhll :x.b ≤ 121
                · exact pair fY153_52bhhhhlla gY153_52bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY153_52bhhhhllb gY153_52bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY153_52bhhhhlh gY153_52bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY153_52bhhhhh gY153_52bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY153_52:Packing rootY153_52 vY153_52:=
  ⟨checkY153_52 (Or.inl rfl),checkY153_52 (Or.inr (Or.inl rfl)),checkY153_52 (Or.inr (Or.inr rfl))⟩
def tY153_52:Pass86.Tag:=⟨rootY153_52,vY153_52,by decide,by decide,packY153_52⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY149_48:Shape:= ⟨483161965535791411200,3373957329120158515200,100873992793599590400⟩
def rootY149_48:Shape:= ⟨149,48,14⟩
def tY149_48al:Shape:= ⟨10028334830112153600,120291767913323849143,181165028445938534400⟩
theorem fY149_48al:Front rootY149_48 vY149_48 tY149_48al 90 2 24:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY149_48al:Back rootY149_48 tY149_48al 107 2 46:=
  (Back.join 24
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 35
    (Back.join 30
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 41
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY149_48ah:Shape:= ⟨5014464603497472000,152071600692140697600,236320058131462425600⟩
theorem fY149_48ah:Front rootY149_48 vY149_48 tY149_48ah 90 25 46:=
  (Front.join 35
    (front (by unfold Three; decide +kernel))
    (Front.join 41
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY149_48ah:Back rootY149_48 tY149_48ah 140 2 23:=
  (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 18
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tY149_48b:Shape:= ⟨10028334830112153600,73647488731485564343,105802274215490051658⟩
theorem fY149_48b:Front rootY149_48 vY149_48 tY149_48b 148 2 46:=
  (Front.join 24
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 35
    (Front.join 30
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 41
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY149_48b:Back rootY149_48 tY149_48b 58 2 46:=
  (Back.join 24
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 35
    (Back.join 30
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 41
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkY149_48 (ha:Ray a):PairCheck rootY149_48 vY149_48 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY149_48 149 48 z ≤ dot vY149_48 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 48 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY149_48a :x.j ≤ 24
    · exact pair fY149_48al gY149_48al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY149_48ah gY149_48ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY149_48b gY149_48b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY149_48:Packing rootY149_48 vY149_48:=
  ⟨checkY149_48 (Or.inl rfl),checkY149_48 (Or.inr (Or.inl rfl)),checkY149_48 (Or.inr (Or.inr rfl))⟩
def tY149_48:Pass86.Tag:=⟨rootY149_48,vY149_48,by decide,by decide,packY149_48⟩
end
end Koala6979.Solve12.Packs
