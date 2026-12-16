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
def vY142_63:Shape:= ⟨859217032412487475200,4413676294512226713600,94946038469218713600⟩
def rootY142_63:Shape:= ⟨142,63,19⟩
def tY142_63al:Shape:= ⟨12893472024686557867,132653092985407965867,192991678722328721067⟩
theorem fY142_63al:Front rootY142_63 vY142_63 tY142_63al 90 2 31:=
  (Front.join 16
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY142_63al:Back rootY142_63 tY142_63al 114 2 54:=
  (Back.join 28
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
    (back (by unfold Three; decide +kernel)))))
    (Back.join 41
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 45
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY142_63ah:Shape:= ⟨7163232505033175040,153150166293969715200,237991422667387392000⟩
theorem fY142_63ah:Front rootY142_63 vY142_63 tY142_63ah 90 32 61:=
  (Front.join 46
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 54
    (front (by unfold Three; decide +kernel))
    (Front.join 58
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY142_63ah:Back rootY142_63 tY142_63ah 141 2 31:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 28
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY142_63b:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fY142_63b:Front rootY142_63 vY142_63 tY142_63b 141 2 61:=
  (Front.join 31
    (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 54
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 58
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY142_63b:Back rootY142_63 tY142_63b 51 2 61:=
  (Back.join 31
    (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 39
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 54
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 58
    (Back.join 56
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 60
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY142_63 (ha:Ray a):PairCheck rootY142_63 vY142_63 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY142_63 142 63 z ≤ dot vY142_63 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 63 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY142_63a :x.j ≤ 31
    · exact pair fY142_63al gY142_63al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY142_63ah gY142_63ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY142_63b gY142_63b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY142_63:Packing rootY142_63 vY142_63:=
  ⟨checkY142_63 (Or.inl rfl),checkY142_63 (Or.inr (Or.inl rfl)),checkY142_63 (Or.inr (Or.inr rfl))⟩
def tY142_63:Pass86.Tag:=⟨rootY142_63,vY142_63,by decide,by decide,packY142_63⟩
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
def vY148_63:Shape:= ⟨859217032412487475200,4584599184736335974400,97910015631409152000⟩
def rootY148_63:Shape:= ⟨148,63,19⟩
def tY148_63al:Shape:= ⟨12893472024686557867,135510955977244893867,197878673805188198400⟩
theorem fY148_63al:Front rootY148_63 vY148_63 tY148_63al 90 2 31:=
  (Front.join 16
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY148_63al:Back rootY148_63 tY148_63al 117 2 54:=
  (Back.join 28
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
    (back (by unfold Three; decide +kernel)))))
    (Back.join 41
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 45
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY148_63ah:Shape:= ⟨7163232505033175040,159621559904943820800,248019609882937190400⟩
theorem fY148_63ah:Front rootY148_63 vY148_63 tY148_63ah 90 32 61:=
  (Front.join 46
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (front (by unfold Three; decide +kernel))
    (Front.join 58
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY148_63ah:Back rootY148_63 tY148_63ah 147 2 31:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 28
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY148_63b:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fY148_63b:Front rootY148_63 vY148_63 tY148_63b 147 2 61:=
  (Front.join 31
    (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 54
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 58
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY148_63b:Back rootY148_63 tY148_63b 57 2 61:=
  (Back.join 31
    (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 39
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 54
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 58
    (Back.join 56
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 60
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY148_63 (ha:Ray a):PairCheck rootY148_63 vY148_63 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY148_63 148 63 z ≤ dot vY148_63 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 63 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY148_63a :x.j ≤ 31
    · exact pair fY148_63al gY148_63al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY148_63ah gY148_63ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY148_63b gY148_63b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY148_63:Packing rootY148_63 vY148_63:=
  ⟨checkY148_63 (Or.inl rfl),checkY148_63 (Or.inr (Or.inl rfl)),checkY148_63 (Or.inr (Or.inr rfl))⟩
def tY148_63:Pass86.Tag:=⟨rootY148_63,vY148_63,by decide,by decide,packY148_63⟩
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
def vY107_61:Shape:= ⟨803131929706738176000,3301590721874338713600,38630461054180147200⟩
def rootY107_61:Shape:= ⟨107,61,19⟩
def tY107_61al:Shape:= ⟨12893472024686557867,114553294037107421867,165772455013680247467⟩
theorem fY107_61al:Front rootY107_61 vY107_61 tY107_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY107_61al:Back rootY107_61 tY107_61al 95 2 54:=
  (Back.join 28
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
    (back (by unfold Three; decide +kernel)))))
    (Back.join 41
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 45
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY107_61ahl:Shape:= ⟨7163232505033175040,115400370229954099200,179493663910013568000⟩
theorem fY107_61ahl:Front rootY107_61 vY107_61 tY107_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY107_61ahl:Back rootY107_61 tY107_61ahl 106 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY107_61ahh:Shape:= ⟨3582031125505044480,115400370229954099200,179493663910013568000⟩
theorem fY107_61ahh:Front rootY107_61 vY107_61 tY107_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY107_61ahh:Back rootY107_61 tY107_61ahh 106 2 15:=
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
def tY107_61bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY107_61bl:Front rootY107_61 vY107_61 tY107_61bl 106 2 30:=
  (Front.join 16
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY107_61bl:Back rootY107_61 tY107_61bl 16 2 48:=
  (Back.join 25
    (Back.join 13
    (Back.join 7
    (back (by unfold Three; decide +kernel))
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
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY107_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY107_61bhl:Front rootY107_61 vY107_61 tY107_61bhl 106 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY107_61bhl:Back rootY107_61 tY107_61bhl 16 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY107_61bhh:Shape:= ⟨3582031125505044480,23006005967562178560,33280598782291230720⟩
theorem fY107_61bhh:Front rootY107_61 vY107_61 tY107_61bhh 106 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY107_61bhh:Back rootY107_61 tY107_61bhh 16 2 15:=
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
theorem checkY107_61 (ha:Ray a):PairCheck rootY107_61 vY107_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY107_61 107 61 z ≤ dot vY107_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 107 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY107_61a :x.j ≤ 30
    · exact pair fY107_61al gY107_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY107_61ah :x.j ≤ 45
      · exact pair fY107_61ahl gY107_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY107_61ahh gY107_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY107_61b :x.j ≤ 30
    · exact pair fY107_61bl gY107_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY107_61bh :x.j ≤ 45
      · exact pair fY107_61bhl gY107_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY107_61bhh gY107_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY107_61:Packing rootY107_61 vY107_61:=
  ⟨checkY107_61 (Or.inl rfl),checkY107_61 (Or.inr (Or.inl rfl)),checkY107_61 (Or.inr (Or.inr rfl))⟩
def tY107_61:Pass86.Tag:=⟨rootY107_61,vY107_61,by decide,by decide,packY107_61⟩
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
def vY106_61:Shape:= ⟨803131929706738176000,3273992767539274291200,38334063535064064000⟩
def rootY106_61:Shape:= ⟨106,61,19⟩
def tY106_61al:Shape:= ⟨12893472024686557867,114553294037107421867,165772455013680247467⟩
theorem fY106_61al:Front rootY106_61 vY106_61 tY106_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY106_61al:Back rootY106_61 tY106_61al 95 2 54:=
  (Back.join 28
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
    (back (by unfold Three; decide +kernel)))))
    (Back.join 41
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 45
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY106_61ahl:Shape:= ⟨7163232505033175040,114321804628125081600,177822299374088601600⟩
theorem fY106_61ahl:Front rootY106_61 vY106_61 tY106_61ahl 90 31 45:=
  (Front.join 38
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY106_61ahl:Back rootY106_61 tY106_61ahl 105 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY106_61ahh:Shape:= ⟨3582031125505044480,114321804628125081600,177822299374088601600⟩
theorem fY106_61ahh:Front rootY106_61 vY106_61 tY106_61ahh 90 46 59:=
  (Front.join 52
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY106_61ahh:Back rootY106_61 tY106_61ahh 105 2 15:=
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
def tY106_61bl:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY106_61bl:Front rootY106_61 vY106_61 tY106_61bl 105 2 30:=
  (Front.join 16
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY106_61bl:Back rootY106_61 tY106_61bl 15 2 45:=
  (Back.join 23
    (Back.join 12
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 34
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY106_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY106_61bhl:Front rootY106_61 vY106_61 tY106_61bhl 105 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY106_61bhl:Back rootY106_61 tY106_61bhl 15 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY106_61bhh:Shape:= ⟨3582031125505044480,23006005967562178560,33280598782291230720⟩
theorem fY106_61bhh:Front rootY106_61 vY106_61 tY106_61bhh 105 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY106_61bhh:Back rootY106_61 tY106_61bhh 15 2 15:=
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
theorem checkY106_61 (ha:Ray a):PairCheck rootY106_61 vY106_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY106_61 106 61 z ≤ dot vY106_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 106 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY106_61a :x.j ≤ 30
    · exact pair fY106_61al gY106_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY106_61ah :x.j ≤ 45
      · exact pair fY106_61ahl gY106_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY106_61ahh gY106_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY106_61b :x.j ≤ 30
    · exact pair fY106_61bl gY106_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY106_61bh :x.j ≤ 45
      · exact pair fY106_61bhl gY106_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY106_61bhh gY106_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY106_61:Packing rootY106_61 vY106_61:=
  ⟨checkY106_61 (Or.inl rfl),checkY106_61 (Or.inr (Or.inl rfl)),checkY106_61 (Or.inr (Or.inr rfl))⟩
def tY106_61:Pass86.Tag:=⟨rootY106_61,vY106_61,by decide,by decide,packY106_61⟩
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
def vY143_61:Shape:= ⟨803131929706738176000,4295117077936657920000,49300771742359142400⟩
def rootY143_61:Shape:= ⟨143,61,19⟩
def tY143_61al:Shape:= ⟨12893472024686557867,131700471988128989867,191559088000820906667⟩
theorem fY143_61al:Front rootY143_61 vY143_61 tY143_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY143_61al:Back rootY143_61 tY143_61al 113 2 54:=
  (Back.join 28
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
    (back (by unfold Three; decide +kernel)))))
    (Back.join 41
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 45
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY143_61ahl:Shape:= ⟨7163232505033175040,147757338284824627200,229634599987762560000⟩
theorem fY143_61ahl:Front rootY143_61 vY143_61 tY143_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY143_61ahl:Back rootY143_61 tY143_61ahl 136 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY143_61ahh:Shape:= ⟨3582031125505044480,154228731895798732800,239662787203312358400⟩
theorem fY143_61ahh:Front rootY143_61 vY143_61 tY143_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY143_61ahh:Back rootY143_61 tY143_61ahh 142 2 15:=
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
def tY143_61blll:Shape:= ⟨11460900703220025600,70766768854184140800,100688827366015104000⟩
theorem fY143_61blll:Front rootY143_61 vY143_61 tY143_61blll 142 2 9:=
  (front (by unfold Three; decide +kernel))
theorem gY143_61blll:Back rootY143_61 tY143_61blll 52 2 50:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (Back.join 32
    (back (by unfold Three; decide +kernel))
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
def tY143_61bllh:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY143_61bllh:Front rootY143_61 vY143_61 tY143_61bllh 142 10 16:=
  (front (by unfold Three; decide +kernel))
theorem gY143_61bllh:Back rootY143_61 tY143_61bllh 52 2 51:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 39
    (Back.join 33
    (Back.join 30
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 36
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 45
    (Back.join 42
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY143_61blh:Shape:= ⟨10028334830112153600,67935944341872713143,97206729319381500343⟩
theorem fY143_61blh:Front rootY143_61 vY143_61 tY143_61blh 142 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY143_61blh:Back rootY143_61 tY143_61blh 52 2 44:=
  (Back.join 23
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 18
    (Back.join 15
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 34
    (Back.join 29
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY143_61bhl:Shape:= ⟨7163232505033175040,62236483370375639040,90243227537570104320⟩
theorem fY143_61bhl:Front rootY143_61 vY143_61 tY143_61bhl 142 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY143_61bhl:Back rootY143_61 tY143_61bhl 52 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY143_61bhhl:Shape:= ⟨3582031125505044480,57157827731187148800,89239978970065382400⟩
theorem fY143_61bhhl:Front rootY143_61 vY143_61 tY143_61bhhl 142 46 52:=
  (front (by unfold Three; decide +kernel))
theorem gY143_61bhhl:Back rootY143_61 tY143_61bhhl 52 2 15:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY143_61bhhhl:Shape:= ⟨1433969331251712000,57157827731187148800,89239978970065382400⟩
theorem fY143_61bhhhl:Front rootY143_61 vY143_61 tY143_61bhhhl 142 53 56:=
  (front (by unfold Three; decide +kernel))
theorem gY143_61bhhhl:Back rootY143_61 tY143_61bhhhl 52 2 8:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
def tY143_61bhhhhlla:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_61bhhhhlla:Front rootY143_61 vY143_61 tY143_61bhhhhlla 116 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY143_61bhhhhlla:Back rootY143_61 tY143_61bhhhhlla 52 2 4:=
  (back (by unfold Three; decide +kernel))
def tY143_61bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fY143_61bhhhhllb:Front rootY143_61 vY143_61 tY143_61bhhhhllb 142 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY143_61bhhhhllb:Back rootY143_61 tY143_61bhhhhllb 26 2 4:=
  (back (by unfold Three; decide +kernel))
def tY143_61bhhhhlh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_61bhhhhlh:Front rootY143_61 vY143_61 tY143_61bhhhhlh 142 58 58:=
  (front (by unfold Three; decide +kernel))
theorem gY143_61bhhhhlh:Back rootY143_61 tY143_61bhhhhlh 52 2 3:=
  (back (by unfold Three; decide +kernel))
def tY143_61bhhhhh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_61bhhhhh:Front rootY143_61 vY143_61 tY143_61bhhhhh 142 59 59:=
  (front (by unfold Three; decide +kernel))
theorem gY143_61bhhhhh:Back rootY143_61 tY143_61bhhhhh 52 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY143_61 (ha:Ray a):PairCheck rootY143_61 vY143_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY143_61 143 61 z ≤ dot vY143_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY143_61a :x.j ≤ 30
    · exact pair fY143_61al gY143_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY143_61ah :x.j ≤ 45
      · exact pair fY143_61ahl gY143_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_61ahh gY143_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY143_61b :x.j ≤ 30
    · by_cases hY143_61bl :x.j ≤ 16
      · by_cases hY143_61bll :x.j ≤ 9
        · exact pair fY143_61blll gY143_61blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY143_61bllh gY143_61bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_61blh gY143_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY143_61bh :x.j ≤ 45
      · exact pair fY143_61bhl gY143_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY143_61bhh :x.j ≤ 52
        · exact pair fY143_61bhhl gY143_61bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY143_61bhhh :x.j ≤ 56
          · exact pair fY143_61bhhhl gY143_61bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY143_61bhhhh :x.j ≤ 58
            · by_cases hY143_61bhhhhl :x.j ≤ 57
              · by_cases hY143_61bhhhhll :x.b ≤ 116
                · exact pair fY143_61bhhhhlla gY143_61bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY143_61bhhhhllb gY143_61bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY143_61bhhhhlh gY143_61bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY143_61bhhhhh gY143_61bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY143_61:Packing rootY143_61 vY143_61:=
  ⟨checkY143_61 (Or.inl rfl),checkY143_61 (Or.inr (Or.inl rfl)),checkY143_61 (Or.inr (Or.inr rfl))⟩
def tY143_61:Pass86.Tag:=⟨rootY143_61,vY143_61,by decide,by decide,packY143_61⟩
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
def vY141_61:Shape:= ⟨803131929706738176000,4239921169266529075200,48707976704126976000⟩
def rootY141_61:Shape:= ⟨141,61,19⟩
def tY141_61al:Shape:= ⟨12893472024686557867,130747850990850013867,190126497279313092267⟩
theorem fY141_61al:Front rootY141_61 vY141_61 tY141_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY141_61al:Back rootY141_61 tY141_61al 112 2 54:=
  (Back.join 28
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
    (back (by unfold Three; decide +kernel)))))
    (Back.join 41
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 45
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY141_61ahl:Shape:= ⟨7163232505033175040,146678772682995609600,227963235451837593600⟩
theorem fY141_61ahl:Front rootY141_61 vY141_61 tY141_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY141_61ahl:Back rootY141_61 tY141_61ahl 135 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY141_61ahh:Shape:= ⟨3582031125505044480,152071600692140697600,236320058131462425600⟩
theorem fY141_61ahh:Front rootY141_61 vY141_61 tY141_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY141_61ahh:Back rootY141_61 tY141_61ahh 140 2 15:=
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
def tY141_61bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY141_61bll:Front rootY141_61 vY141_61 tY141_61bll 140 2 16:=
  (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY141_61bll:Back rootY141_61 tY141_61bll 50 2 56:=
  (Back.join 29
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 43
    (Back.join 36
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY141_61blh:Shape:= ⟨10028334830112153600,66032096212001762743,94341547687345316572⟩
theorem fY141_61blh:Front rootY141_61 vY141_61 tY141_61blh 140 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY141_61blh:Back rootY141_61 tY141_61blh 50 2 44:=
  (Back.join 23
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 18
    (Back.join 15
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 34
    (Back.join 29
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY141_61bhl:Shape:= ⟨7163232505033175040,60335144196941291520,87378045565296921600⟩
theorem fY141_61bhl:Front rootY141_61 vY141_61 tY141_61bhl 140 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY141_61bhl:Back rootY141_61 tY141_61bhl 50 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY141_61bhh:Shape:= ⟨3582031125505044480,55000696527529113600,85897249898215449600⟩
theorem fY141_61bhh:Front rootY141_61 vY141_61 tY141_61bhh 140 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY141_61bhh:Back rootY141_61 tY141_61bhh 50 2 15:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY141_61 (ha:Ray a):PairCheck rootY141_61 vY141_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY141_61 141 61 z ≤ dot vY141_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY141_61a :x.j ≤ 30
    · exact pair fY141_61al gY141_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY141_61ah :x.j ≤ 45
      · exact pair fY141_61ahl gY141_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY141_61ahh gY141_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY141_61b :x.j ≤ 30
    · by_cases hY141_61bl :x.j ≤ 16
      · exact pair fY141_61bll gY141_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY141_61blh gY141_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY141_61bh :x.j ≤ 45
      · exact pair fY141_61bhl gY141_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY141_61bhh gY141_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY141_61:Packing rootY141_61 vY141_61:=
  ⟨checkY141_61 (Or.inl rfl),checkY141_61 (Or.inr (Or.inl rfl)),checkY141_61 (Or.inr (Or.inr rfl))⟩
def tY141_61:Pass86.Tag:=⟨rootY141_61,vY141_61,by decide,by decide,packY141_61⟩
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
def vY159_59:Shape:= ⟨748578217221759283200,4552118947812323635200,77730258873807820800⟩
def rootY159_59:Shape:= ⟨159,59,18⟩
def tY159_59al:Shape:= ⟨12177185803092841412,136947871582289871812,202892767412963097600⟩
theorem fY159_59al:Front rootY159_59 vY159_59 tY159_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY159_59al:Back rootY159_59 tY159_59al 120 2 53:=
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
def tY159_59ah:Shape:= ⟨6446967820480750934,171485781525063014400,266404619778111820800⟩
theorem fY159_59ah:Front rootY159_59 vY159_59 tY159_59ah 90 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY159_59ah:Back rootY159_59 tY159_59ah 158 2 29:=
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
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY159_59bl:Shape:= ⟨12893472024686557867,88832527110575069867,127092505532969258667⟩
theorem fY159_59bl:Front rootY159_59 vY159_59 tY159_59bl 158 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY159_59bl:Back rootY159_59 tY159_59bl 68 2 57:=
  (Back.join 29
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
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 43
    (Back.join 36
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 50
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY159_59bh:Shape:= ⟨6446967820480750934,76000521447960712534,115981811544864844800⟩
theorem fY159_59bh:Front rootY159_59 vY159_59 tY159_59bh 158 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (front (by unfold Three; decide +kernel)))))
theorem gY159_59bh:Back rootY159_59 tY159_59bh 68 2 29:=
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
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
theorem checkY159_59 (ha:Ray a):PairCheck rootY159_59 vY159_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY159_59 159 59 z ≤ dot vY159_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 159 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY159_59a :x.j ≤ 29
    · exact pair fY159_59al gY159_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY159_59ah gY159_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY159_59b :x.j ≤ 29
    · exact pair fY159_59bl gY159_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY159_59bh gY159_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY159_59:Packing rootY159_59 vY159_59:=
  ⟨checkY159_59 (Or.inl rfl),checkY159_59 (Or.inr (Or.inl rfl)),checkY159_59 (Or.inr (Or.inr rfl))⟩
def tY159_59:Pass86.Tag:=⟨rootY159_59,vY159_59,by decide,by decide,packY159_59⟩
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
def vY160_59:Shape:= ⟨748578217221759283200,4578728908774476441600,78125455730215065600⟩
def rootY160_59:Shape:= ⟨160,59,18⟩
def tY160_59al:Shape:= ⟨12177185803092841412,136947871582289871812,202892767412963097600⟩
theorem fY160_59al:Front rootY160_59 vY160_59 tY160_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY160_59al:Back rootY160_59 tY160_59al 120 2 53:=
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
def tY160_59ah:Shape:= ⟨6446967820480750934,172564347126892032000,268075984314036787200⟩
theorem fY160_59ah:Front rootY160_59 vY160_59 tY160_59ah 90 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY160_59ah:Back rootY160_59 tY160_59ah 159 2 29:=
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
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY160_59bl:Shape:= ⟨12893472024686557867,89785148107854045867,128525096254477073067⟩
theorem fY160_59bl:Front rootY160_59 vY160_59 tY160_59bl 159 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY160_59bl:Back rootY160_59 tY160_59bl 69 2 57:=
  (Back.join 29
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
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 43
    (Back.join 36
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 50
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY160_59bh:Shape:= ⟨6446967820480750934,76950703182037435734,117653176080789811200⟩
theorem fY160_59bh:Front rootY160_59 vY160_59 tY160_59bh 159 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (front (by unfold Three; decide +kernel)))))
theorem gY160_59bh:Back rootY160_59 tY160_59bh 69 2 29:=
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
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
theorem checkY160_59 (ha:Ray a):PairCheck rootY160_59 vY160_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY160_59 160 59 z ≤ dot vY160_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 160 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY160_59a :x.j ≤ 29
    · exact pair fY160_59al gY160_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY160_59ah gY160_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY160_59b :x.j ≤ 29
    · exact pair fY160_59bl gY160_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY160_59bh gY160_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY160_59:Packing rootY160_59 vY160_59:=
  ⟨checkY160_59 (Or.inl rfl),checkY160_59 (Or.inr (Or.inl rfl)),checkY160_59 (Or.inr (Or.inr rfl))⟩
def tY160_59:Pass86.Tag:=⟨rootY160_59,vY160_59,by decide,by decide,packY160_59⟩
end
end Koala6979.Solve12.Packs
