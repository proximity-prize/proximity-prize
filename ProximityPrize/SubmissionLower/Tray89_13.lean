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
def vY124_59:Shape:= ⟨748578217221759283200,3620770314136975411200,63898368899554252800⟩
def rootY124_59:Shape:= ⟨124,59,18⟩
def tY124_59al:Shape:= ⟨12177185803092841412,119803276380541277365,174059464489935468424⟩
theorem fY124_59al:Front rootY124_59 vY124_59 tY124_59al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY124_59al:Back rootY124_59 tY124_59al 102 2 53:=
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
def tY124_59ah:Shape:= ⟨6446967820480750934,133735985461047398400,207906861020737996800⟩
theorem fY124_59ah:Front rootY124_59 vY124_59 tY124_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY124_59ah:Back rootY124_59 tY124_59ah 123 2 29:=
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
def tY124_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY124_59bl:Front rootY124_59 vY124_59 tY124_59bl 123 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY124_59bl:Back rootY124_59 tY124_59bl 33 2 57:=
  (Back.join 29
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 43
    (Back.join 36
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY124_59bh:Shape:= ⟨6446967820480750934,42744160755275400534,61283379250926370134⟩
theorem fY124_59bh:Front rootY124_59 vY124_59 tY124_59bh 123 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY124_59bh:Back rootY124_59 tY124_59bh 33 2 29:=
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
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
theorem checkY124_59 (ha:Ray a):PairCheck rootY124_59 vY124_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY124_59 124 59 z ≤ dot vY124_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY124_59a :x.j ≤ 29
    · exact pair fY124_59al gY124_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY124_59ah gY124_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY124_59b :x.j ≤ 29
    · exact pair fY124_59bl gY124_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY124_59bh gY124_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY124_59:Packing rootY124_59 vY124_59:=
  ⟨checkY124_59 (Or.inl rfl),checkY124_59 (Or.inr (Or.inl rfl)),checkY124_59 (Or.inr (Or.inr rfl))⟩
def tY124_59:Pass86.Tag:=⟨rootY124_59,vY124_59,by decide,by decide,packY124_59⟩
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
def vY150_56:Shape:= ⟨670502023064976384000,4062037116911423385600,74568684022549862400⟩
def rootY150_56:Shape:= ⟨150,56,17⟩
def tY150_56al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fY150_56al:Front rootY150_56 vY150_56 tY150_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY150_56al:Back rootY150_56 tY150_56al 114 2 52:=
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
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY150_56ah:Shape:= ⟨6446967820480750934,161778691108601856000,251362338954787123200⟩
theorem fY150_56ah:Front rootY150_56 vY150_56 tY150_56ah 90 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY150_56ah:Back rootY150_56 tY150_56ah 149 2 27:=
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
def tY150_56bl:Shape:= ⟨12177185803092841412,78846743398586301742,112458062628405522071⟩
theorem fY150_56bl:Front rootY150_56 vY150_56 tY150_56bl 149 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY150_56bl:Back rootY150_56 tY150_56bl 59 2 54:=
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
    (back (by unfold Three; decide +kernel))))))
def tY150_56bh:Shape:= ⟨6446967820480750934,67448885841270203734,100939530721540147200⟩
theorem fY150_56bh:Front rootY150_56 vY150_56 tY150_56bh 149 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY150_56bh:Back rootY150_56 tY150_56bh 59 2 27:=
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
theorem checkY150_56 (ha:Ray a):PairCheck rootY150_56 vY150_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY150_56 150 56 z ≤ dot vY150_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY150_56a :x.j ≤ 28
    · exact pair fY150_56al gY150_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY150_56ah gY150_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY150_56b :x.j ≤ 28
    · exact pair fY150_56bl gY150_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY150_56bh gY150_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY150_56:Packing rootY150_56 vY150_56:=
  ⟨checkY150_56 (Or.inl rfl),checkY150_56 (Or.inr (Or.inl rfl)),checkY150_56 (Or.inr (Or.inr rfl))⟩
def tY150_56:Pass86.Tag:=⟨rootY150_56,vY150_56,by decide,by decide,packY150_56⟩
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
def vY152_55:Shape:= ⟨645546951002450534400,4035966445048230604800,52561144452636057600⟩
def rootY152_55:Shape:= ⟨152,55,17⟩
def tY152_55all:Shape:= ⟨9312054722513675816,106487574724813540431,159437289478913971200⟩
theorem fY152_55all:Front rootY152_55 vY152_55 tY152_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55all:Back rootY152_55 tY152_55all 94 2 39:=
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
def tY152_55alh:Shape:= ⟨9312054722513675816,124569548288174544739,191193215661488332800⟩
theorem fY152_55alh:Front rootY152_55 vY152_55 tY152_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55alh:Back rootY152_55 tY152_55alh 113 2 40:=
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
def tY152_55ahl:Shape:= ⟨6446967820480750934,144521641479337574400,224620506379987660800⟩
theorem fY152_55ahl:Front rootY152_55 vY152_55 tY152_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55ahl:Back rootY152_55 tY152_55ahl 133 2 27:=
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
def tY152_55ahh:Shape:= ⟨2865873228782361600,163935822312259891200,254705068026637056000⟩
theorem fY152_55ahh:Front rootY152_55 vY152_55 tY152_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY152_55ahh:Back rootY152_55 tY152_55ahh 151 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY152_55bllll:Shape:= ⟨11460900703220025600,79337613658592390400,113582144231719651200⟩
theorem fY152_55bllll:Front rootY152_55 vY152_55 tY152_55bllll 151 2 5:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55bllll:Back rootY152_55 tY152_55bllll 61 2 49:=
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
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY152_55blllh:Shape:= ⟨11460900703220025600,79337613658592390400,113582144231719651200⟩
theorem fY152_55blllh:Front rootY152_55 vY152_55 tY152_55blllh 151 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55blllh:Back rootY152_55 tY152_55blllh 61 2 49:=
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
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY152_55bllh:Shape:= ⟨10744616949412290560,77921605231632773120,111841076145254051840⟩
theorem fY152_55bllh:Front rootY152_55 vY152_55 tY152_55bllh 151 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55bllh:Back rootY152_55 tY152_55bllh 61 2 46:=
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
def tY152_55blh:Shape:= ⟨9312054722513675816,75082041693712848739,108359064695380294893⟩
theorem fY152_55blh:Front rootY152_55 vY152_55 tY152_55blh 151 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55blh:Back rootY152_55 tY152_55blh 61 2 40:=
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
    (back (by unfold Three; decide +kernel))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY152_55bhl:Shape:= ⟨6446967820480750934,69349249309423650134,104282259793390080000⟩
theorem fY152_55bhl:Front rootY152_55 vY152_55 tY152_55bhl 151 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55bhl:Back rootY152_55 tY152_55bhl 61 2 27:=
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
def tY152_55bhhl:Shape:= ⟨2865873228782361600,66864918147648307200,104282259793390080000⟩
theorem fY152_55bhhl:Front rootY152_55 vY152_55 tY152_55bhhl 151 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55bhhl:Back rootY152_55 tY152_55bhhl 61 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY152_55bhhhl:Shape:= ⟨1433969331251712000,66864918147648307200,104282259793390080000⟩
theorem fY152_55bhhhl:Front rootY152_55 vY152_55 tY152_55bhhhl 151 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55bhhhl:Back rootY152_55 tY152_55bhhhl 61 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY152_55bhhhhlla:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fY152_55bhhhhlla:Front rootY152_55 vY152_55 tY152_55bhhhhlla 121 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55bhhhhlla:Back rootY152_55 tY152_55bhhhhlla 61 2 4:=
  (back (by unfold Three; decide +kernel))
def tY152_55bhhhhllb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fY152_55bhhhhllb:Front rootY152_55 vY152_55 tY152_55bhhhhllb 151 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55bhhhhllb:Back rootY152_55 tY152_55bhhhhllb 30 2 4:=
  (back (by unfold Three; decide +kernel))
def tY152_55bhhhhlh:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fY152_55bhhhhlh:Front rootY152_55 vY152_55 tY152_55bhhhhlh 151 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55bhhhhlh:Back rootY152_55 tY152_55bhhhhlh 61 2 3:=
  (back (by unfold Three; decide +kernel))
def tY152_55bhhhhh:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fY152_55bhhhhh:Front rootY152_55 vY152_55 tY152_55bhhhhh 151 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY152_55bhhhhh:Back rootY152_55 tY152_55bhhhhh 61 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY152_55 (ha:Ray a):PairCheck rootY152_55 vY152_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY152_55 152 55 z ≤ dot vY152_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY152_55a :x.j ≤ 27
    · by_cases hY152_55al :x.j ≤ 14
      · exact pair fY152_55all gY152_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY152_55alh gY152_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY152_55ah :x.j ≤ 40
      · exact pair fY152_55ahl gY152_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY152_55ahh gY152_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY152_55b :x.j ≤ 27
    · by_cases hY152_55bl :x.j ≤ 14
      · by_cases hY152_55bll :x.j ≤ 8
        · by_cases hY152_55blll :x.j ≤ 5
          · exact pair fY152_55bllll gY152_55bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY152_55blllh gY152_55blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY152_55bllh gY152_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY152_55blh gY152_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY152_55bh :x.j ≤ 40
      · exact pair fY152_55bhl gY152_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY152_55bhh :x.j ≤ 47
        · exact pair fY152_55bhhl gY152_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY152_55bhhh :x.j ≤ 50
          · exact pair fY152_55bhhhl gY152_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY152_55bhhhh :x.j ≤ 52
            · by_cases hY152_55bhhhhl :x.j ≤ 51
              · by_cases hY152_55bhhhhll :x.b ≤ 121
                · exact pair fY152_55bhhhhlla gY152_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY152_55bhhhhllb gY152_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY152_55bhhhhlh gY152_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY152_55bhhhhh gY152_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY152_55:Packing rootY152_55 vY152_55:=
  ⟨checkY152_55 (Or.inl rfl),checkY152_55 (Or.inr (Or.inl rfl)),checkY152_55 (Or.inr (Or.inr rfl))⟩
def tY152_55:Pass86.Tag:=⟨rootY152_55,vY152_55,by decide,by decide,packY152_55⟩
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
def vY129_58:Shape:= ⟨722190554768511590400,3686904142155959040000,45447603993850060800⟩
def rootY129_58:Shape:= ⟨129,58,18⟩
def tY129_58al:Shape:= ⟨12177185803092841412,122660708914166043106,178357236712832906542⟩
theorem fY129_58al:Front rootY129_58 vY129_58 tY129_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY129_58al:Back rootY129_58 tY129_58al 105 2 53:=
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
def tY129_58ah:Shape:= ⟨6446967820480750934,139128813470192486400,216263683700362828800⟩
theorem fY129_58ah:Front rootY129_58 vY129_58 tY129_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY129_58ah:Back rootY129_58 tY129_58ah 128 2 28:=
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
def tY129_58bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY129_58bll:Front rootY129_58 vY129_58 tY129_58bll 128 2 15:=
  (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY129_58bll:Back rootY129_58 tY129_58bll 38 2 51:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 39
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 45
    (back (by unfold Three; decide +kernel))
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY129_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY129_58blh:Front rootY129_58 vY129_58 tY129_58blh 128 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY129_58blh:Back rootY129_58 tY129_58blh 38 2 42:=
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
    (back (by unfold Three; decide +kernel))))
    (Back.join 32
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY129_58bh:Shape:= ⟨6446967820480750934,47495069425659016534,68446334512395298134⟩
theorem fY129_58bh:Front rootY129_58 vY129_58 tY129_58bh 128 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY129_58bh:Back rootY129_58 tY129_58bh 38 2 28:=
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
theorem checkY129_58 (ha:Ray a):PairCheck rootY129_58 vY129_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY129_58 129 58 z ≤ dot vY129_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY129_58a :x.j ≤ 29
    · exact pair fY129_58al gY129_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY129_58ah gY129_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY129_58b :x.j ≤ 29
    · by_cases hY129_58bl :x.j ≤ 15
      · exact pair fY129_58bll gY129_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY129_58blh gY129_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY129_58bh gY129_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY129_58:Packing rootY129_58 vY129_58:=
  ⟨checkY129_58 (Or.inl rfl),checkY129_58 (Or.inr (Or.inl rfl)),checkY129_58 (Or.inr (Or.inr rfl))⟩
def tY129_58:Pass86.Tag:=⟨rootY129_58,vY129_58,by decide,by decide,packY129_58⟩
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
def vY149_54:Shape:= ⟨620690678769973248000,3863458671968528640000,99886000406202777600⟩
def rootY149_54:Shape:= ⟨149,54,16⟩
def tY149_54al:Shape:= ⟨11460900703220025600,127905734216905804800,189521851125563366400⟩
theorem fY149_54al:Front rootY149_54 vY149_54 tY149_54al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY149_54al:Back rootY149_54 tY149_54al 112 2 51:=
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
def tY149_54ah:Shape:= ⟨5730710763630451200,160700125506772838400,249690974418862156800⟩
theorem fY149_54ah:Front rootY149_54 vY149_54 tY149_54ah 90 28 52:=
  (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY149_54ah:Back rootY149_54 tY149_54ah 148 2 26:=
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
def tY149_54b:Shape:= ⟨11460900703220025600,76480665390456307200,109284371943151468800⟩
theorem fY149_54b:Front rootY149_54 vY149_54 tY149_54b 148 2 52:=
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
theorem gY149_54b:Back rootY149_54 tY149_54b 58 2 52:=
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
theorem checkY149_54 (ha:Ray a):PairCheck rootY149_54 vY149_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY149_54 149 54 z ≤ dot vY149_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY149_54a :x.j ≤ 27
    · exact pair fY149_54al gY149_54al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY149_54ah gY149_54ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY149_54b gY149_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY149_54:Packing rootY149_54 vY149_54:=
  ⟨checkY149_54 (Or.inl rfl),checkY149_54 (Or.inr (Or.inl rfl)),checkY149_54 (Or.inr (Or.inr rfl))⟩
def tY149_54:Pass86.Tag:=⟨rootY149_54,vY149_54,by decide,by decide,packY149_54⟩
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
def vY135_59:Shape:= ⟨748578217221759283200,3913479884720656281600,68245534320033945600⟩
def rootY135_59:Shape:= ⟨135,59,18⟩
def tY135_59al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fY135_59al:Front rootY135_59 vY135_59 tY135_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY135_59al:Back rootY135_59 tY135_59al 108 2 53:=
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
def tY135_59ah:Shape:= ⟨6446967820480750934,145600207081166592000,226291870915912627200⟩
theorem fY135_59ah:Front rootY135_59 vY135_59 tY135_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY135_59ah:Back rootY135_59 tY135_59ah 134 2 29:=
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
def tY135_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY135_59bl:Front rootY135_59 vY135_59 tY135_59bl 134 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY135_59bl:Back rootY135_59 tY135_59bl 44 2 57:=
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
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY135_59bh:Shape:= ⟨6446967820480750934,53196159830119355734,77041880826158011734⟩
theorem fY135_59bh:Front rootY135_59 vY135_59 tY135_59bh 134 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY135_59bh:Back rootY135_59 tY135_59bh 44 2 29:=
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
theorem checkY135_59 (ha:Ray a):PairCheck rootY135_59 vY135_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY135_59 135 59 z ≤ dot vY135_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY135_59a :x.j ≤ 29
    · exact pair fY135_59al gY135_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY135_59ah gY135_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY135_59b :x.j ≤ 29
    · exact pair fY135_59bl gY135_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY135_59bh gY135_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY135_59:Packing rootY135_59 vY135_59:=
  ⟨checkY135_59 (Or.inl rfl),checkY135_59 (Or.inr (Or.inl rfl)),checkY135_59 (Or.inr (Or.inr rfl))⟩
def tY135_59:Pass86.Tag:=⟨rootY135_59,vY135_59,by decide,by decide,packY135_59⟩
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
def vY148_58:Shape:= ⟨722190554768511590400,4184046057098468044800,51079156857055641600⟩
def rootY148_58:Shape:= ⟨148,58,18⟩
def tY148_58al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fY148_58al:Front rootY148_58 vY148_58 tY148_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY148_58al:Back rootY148_58 tY148_58al 114 2 53:=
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
def tY148_58ah:Shape:= ⟨6446967820480750934,159621559904943820800,248019609882937190400⟩
theorem fY148_58ah:Front rootY148_58 vY148_58 tY148_58ah 90 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY148_58ah:Back rootY148_58 tY148_58ah 147 2 28:=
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
def tY148_58blll:Shape:= ⟨12177185803092841412,76941788376169791248,109592881146473896659⟩
theorem fY148_58blll:Front rootY148_58 vY148_58 tY148_58blll 147 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58blll:Back rootY148_58 tY148_58blll 57 2 51:=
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
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY148_58bllh:Shape:= ⟨11460900703220025600,75528349301077612800,107851781180295408000⟩
theorem fY148_58bllh:Front rootY148_58 vY148_58 tY148_58bllh 147 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58bllh:Back rootY148_58 tY148_58bllh 57 2 49:=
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
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY148_58blh:Shape:= ⟨10028334830112153600,72695564666550089143,104369683399471959772⟩
theorem fY148_58blh:Front rootY148_58 vY148_58 tY148_58blh 147 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58blh:Back rootY148_58 tY148_58blh 57 2 42:=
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
    (Back.join 32
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 40
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY148_58bhl:Shape:= ⟨6446967820480750934,65548522373116757334,97596801649690214400⟩
theorem fY148_58bhl:Front rootY148_58 vY148_58 tY148_58bhl 147 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58bhl:Back rootY148_58 tY148_58bhl 57 2 28:=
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
def tY148_58bhhl:Shape:= ⟨2865873228782361600,62550655740332236800,97596801649690214400⟩
theorem fY148_58bhhl:Front rootY148_58 vY148_58 tY148_58bhhl 147 44 50:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58bhhl:Back rootY148_58 tY148_58bhhl 57 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY148_58bhhhl:Shape:= ⟨1433969331251712000,62550655740332236800,97596801649690214400⟩
theorem fY148_58bhhhl:Front rootY148_58 vY148_58 tY148_58bhhhl 147 51 53:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58bhhhl:Back rootY148_58 tY148_58bhhhl 57 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY148_58bhhhhlla:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fY148_58bhhhhlla:Front rootY148_58 vY148_58 tY148_58bhhhhlla 119 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58bhhhhlla:Back rootY148_58 tY148_58bhhhhlla 57 2 4:=
  (back (by unfold Three; decide +kernel))
def tY148_58bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fY148_58bhhhhllb:Front rootY148_58 vY148_58 tY148_58bhhhhllb 147 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58bhhhhllb:Back rootY148_58 tY148_58bhhhhllb 28 2 4:=
  (back (by unfold Three; decide +kernel))
def tY148_58bhhhhlh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fY148_58bhhhhlh:Front rootY148_58 vY148_58 tY148_58bhhhhlh 147 55 55:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58bhhhhlh:Back rootY148_58 tY148_58bhhhhlh 57 2 3:=
  (back (by unfold Three; decide +kernel))
def tY148_58bhhhhh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fY148_58bhhhhh:Front rootY148_58 vY148_58 tY148_58bhhhhh 147 56 56:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58bhhhhh:Back rootY148_58 tY148_58bhhhhh 57 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY148_58 (ha:Ray a):PairCheck rootY148_58 vY148_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY148_58 148 58 z ≤ dot vY148_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY148_58a :x.j ≤ 29
    · exact pair fY148_58al gY148_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY148_58ah gY148_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY148_58b :x.j ≤ 29
    · by_cases hY148_58bl :x.j ≤ 15
      · by_cases hY148_58bll :x.j ≤ 8
        · exact pair fY148_58blll gY148_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY148_58bllh gY148_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY148_58blh gY148_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY148_58bh :x.j ≤ 43
      · exact pair fY148_58bhl gY148_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY148_58bhh :x.j ≤ 50
        · exact pair fY148_58bhhl gY148_58bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY148_58bhhh :x.j ≤ 53
          · exact pair fY148_58bhhhl gY148_58bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY148_58bhhhh :x.j ≤ 55
            · by_cases hY148_58bhhhhl :x.j ≤ 54
              · by_cases hY148_58bhhhhll :x.b ≤ 119
                · exact pair fY148_58bhhhhlla gY148_58bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY148_58bhhhhllb gY148_58bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY148_58bhhhhlh gY148_58bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY148_58bhhhhh gY148_58bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY148_58:Packing rootY148_58 vY148_58:=
  ⟨checkY148_58 (Or.inl rfl),checkY148_58 (Or.inr (Or.inl rfl)),checkY148_58 (Or.inr (Or.inr rfl))⟩
def tY148_58:Pass86.Tag:=⟨rootY148_58,vY148_58,by decide,by decide,packY148_58⟩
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
def vY121_58:Shape:= ⟨722190554768511590400,3477581230601218406400,43076423840921395200⟩
def rootY121_58:Shape:= ⟨121,58,18⟩
def tY121_58al:Shape:= ⟨12177185803092841412,118850798869333022118,172626873748969655718⟩
theorem fY121_58al:Front rootY121_58 vY121_58 tY121_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY121_58al:Back rootY121_58 tY121_58al 101 2 53:=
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
def tY121_58ah:Shape:= ⟨6446967820480750934,130500288655560345600,202892767412963097600⟩
theorem fY121_58ah:Front rootY121_58 vY121_58 tY121_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY121_58ah:Back rootY121_58 tY121_58ah 120 2 28:=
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
def tY121_58bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY121_58bll:Front rootY121_58 vY121_58 tY121_58bll 120 2 15:=
  (front (by unfold Three; decide +kernel))
theorem gY121_58bll:Back rootY121_58 tY121_58bll 30 2 49:=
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
def tY121_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY121_58blh:Front rootY121_58 vY121_58 tY121_58blh 120 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY121_58blh:Back rootY121_58 tY121_58blh 30 2 42:=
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
def tY121_58bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fY121_58bh:Front rootY121_58 vY121_58 tY121_58bh 120 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY121_58bh:Back rootY121_58 tY121_58bh 30 2 28:=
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
theorem checkY121_58 (ha:Ray a):PairCheck rootY121_58 vY121_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY121_58 121 58 z ≤ dot vY121_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY121_58a :x.j ≤ 29
    · exact pair fY121_58al gY121_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY121_58ah gY121_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY121_58b :x.j ≤ 29
    · by_cases hY121_58bl :x.j ≤ 15
      · exact pair fY121_58bll gY121_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY121_58blh gY121_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY121_58bh gY121_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY121_58:Packing rootY121_58 vY121_58:=
  ⟨checkY121_58 (Or.inl rfl),checkY121_58 (Or.inr (Or.inl rfl)),checkY121_58 (Or.inr (Or.inr rfl))⟩
def tY121_58:Pass86.Tag:=⟨rootY121_58,vY121_58,by decide,by decide,packY121_58⟩
end
end Koala6979.Solve12.Packs
