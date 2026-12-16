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
def vY124_53:Shape:= ⟨596723600080359014400,3196130736220252876800,64688762612368742400⟩
def rootY124_53:Shape:= ⟨124,53,16⟩
def tY124_53al:Shape:= ⟨11460900703220025600,114573308965604083200,166588002457393900800⟩
theorem fY124_53al:Front rootY124_53 vY124_53 tY124_53al 90 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY124_53al:Back rootY124_53 tY124_53al 98 2 50:=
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
def tY124_53ah:Shape:= ⟨5730710763630451200,133735985461047398400,207906861020737996800⟩
theorem fY124_53ah:Front rootY124_53 vY124_53 tY124_53ah 90 27 51:=
  (Front.join 39
    (Front.join 33
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY124_53ah:Back rootY124_53 tY124_53ah 123 2 26:=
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
def tY124_53bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY124_53bl:Front rootY124_53 vY124_53 tY124_53bl 123 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY124_53bl:Back rootY124_53 tY124_53bl 33 2 51:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 45
    (Back.join 42
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY124_53bh:Shape:= ⟨5730710763630451200,41307074490505843200,59542939393304928000⟩
theorem fY124_53bh:Front rootY124_53 vY124_53 tY124_53bh 123 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY124_53bh:Back rootY124_53 tY124_53bh 33 2 26:=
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
theorem checkY124_53 (ha:Ray a):PairCheck rootY124_53 vY124_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY124_53 124 53 z ≤ dot vY124_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY124_53a :x.j ≤ 26
    · exact pair fY124_53al gY124_53al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY124_53ah gY124_53ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY124_53b :x.j ≤ 26
    · exact pair fY124_53bl gY124_53bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY124_53bh gY124_53bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY124_53:Packing rootY124_53 vY124_53:=
  ⟨checkY124_53 (Or.inl rfl),checkY124_53 (Or.inr (Or.inl rfl)),checkY124_53 (Or.inr (Or.inr rfl))⟩
def tY124_53:Pass86.Tag:=⟨rootY124_53,vY124_53,by decide,by decide,packY124_53⟩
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
def vY120_61:Shape:= ⟨803131929706738176000,3660364128230176204800,42483628802689228800⟩
def rootY120_61:Shape:= ⟨120,61,19⟩
def tY120_61al:Shape:= ⟨12893472024686557867,121221641018060253867,175800590064234948267⟩
theorem fY120_61al:Front rootY120_61 vY120_61 tY120_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY120_61al:Back rootY120_61 tY120_61al 102 2 54:=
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
def tY120_61ahl:Shape:= ⟨7163232505033175040,129421723053731328000,201221402877038131200⟩
theorem fY120_61ahl:Front rootY120_61 vY120_61 tY120_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY120_61ahl:Back rootY120_61 tY120_61ahl 119 2 30:=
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
def tY120_61ahh:Shape:= ⟨3582031125505044480,129421723053731328000,201221402877038131200⟩
theorem fY120_61ahh:Front rootY120_61 vY120_61 tY120_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY120_61ahh:Back rootY120_61 tY120_61ahh 119 2 15:=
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
def tY120_61bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY120_61bll:Front rootY120_61 vY120_61 tY120_61bll 119 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY120_61bll:Back rootY120_61 tY120_61bll 29 2 50:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY120_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY120_61blh:Front rootY120_61 vY120_61 tY120_61blh 119 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY120_61blh:Back rootY120_61 tY120_61blh 29 2 44:=
  (Back.join 23
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 34
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY120_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY120_61bhl:Front rootY120_61 vY120_61 tY120_61bhl 119 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY120_61bhl:Back rootY120_61 tY120_61bhl 29 2 30:=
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
def tY120_61bhh:Shape:= ⟨3582031125505044480,33120870476837253120,50798594643791155200⟩
theorem fY120_61bhh:Front rootY120_61 vY120_61 tY120_61bhh 119 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY120_61bhh:Back rootY120_61 tY120_61bhh 29 2 15:=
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
theorem checkY120_61 (ha:Ray a):PairCheck rootY120_61 vY120_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY120_61 120 61 z ≤ dot vY120_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY120_61a :x.j ≤ 30
    · exact pair fY120_61al gY120_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY120_61ah :x.j ≤ 45
      · exact pair fY120_61ahl gY120_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY120_61ahh gY120_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY120_61b :x.j ≤ 30
    · by_cases hY120_61bl :x.j ≤ 16
      · exact pair fY120_61bll gY120_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY120_61blh gY120_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY120_61bh :x.j ≤ 45
      · exact pair fY120_61bhl gY120_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY120_61bhh gY120_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY120_61:Packing rootY120_61 vY120_61:=
  ⟨checkY120_61 (Or.inl rfl),checkY120_61 (Or.inr (Or.inl rfl)),checkY120_61 (Or.inr (Or.inr rfl))⟩
def tY120_61:Pass86.Tag:=⟨rootY120_61,vY120_61,by decide,by decide,packY120_61⟩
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
def vY139_50:Shape:= ⟨527242948267907174400,3321568923484888166400,71011912314884659200⟩
def rootY139_50:Shape:= ⟨139,50,15⟩
def tY139_50al:Shape:= ⟨10744616949412290560,118863330451089367040,176150934838163635200⟩
theorem fY139_50al:Front rootY139_50 vY139_50 tY139_50al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY139_50al:Back rootY139_50 tY139_50al 104 2 48:=
  (Back.join 25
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
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY139_50ah:Shape:= ⟨5730710763630451200,149914469488482662400,232977329059612492800⟩
theorem fY139_50ah:Front rootY139_50 vY139_50 tY139_50ah 90 26 48:=
  (Front.join 37
    (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY139_50ah:Back rootY139_50 tY139_50ah 138 2 24:=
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
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY139_50bl:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY139_50bl:Front rootY139_50 vY139_50 tY139_50bl 138 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY139_50bl:Back rootY139_50 tY139_50bl 48 2 48:=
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
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY139_50bh:Shape:= ⟨5730710763630451200,55550653264648243200,82554520826365516800⟩
theorem fY139_50bh:Front rootY139_50 vY139_50 tY139_50bh 138 26 48:=
  (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY139_50bh:Back rootY139_50 tY139_50bh 48 2 24:=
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
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkY139_50 (ha:Ray a):PairCheck rootY139_50 vY139_50 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY139_50 139 50 z ≤ dot vY139_50 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY139_50a :x.j ≤ 25
    · exact pair fY139_50al gY139_50al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY139_50ah gY139_50ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY139_50b :x.j ≤ 25
    · exact pair fY139_50bl gY139_50bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY139_50bh gY139_50bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY139_50:Packing rootY139_50 vY139_50:=
  ⟨checkY139_50 (Or.inl rfl),checkY139_50 (Or.inr (Or.inl rfl)),checkY139_50 (Or.inr (Or.inr rfl))⟩
def tY139_50:Pass86.Tag:=⟨rootY139_50,vY139_50,by decide,by decide,packY139_50⟩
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
def vY156_53:Shape:= ⟨596723600080359014400,3955963702002944716800,77335062017400576000⟩
def rootY156_53:Shape:= ⟨156,53,16⟩
def tY156_53al:Shape:= ⟨11460900703220025600,129810366395663193600,192864580197413299200⟩
theorem fY156_53al:Front rootY156_53 vY156_53 tY156_53al 90 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY156_53al:Back rootY156_53 tY156_53al 114 2 50:=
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
def tY156_53ah:Shape:= ⟨5730710763630451200,163935822312259891200,254705068026637056000⟩
theorem fY156_53ah:Front rootY156_53 vY156_53 tY156_53ah 90 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY156_53ah:Back rootY156_53 tY156_53ah 151 2 26:=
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
def tY156_53bl:Shape:= ⟨11460900703220025600,83146878016107168000,119312507283143894400⟩
theorem fY156_53bl:Front rootY156_53 vY156_53 tY156_53bl 155 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY156_53bl:Back rootY156_53 tY156_53bl 65 2 51:=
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
def tY156_53bh:Shape:= ⟨5730710763630451200,71693375875342963200,110967717937089945600⟩
theorem fY156_53bh:Front rootY156_53 vY156_53 tY156_53bh 155 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY156_53bh:Back rootY156_53 tY156_53bh 65 2 26:=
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
theorem checkY156_53 (ha:Ray a):PairCheck rootY156_53 vY156_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY156_53 156 53 z ≤ dot vY156_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 156 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY156_53a :x.j ≤ 26
    · exact pair fY156_53al gY156_53al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY156_53ah gY156_53ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY156_53b :x.j ≤ 26
    · exact pair fY156_53bl gY156_53bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY156_53bh gY156_53bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY156_53:Packing rootY156_53 vY156_53:=
  ⟨checkY156_53 (Or.inl rfl),checkY156_53 (Or.inr (Or.inl rfl)),checkY156_53 (Or.inr (Or.inr rfl))⟩
def tY156_53:Pass86.Tag:=⟨rootY156_53,vY156_53,by decide,by decide,packY156_53⟩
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
def vY97_59:Shape:= ⟨748578217221759283200,2902301368158849638400,53228053776558643200⟩
def rootY97_59:Shape:= ⟨97,59,18⟩
def tY97_59al:Shape:= ⟨12177185803092841412,107421068734833959153,155435784857379903248⟩
theorem fY97_59al:Front rootY97_59 vY97_59 tY97_59al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 12
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 22
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))
theorem gY97_59al:Back rootY97_59 tY97_59al 89 2 53:=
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
def tY97_59ah:Shape:= ⟨6446967820480750934,104614714211663923200,162780018550763904000⟩
theorem fY97_59ah:Front rootY97_59 vY97_59 tY97_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (Front.join 33
    (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 50
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (front (by unfold Three; decide +kernel)))))
theorem gY97_59ah:Back rootY97_59 tY97_59ah 96 2 29:=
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
def tY97_59b:Shape:= ⟨4298234788440473600,27320791970676736000,39322863743414707200⟩
theorem fY97_59b:Front rootY97_59 vY97_59 tY97_59b 96 2 57:=
  (Front.join 29
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY97_59b:Back rootY97_59 tY97_59b 6 2 18:=
  (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkY97_59 (ha:Ray a):PairCheck rootY97_59 vY97_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY97_59 97 59 z ≤ dot vY97_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 97 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY97_59a :x.j ≤ 29
    · exact pair fY97_59al gY97_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY97_59ah gY97_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY97_59b gY97_59b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY97_59:Packing rootY97_59 vY97_59:=
  ⟨checkY97_59 (Or.inl rfl),checkY97_59 (Or.inr (Or.inl rfl)),checkY97_59 (Or.inr (Or.inr rfl))⟩
def tY97_59:Pass86.Tag:=⟨rootY97_59,vY97_59,by decide,by decide,packY97_59⟩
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
def vY136_56:Shape:= ⟨670502023064976384000,3709553928911389900800,69035928032848435200⟩
def rootY136_56:Shape:= ⟨136,56,17⟩
def tY136_56al:Shape:= ⟨12177185803092841412,124565663936582553600,181222418194764531953⟩
theorem fY136_56al:Front rootY136_56 vY136_56 tY136_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY136_56al:Back rootY136_56 tY136_56al 107 2 52:=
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
def tY136_56ah:Shape:= ⟨6446967820480750934,146678772682995609600,227963235451837593600⟩
theorem fY136_56ah:Front rootY136_56 vY136_56 tY136_56ah 90 29 54:=
  (Front.join 41
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY136_56ah:Back rootY136_56 tY136_56ah 135 2 27:=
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
def tY136_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY136_56bl:Front rootY136_56 vY136_56 tY136_56bl 135 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY136_56bl:Back rootY136_56 tY136_56bl 45 2 54:=
  (Back.join 28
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
    (Back.join 41
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 45
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY136_56bh:Shape:= ⟨6446967820480750934,54146341564196078934,78474471878451797334⟩
theorem fY136_56bh:Front rootY136_56 vY136_56 tY136_56bh 135 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY136_56bh:Back rootY136_56 tY136_56bh 45 2 27:=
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
theorem checkY136_56 (ha:Ray a):PairCheck rootY136_56 vY136_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY136_56 136 56 z ≤ dot vY136_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY136_56a :x.j ≤ 28
    · exact pair fY136_56al gY136_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY136_56ah gY136_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY136_56b :x.j ≤ 28
    · exact pair fY136_56bl gY136_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY136_56bh gY136_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY136_56:Packing rootY136_56 vY136_56:=
  ⟨checkY136_56 (Or.inl rfl),checkY136_56 (Or.inr (Or.inl rfl)),checkY136_56 (Or.inr (Or.inr rfl))⟩
def tY136_56:Pass86.Tag:=⟨rootY136_56,vY136_56,by decide,by decide,packY136_56⟩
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
def vY131_61:Shape:= ⟨803131929706738176000,3963941625915884851200,45744001512966144000⟩
def rootY131_61:Shape:= ⟨131,61,19⟩
def tY131_61al:Shape:= ⟨12893472024686557867,125984746004455133867,182963543671774020267⟩
theorem fY131_61al:Front rootY131_61 vY131_61 tY131_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY131_61al:Back rootY131_61 tY131_61al 107 2 54:=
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
def tY131_61ahl:Shape:= ⟨7163232505033175040,141285944673850521600,219606412772212761600⟩
theorem fY131_61ahl:Front rootY131_61 vY131_61 tY131_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY131_61ahl:Back rootY131_61 tY131_61ahl 130 2 30:=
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
def tY131_61ahh:Shape:= ⟨3582031125505044480,141285944673850521600,219606412772212761600⟩
theorem fY131_61ahh:Front rootY131_61 vY131_61 tY131_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY131_61ahh:Back rootY131_61 tY131_61ahh 130 2 15:=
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
def tY131_61bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY131_61bll:Front rootY131_61 vY131_61 tY131_61bll 130 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY131_61bll:Back rootY131_61 tY131_61bll 40 2 53:=
  (Back.join 27
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 40
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY131_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY131_61blh:Front rootY131_61 vY131_61 tY131_61blh 130 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY131_61blh:Back rootY131_61 tY131_61blh 40 2 44:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY131_61bhl:Shape:= ⟨7163232505033175040,50828448329769553920,73052135703931008000⟩
theorem fY131_61bhl:Front rootY131_61 vY131_61 tY131_61bhl 130 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY131_61bhl:Back rootY131_61 tY131_61bhl 40 2 30:=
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
def tY131_61bhh:Shape:= ⟨3582031125505044480,44215040509238937600,69183604538965785600⟩
theorem fY131_61bhh:Front rootY131_61 vY131_61 tY131_61bhh 130 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY131_61bhh:Back rootY131_61 tY131_61bhh 40 2 15:=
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
theorem checkY131_61 (ha:Ray a):PairCheck rootY131_61 vY131_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY131_61 131 61 z ≤ dot vY131_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY131_61a :x.j ≤ 30
    · exact pair fY131_61al gY131_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY131_61ah :x.j ≤ 45
      · exact pair fY131_61ahl gY131_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY131_61ahh gY131_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY131_61b :x.j ≤ 30
    · by_cases hY131_61bl :x.j ≤ 16
      · exact pair fY131_61bll gY131_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY131_61blh gY131_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY131_61bh :x.j ≤ 45
      · exact pair fY131_61bhl gY131_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY131_61bhh gY131_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY131_61:Packing rootY131_61 vY131_61:=
  ⟨checkY131_61 (Or.inl rfl),checkY131_61 (Or.inr (Or.inl rfl)),checkY131_61 (Or.inr (Or.inr rfl))⟩
def tY131_61:Pass86.Tag:=⟨rootY131_61,vY131_61,by decide,by decide,packY131_61⟩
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
def vY135_56:Shape:= ⟨670502023064976384000,3684376558339958937600,68640731176441190400⟩
def rootY135_56:Shape:= ⟨135,56,17⟩
def tY135_56al:Shape:= ⟨12177185803092841412,123613186425374298353,179789827453798719248⟩
theorem fY135_56al:Front rootY135_56 vY135_56 tY135_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY135_56al:Back rootY135_56 tY135_56al 106 2 52:=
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
def tY135_56ah:Shape:= ⟨6446967820480750934,145600207081166592000,226291870915912627200⟩
theorem fY135_56ah:Front rootY135_56 vY135_56 tY135_56ah 90 29 54:=
  (Front.join 41
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY135_56ah:Back rootY135_56 tY135_56ah 134 2 27:=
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
def tY135_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY135_56bl:Front rootY135_56 vY135_56 tY135_56bl 134 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY135_56bl:Back rootY135_56 tY135_56bl 44 2 54:=
  (Back.join 28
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
    (Back.join 41
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 45
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY135_56bh:Shape:= ⟨6446967820480750934,53196159830119355734,77041880826158011734⟩
theorem fY135_56bh:Front rootY135_56 vY135_56 tY135_56bh 134 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY135_56bh:Back rootY135_56 tY135_56bh 44 2 27:=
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
theorem checkY135_56 (ha:Ray a):PairCheck rootY135_56 vY135_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY135_56 135 56 z ≤ dot vY135_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY135_56a :x.j ≤ 28
    · exact pair fY135_56al gY135_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY135_56ah gY135_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY135_56b :x.j ≤ 28
    · exact pair fY135_56bl gY135_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY135_56bh gY135_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY135_56:Packing rootY135_56 vY135_56:=
  ⟨checkY135_56 (Or.inl rfl),checkY135_56 (Or.inr (Or.inl rfl)),checkY135_56 (Or.inr (Or.inr rfl))⟩
def tY135_56:Pass86.Tag:=⟨rootY135_56,vY135_56,by decide,by decide,packY135_56⟩
end
end Koala6979.Solve12.Packs
