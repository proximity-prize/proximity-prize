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
def vY118_61:Shape:= ⟨803131929706738176000,3605168219560047360000,41890833764457062400⟩
def rootY118_61:Shape:= ⟨118,61,19⟩
def tY118_61al:Shape:= ⟨12893472024686557867,120269020020781277867,174367999342727133867⟩
theorem fY118_61al:Front rootY118_61 vY118_61 tY118_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY118_61al:Back rootY118_61 tY118_61al 101 2 54:=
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
def tY118_61ahl:Shape:= ⟨7163232505033175040,127264591850073292800,197878673805188198400⟩
theorem fY118_61ahl:Front rootY118_61 vY118_61 tY118_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY118_61ahl:Back rootY118_61 tY118_61ahl 117 2 30:=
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
def tY118_61ahh:Shape:= ⟨3582031125505044480,127264591850073292800,197878673805188198400⟩
theorem fY118_61ahh:Front rootY118_61 vY118_61 tY118_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY118_61ahh:Back rootY118_61 tY118_61ahh 117 2 15:=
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
def tY118_61bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY118_61bll:Front rootY118_61 vY118_61 tY118_61bll 117 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY118_61bll:Back rootY118_61 tY118_61bll 27 2 49:=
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
def tY118_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY118_61blh:Front rootY118_61 vY118_61 tY118_61blh 117 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY118_61blh:Back rootY118_61 tY118_61blh 27 2 44:=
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
def tY118_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY118_61bhl:Front rootY118_61 vY118_61 tY118_61bhl 117 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY118_61bhl:Back rootY118_61 tY118_61bhl 27 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY118_61bhh:Shape:= ⟨3582031125505044480,31228312650931015680,47455865571941222400⟩
theorem fY118_61bhh:Front rootY118_61 vY118_61 tY118_61bhh 117 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY118_61bhh:Back rootY118_61 tY118_61bhh 27 2 15:=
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
theorem checkY118_61 (ha:Ray a):PairCheck rootY118_61 vY118_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY118_61 118 61 z ≤ dot vY118_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY118_61a :x.j ≤ 30
    · exact pair fY118_61al gY118_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY118_61ah :x.j ≤ 45
      · exact pair fY118_61ahl gY118_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY118_61ahh gY118_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY118_61b :x.j ≤ 30
    · by_cases hY118_61bl :x.j ≤ 16
      · exact pair fY118_61bll gY118_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY118_61blh gY118_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY118_61bh :x.j ≤ 45
      · exact pair fY118_61bhl gY118_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY118_61bhh gY118_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY118_61:Packing rootY118_61 vY118_61:=
  ⟨checkY118_61 (Or.inl rfl),checkY118_61 (Or.inr (Or.inl rfl)),checkY118_61 (Or.inr (Or.inr rfl))⟩
def tY118_61:Pass86.Tag:=⟨rootY118_61,vY118_61,by decide,by decide,packY118_61⟩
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
def vY130_55:Shape:= ⟨645546951002450534400,3491845426868574412800,46040399032082227200⟩
def rootY130_55:Shape:= ⟨130,55,17⟩
def tY130_55all:Shape:= ⟨9312054722513675816,96019063714446643200,141052279583739340800⟩
theorem fY130_55all:Front rootY130_55 vY130_55 tY130_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY130_55all:Back rootY130_55 tY130_55all 83 2 39:=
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
def tY130_55alh:Shape:= ⟨9312054722513675816,114101037277807647508,172808205766313702400⟩
theorem fY130_55alh:Front rootY130_55 vY130_55 tY130_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY130_55alh:Back rootY130_55 tY130_55alh 102 2 40:=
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
def tY130_55ahl:Shape:= ⟨6446967820480750934,132657419859218380800,206235496484813030400⟩
theorem fY130_55ahl:Front rootY130_55 vY130_55 tY130_55ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY130_55ahl:Back rootY130_55 tY130_55ahl 122 2 27:=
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
def tY130_55ahh:Shape:= ⟨2865873228782361600,140207379072021504000,217935048236287795200⟩
theorem fY130_55ahh:Front rootY130_55 vY130_55 tY130_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY130_55ahh:Back rootY130_55 tY130_55ahh 129 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY130_55blll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY130_55blll:Front rootY130_55 vY130_55 tY130_55blll 129 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY130_55blll:Back rootY130_55 tY130_55blll 39 2 45:=
  (Back.join 23
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 18
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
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
def tY130_55bllh:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY130_55bllh:Front rootY130_55 vY130_55 tY130_55bllh 129 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY130_55bllh:Back rootY130_55 tY130_55bllh 39 2 46:=
  (Back.join 24
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (Back.join 30
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY130_55blh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fY130_55blh:Front rootY130_55 vY130_55 tY130_55blh 129 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY130_55blh:Back rootY130_55 tY130_55blh 39 2 40:=
  (Back.join 21
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 31
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 36
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY130_55bhl:Shape:= ⟨6446967820480750934,48445251159735739734,69878925564689083734⟩
theorem fY130_55bhl:Front rootY130_55 vY130_55 tY130_55bhl 129 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY130_55bhl:Back rootY130_55 tY130_55bhl 39 2 27:=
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
def tY130_55bhh:Shape:= ⟨2865873228782361600,43136474907409920000,67512240003040819200⟩
theorem fY130_55bhh:Front rootY130_55 vY130_55 tY130_55bhh 129 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY130_55bhh:Back rootY130_55 tY130_55bhh 39 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY130_55 (ha:Ray a):PairCheck rootY130_55 vY130_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY130_55 130 55 z ≤ dot vY130_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY130_55a :x.j ≤ 27
    · by_cases hY130_55al :x.j ≤ 14
      · exact pair fY130_55all gY130_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_55alh gY130_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY130_55ah :x.j ≤ 40
      · exact pair fY130_55ahl gY130_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_55ahh gY130_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY130_55b :x.j ≤ 27
    · by_cases hY130_55bl :x.j ≤ 14
      · by_cases hY130_55bll :x.j ≤ 8
        · exact pair fY130_55blll gY130_55blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY130_55bllh gY130_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_55blh gY130_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY130_55bh :x.j ≤ 40
      · exact pair fY130_55bhl gY130_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_55bhh gY130_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY130_55:Packing rootY130_55 vY130_55:=
  ⟨checkY130_55 (Or.inl rfl),checkY130_55 (Or.inr (Or.inl rfl)),checkY130_55 (Or.inr (Or.inr rfl))⟩
def tY130_55:Pass86.Tag:=⟨rootY130_55,vY130_55,by decide,by decide,packY130_55⟩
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
def vY131_56:Shape:= ⟨670502023064976384000,3583667076054235084800,67059943750812211200⟩
def rootY131_56:Shape:= ⟨131,56,17⟩
def tY131_56al:Shape:= ⟨12177185803092841412,121708231402957787859,176924645971867093836⟩
theorem fY131_56al:Front rootY131_56 vY131_56 tY131_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY131_56al:Back rootY131_56 tY131_56al 104 2 52:=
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
def tY131_56ah:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fY131_56ah:Front rootY131_56 vY131_56 tY131_56ah 90 29 54:=
  (Front.join 41
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY131_56ah:Back rootY131_56 tY131_56ah 130 2 27:=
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
def tY131_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY131_56bl:Front rootY131_56 vY131_56 tY131_56bl 130 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY131_56bl:Back rootY131_56 tY131_56bl 40 2 54:=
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
def tY131_56bh:Shape:= ⟨6446967820480750934,49395432893812462934,71311516616982869334⟩
theorem fY131_56bh:Front rootY131_56 vY131_56 tY131_56bh 130 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY131_56bh:Back rootY131_56 tY131_56bh 40 2 27:=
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
theorem checkY131_56 (ha:Ray a):PairCheck rootY131_56 vY131_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY131_56 131 56 z ≤ dot vY131_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY131_56a :x.j ≤ 28
    · exact pair fY131_56al gY131_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY131_56ah gY131_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY131_56b :x.j ≤ 28
    · exact pair fY131_56bl gY131_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY131_56bh gY131_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY131_56:Packing rootY131_56 vY131_56:=
  ⟨checkY131_56 (Or.inl rfl),checkY131_56 (Or.inr (Or.inl rfl)),checkY131_56 (Or.inr (Or.inr rfl))⟩
def tY131_56:Pass86.Tag:=⟨rootY131_56,vY131_56,by decide,by decide,packY131_56⟩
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
def vY133_61:Shape:= ⟨803131929706738176000,4019137534586013696000,46336796551198310400⟩
def rootY133_61:Shape:= ⟨133,61,19⟩
def tY133_61al:Shape:= ⟨12893472024686557867,126937367001734109867,184396134393281834667⟩
theorem fY133_61al:Front rootY133_61 vY133_61 tY133_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY133_61al:Back rootY133_61 tY133_61al 108 2 54:=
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
def tY133_61ahl:Shape:= ⟨7163232505033175040,142364510275679539200,221277777308137728000⟩
theorem fY133_61ahl:Front rootY133_61 vY133_61 tY133_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY133_61ahl:Back rootY133_61 tY133_61ahl 131 2 30:=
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
def tY133_61ahh:Shape:= ⟨3582031125505044480,143443075877508556800,222949141844062694400⟩
theorem fY133_61ahh:Front rootY133_61 vY133_61 tY133_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY133_61ahh:Back rootY133_61 tY133_61ahh 132 2 15:=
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
def tY133_61bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY133_61bll:Front rootY133_61 vY133_61 tY133_61bll 132 2 16:=
  (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY133_61bll:Back rootY133_61 tY133_61bll 42 2 54:=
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
    (back (by unfold Three; decide +kernel))
    (Back.join 48
    (Back.join 45
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY133_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY133_61blh:Front rootY133_61 vY133_61 tY133_61blh 132 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY133_61blh:Back rootY133_61 tY133_61blh 42 2 44:=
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
def tY133_61bhl:Shape:= ⟨7163232505033175040,52729787503203901440,75917317676204190720⟩
theorem fY133_61bhl:Front rootY133_61 vY133_61 tY133_61bhl 132 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY133_61bhl:Back rootY133_61 tY133_61bhl 42 2 30:=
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
def tY133_61bhh:Shape:= ⟨3582031125505044480,46372171712896972800,72526333610815718400⟩
theorem fY133_61bhh:Front rootY133_61 vY133_61 tY133_61bhh 132 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY133_61bhh:Back rootY133_61 tY133_61bhh 42 2 15:=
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
theorem checkY133_61 (ha:Ray a):PairCheck rootY133_61 vY133_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY133_61 133 61 z ≤ dot vY133_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY133_61a :x.j ≤ 30
    · exact pair fY133_61al gY133_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY133_61ah :x.j ≤ 45
      · exact pair fY133_61ahl gY133_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY133_61ahh gY133_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY133_61b :x.j ≤ 30
    · by_cases hY133_61bl :x.j ≤ 16
      · exact pair fY133_61bll gY133_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY133_61blh gY133_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY133_61bh :x.j ≤ 45
      · exact pair fY133_61bhl gY133_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY133_61bhh gY133_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY133_61:Packing rootY133_61 vY133_61:=
  ⟨checkY133_61 (Or.inl rfl),checkY133_61 (Or.inr (Or.inl rfl)),checkY133_61 (Or.inr (Or.inr rfl))⟩
def tY133_61:Pass86.Tag:=⟨rootY133_61,vY133_61,by decide,by decide,packY133_61⟩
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
def vY135_61:Shape:= ⟨803131929706738176000,4074333443256142540800,46929591589430476800⟩
def rootY135_61:Shape:= ⟨135,61,19⟩
def tY135_61al:Shape:= ⟨12893472024686557867,127889987999013085867,185828725114789649067⟩
theorem fY135_61al:Front rootY135_61 vY135_61 tY135_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY135_61al:Back rootY135_61 tY135_61al 109 2 54:=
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
def tY135_61ahl:Shape:= ⟨7163232505033175040,143443075877508556800,222949141844062694400⟩
theorem fY135_61ahl:Front rootY135_61 vY135_61 tY135_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY135_61ahl:Back rootY135_61 tY135_61ahl 132 2 30:=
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
def tY135_61ahh:Shape:= ⟨3582031125505044480,145600207081166592000,226291870915912627200⟩
theorem fY135_61ahh:Front rootY135_61 vY135_61 tY135_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY135_61ahh:Back rootY135_61 tY135_61ahh 134 2 15:=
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
def tY135_61bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY135_61bll:Front rootY135_61 vY135_61 tY135_61bll 134 2 16:=
  (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY135_61bll:Back rootY135_61 tY135_61bll 44 2 54:=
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
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY135_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY135_61blh:Front rootY135_61 vY135_61 tY135_61blh 134 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY135_61blh:Back rootY135_61 tY135_61blh 44 2 44:=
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
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY135_61bhl:Shape:= ⟨7163232505033175040,54631126676638248960,78782499648477373440⟩
theorem fY135_61bhl:Front rootY135_61 vY135_61 tY135_61bhl 134 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY135_61bhl:Back rootY135_61 tY135_61bhl 44 2 30:=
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
def tY135_61bhh:Shape:= ⟨3582031125505044480,48529302916555008000,75869062682665651200⟩
theorem fY135_61bhh:Front rootY135_61 vY135_61 tY135_61bhh 134 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY135_61bhh:Back rootY135_61 tY135_61bhh 44 2 15:=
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
theorem checkY135_61 (ha:Ray a):PairCheck rootY135_61 vY135_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY135_61 135 61 z ≤ dot vY135_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY135_61a :x.j ≤ 30
    · exact pair fY135_61al gY135_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY135_61ah :x.j ≤ 45
      · exact pair fY135_61ahl gY135_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY135_61ahh gY135_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY135_61b :x.j ≤ 30
    · by_cases hY135_61bl :x.j ≤ 16
      · exact pair fY135_61bll gY135_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY135_61blh gY135_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY135_61bh :x.j ≤ 45
      · exact pair fY135_61bhl gY135_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY135_61bhh gY135_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY135_61:Packing rootY135_61 vY135_61:=
  ⟨checkY135_61 (Or.inl rfl),checkY135_61 (Or.inr (Or.inl rfl)),checkY135_61 (Or.inr (Or.inr rfl))⟩
def tY135_61:Pass86.Tag:=⟨rootY135_61,vY135_61,by decide,by decide,packY135_61⟩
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
def vY118_58:Shape:= ⟨722190554768511590400,3399085138768190668800,42187231283573145600⟩
def rootY118_58:Shape:= ⟨118,58,18⟩
def tY118_58al:Shape:= ⟨12177185803092841412,116945843846916511624,169761692267038030306⟩
theorem fY118_58al:Front rootY118_58 vY118_58 tY118_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY118_58al:Back rootY118_58 tY118_58al 99 2 53:=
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
def tY118_58ah:Shape:= ⟨6446967820480750934,127264591850073292800,197878673805188198400⟩
theorem fY118_58ah:Front rootY118_58 vY118_58 tY118_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY118_58ah:Back rootY118_58 tY118_58ah 117 2 28:=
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
def tY118_58bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY118_58bll:Front rootY118_58 vY118_58 tY118_58bll 117 2 15:=
  (front (by unfold Three; decide +kernel))
theorem gY118_58bll:Back rootY118_58 tY118_58bll 27 2 48:=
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
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY118_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY118_58blh:Front rootY118_58 vY118_58 tY118_58blh 117 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY118_58blh:Back rootY118_58 tY118_58blh 27 2 42:=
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
def tY118_58bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fY118_58bh:Front rootY118_58 vY118_58 tY118_58bh 117 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY118_58bh:Back rootY118_58 tY118_58bh 27 2 28:=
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
theorem checkY118_58 (ha:Ray a):PairCheck rootY118_58 vY118_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY118_58 118 58 z ≤ dot vY118_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY118_58a :x.j ≤ 29
    · exact pair fY118_58al gY118_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY118_58ah gY118_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY118_58b :x.j ≤ 29
    · by_cases hY118_58bl :x.j ≤ 15
      · exact pair fY118_58bll gY118_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY118_58blh gY118_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY118_58bh gY118_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY118_58:Packing rootY118_58 vY118_58:=
  ⟨checkY118_58 (Or.inl rfl),checkY118_58 (Or.inr (Or.inl rfl)),checkY118_58 (Or.inr (Or.inr rfl))⟩
def tY118_58:Pass86.Tag:=⟨rootY118_58,vY118_58,by decide,by decide,packY118_58⟩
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
def vY123_58:Shape:= ⟨722190554768511590400,3529911958489903564800,43669218879153561600⟩
def rootY123_58:Shape:= ⟨123,58,18⟩
def tY123_58al:Shape:= ⟨12177185803092841412,119803276380541277365,174059464489935468424⟩
theorem fY123_58al:Front rootY123_58 vY123_58 tY123_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY123_58al:Back rootY123_58 tY123_58al 102 2 53:=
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
def tY123_58ah:Shape:= ⟨6446967820480750934,132657419859218380800,206235496484813030400⟩
theorem fY123_58ah:Front rootY123_58 vY123_58 tY123_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY123_58ah:Back rootY123_58 tY123_58ah 122 2 28:=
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
def tY123_58bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY123_58bll:Front rootY123_58 vY123_58 tY123_58bll 122 2 15:=
  (front (by unfold Three; decide +kernel))
theorem gY123_58bll:Back rootY123_58 tY123_58bll 32 2 50:=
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
def tY123_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY123_58blh:Front rootY123_58 vY123_58 tY123_58blh 122 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY123_58blh:Back rootY123_58 tY123_58blh 32 2 42:=
  (Back.join 22
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY123_58bh:Shape:= ⟨6446967820480750934,41793979021198677334,59850788198632584534⟩
theorem fY123_58bh:Front rootY123_58 vY123_58 tY123_58bh 122 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY123_58bh:Back rootY123_58 tY123_58bh 32 2 28:=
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
theorem checkY123_58 (ha:Ray a):PairCheck rootY123_58 vY123_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY123_58 123 58 z ≤ dot vY123_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY123_58a :x.j ≤ 29
    · exact pair fY123_58al gY123_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY123_58ah gY123_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY123_58b :x.j ≤ 29
    · by_cases hY123_58bl :x.j ≤ 15
      · exact pair fY123_58bll gY123_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY123_58blh gY123_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY123_58bh gY123_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY123_58:Packing rootY123_58 vY123_58:=
  ⟨checkY123_58 (Or.inl rfl),checkY123_58 (Or.inr (Or.inl rfl)),checkY123_58 (Or.inr (Or.inr rfl))⟩
def tY123_58:Pass86.Tag:=⟨rootY123_58,vY123_58,by decide,by decide,packY123_58⟩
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
def vY115_59:Shape:= ⟨748578217221759283200,3381280665477600153600,60341597191889049600⟩
def rootY115_59:Shape:= ⟨115,59,18⟩
def tY115_59al:Shape:= ⟨12177185803092841412,115993366335708256377,168329101526072217600⟩
theorem fY115_59al:Front rootY115_59 vY115_59 tY115_59al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY115_59al:Back rootY115_59 tY115_59al 98 2 53:=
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
def tY115_59ah:Shape:= ⟨6446967820480750934,124028895044586240000,192864580197413299200⟩
theorem fY115_59ah:Front rootY115_59 vY115_59 tY115_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY115_59ah:Back rootY115_59 tY115_59ah 114 2 29:=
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
def tY115_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY115_59bl:Front rootY115_59 vY115_59 tY115_59bl 114 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY115_59bl:Back rootY115_59 tY115_59bl 24 2 57:=
  (Back.join 29
    (Back.join 15
    (Back.join 8
    (back (by unfold Three; decide +kernel))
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
def tY115_59bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fY115_59bh:Front rootY115_59 vY115_59 tY115_59bh 114 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY115_59bh:Back rootY115_59 tY115_59bh 24 2 29:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY115_59 (ha:Ray a):PairCheck rootY115_59 vY115_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY115_59 115 59 z ≤ dot vY115_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 115 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY115_59a :x.j ≤ 29
    · exact pair fY115_59al gY115_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY115_59ah gY115_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY115_59b :x.j ≤ 29
    · exact pair fY115_59bl gY115_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY115_59bh gY115_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY115_59:Packing rootY115_59 vY115_59:=
  ⟨checkY115_59 (Or.inl rfl),checkY115_59 (Or.inr (Or.inl rfl)),checkY115_59 (Or.inr (Or.inr rfl))⟩
def tY115_59:Pass86.Tag:=⟨rootY115_59,vY115_59,by decide,by decide,packY115_59⟩
end
end Koala6979.Solve12.Packs
