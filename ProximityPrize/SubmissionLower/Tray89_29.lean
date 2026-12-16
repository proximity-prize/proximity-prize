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
def vY128_61:Shape:= ⟨803131929706738176000,3881147762910691584000,44854808955617894400⟩
def rootY128_61:Shape:= ⟨128,61,19⟩
def tY128_61al:Shape:= ⟨12893472024686557867,125032125007176157867,181530952950266205867⟩
theorem fY128_61al:Front rootY128_61 vY128_61 tY128_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY128_61al:Back rootY128_61 tY128_61al 106 2 54:=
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
def tY128_61ahl:Shape:= ⟨7163232505033175040,138050247868363468800,214592319164437862400⟩
theorem fY128_61ahl:Front rootY128_61 vY128_61 tY128_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY128_61ahl:Back rootY128_61 tY128_61ahl 127 2 30:=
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
def tY128_61ahh:Shape:= ⟨3582031125505044480,138050247868363468800,214592319164437862400⟩
theorem fY128_61ahh:Front rootY128_61 vY128_61 tY128_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY128_61ahh:Back rootY128_61 tY128_61ahh 127 2 15:=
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
def tY128_61bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY128_61bll:Front rootY128_61 vY128_61 tY128_61bll 127 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY128_61bll:Back rootY128_61 tY128_61bll 37 2 52:=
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
    (Back.join 46
    (back (by unfold Three; decide +kernel))
    (Back.join 49
    (back (by unfold Three; decide +kernel))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY128_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY128_61blh:Front rootY128_61 vY128_61 tY128_61blh 127 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY128_61blh:Back rootY128_61 tY128_61blh 37 2 44:=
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
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY128_61bhl:Shape:= ⟨7163232505033175040,47976439569618032640,68754362745521233920⟩
theorem fY128_61bhl:Front rootY128_61 vY128_61 tY128_61bhl 127 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY128_61bhl:Back rootY128_61 tY128_61bhl 37 2 30:=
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
def tY128_61bhh:Shape:= ⟨3582031125505044480,40979343703751884800,64169510931190886400⟩
theorem fY128_61bhh:Front rootY128_61 vY128_61 tY128_61bhh 127 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY128_61bhh:Back rootY128_61 tY128_61bhh 37 2 15:=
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
theorem checkY128_61 (ha:Ray a):PairCheck rootY128_61 vY128_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY128_61 128 61 z ≤ dot vY128_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY128_61a :x.j ≤ 30
    · exact pair fY128_61al gY128_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY128_61ah :x.j ≤ 45
      · exact pair fY128_61ahl gY128_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY128_61ahh gY128_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY128_61b :x.j ≤ 30
    · by_cases hY128_61bl :x.j ≤ 16
      · exact pair fY128_61bll gY128_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY128_61blh gY128_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY128_61bh :x.j ≤ 45
      · exact pair fY128_61bhl gY128_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY128_61bhh gY128_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY128_61:Packing rootY128_61 vY128_61:=
  ⟨checkY128_61 (Or.inl rfl),checkY128_61 (Or.inr (Or.inl rfl)),checkY128_61 (Or.inr (Or.inr rfl))⟩
def tY128_61:Pass86.Tag:=⟨rootY128_61,vY128_61,by decide,by decide,packY128_61⟩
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
def vY117_61:Shape:= ⟨803131929706738176000,3577570265224982937600,41594436245340979200⟩
def rootY117_61:Shape:= ⟨117,61,19⟩
def tY117_61al:Shape:= ⟨12893472024686557867,119316399023502301867,172935408621219319467⟩
theorem fY117_61al:Front rootY117_61 vY117_61 tY117_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY117_61al:Back rootY117_61 tY117_61al 100 2 54:=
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
def tY117_61ahl:Shape:= ⟨7163232505033175040,126186026248244275200,196207309269263232000⟩
theorem fY117_61ahl:Front rootY117_61 vY117_61 tY117_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY117_61ahl:Back rootY117_61 tY117_61ahl 116 2 30:=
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
def tY117_61ahh:Shape:= ⟨3582031125505044480,126186026248244275200,196207309269263232000⟩
theorem fY117_61ahh:Front rootY117_61 vY117_61 tY117_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY117_61ahh:Back rootY117_61 tY117_61ahh 116 2 15:=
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
def tY117_61bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY117_61bll:Front rootY117_61 vY117_61 tY117_61bll 116 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY117_61bll:Back rootY117_61 tY117_61bll 26 2 49:=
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
def tY117_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY117_61blh:Front rootY117_61 vY117_61 tY117_61blh 116 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY117_61blh:Back rootY117_61 tY117_61blh 26 2 44:=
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
def tY117_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY117_61bhl:Front rootY117_61 vY117_61 tY117_61bhl 116 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY117_61bhl:Back rootY117_61 tY117_61bhl 26 2 30:=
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
def tY117_61bhh:Shape:= ⟨3582031125505044480,30282033737977896960,45784501036016256000⟩
theorem fY117_61bhh:Front rootY117_61 vY117_61 tY117_61bhh 116 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY117_61bhh:Back rootY117_61 tY117_61bhh 26 2 15:=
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
theorem checkY117_61 (ha:Ray a):PairCheck rootY117_61 vY117_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY117_61 117 61 z ≤ dot vY117_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 117 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY117_61a :x.j ≤ 30
    · exact pair fY117_61al gY117_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY117_61ah :x.j ≤ 45
      · exact pair fY117_61ahl gY117_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY117_61ahh gY117_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY117_61b :x.j ≤ 30
    · by_cases hY117_61bl :x.j ≤ 16
      · exact pair fY117_61bll gY117_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY117_61blh gY117_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY117_61bh :x.j ≤ 45
      · exact pair fY117_61bhl gY117_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY117_61bhh gY117_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY117_61:Packing rootY117_61 vY117_61:=
  ⟨checkY117_61 (Or.inl rfl),checkY117_61 (Or.inr (Or.inl rfl)),checkY117_61 (Or.inr (Or.inr rfl))⟩
def tY117_61:Pass86.Tag:=⟨rootY117_61,vY117_61,by decide,by decide,packY117_61⟩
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
def vY123_60:Shape:= ⟨775410476692817203200,3657741852333026304000,86054106982647398400⟩
def rootY123_60:Shape:= ⟨123,60,18⟩
def tY123_60al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fY123_60al:Front rootY123_60 vY123_60 tY123_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY123_60al:Back rootY123_60 tY123_60al 103 2 54:=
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
def tY123_60ah:Shape:= ⟨6446967820480750934,132657419859218380800,206235496484813030400⟩
theorem fY123_60ah:Front rootY123_60 vY123_60 tY123_60ah 90 31 58:=
  (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY123_60ah:Back rootY123_60 tY123_60ah 122 2 29:=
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
def tY123_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY123_60b:Front rootY123_60 vY123_60 tY123_60b 122 2 58:=
  (Front.join 30
    (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 55
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY123_60b:Back rootY123_60 tY123_60b 32 2 58:=
  (Back.join 30
    (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 44
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 55
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 57
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY123_60 (ha:Ray a):PairCheck rootY123_60 vY123_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY123_60 123 60 z ≤ dot vY123_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY123_60a :x.j ≤ 30
    · exact pair fY123_60al gY123_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY123_60ah gY123_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY123_60b gY123_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY123_60:Packing rootY123_60 vY123_60:=
  ⟨checkY123_60 (Or.inl rfl),checkY123_60 (Or.inr (Or.inl rfl)),checkY123_60 (Or.inr (Or.inr rfl))⟩
def tY123_60:Pass86.Tag:=⟨rootY123_60,vY123_60,by decide,by decide,packY123_60⟩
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
def vY147_61:Shape:= ⟨803131929706738176000,4405508895276915609600,50486361818823475200⟩
def rootY147_61:Shape:= ⟨147,61,19⟩
def tY147_61al:Shape:= ⟨12893472024686557867,133605713982686941867,194535944733338265600⟩
theorem fY147_61al:Front rootY147_61 vY147_61 tY147_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY147_61al:Back rootY147_61 tY147_61al 115 2 54:=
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
def tY147_61ahl:Shape:= ⟨7163232505033175040,149914469488482662400,232977329059612492800⟩
theorem fY147_61ahl:Front rootY147_61 vY147_61 tY147_61ahl 90 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61ahl:Back rootY147_61 tY147_61ahl 138 2 30:=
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
def tY147_61ahh:Shape:= ⟨3582031125505044480,158542994303114803200,246348245347012224000⟩
theorem fY147_61ahh:Front rootY147_61 vY147_61 tY147_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY147_61ahh:Back rootY147_61 tY147_61ahh 146 2 15:=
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
def tY147_61blll:Shape:= ⟨12177185803092841412,75989310864961536000,108160290405508083953⟩
theorem fY147_61blll:Front rootY147_61 vY147_61 tY147_61blll 146 2 9:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61blll:Back rootY147_61 tY147_61blll 56 2 51:=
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
def tY147_61bllh:Shape:= ⟨12177185803092841412,75989310864961536000,108160290405508083953⟩
theorem fY147_61bllh:Front rootY147_61 vY147_61 tY147_61bllh 146 10 16:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61bllh:Back rootY147_61 tY147_61bllh 56 2 51:=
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
def tY147_61blh:Shape:= ⟨10028334830112153600,71743640601614613943,102937092583453867886⟩
theorem fY147_61blh:Front rootY147_61 vY147_61 tY147_61blh 146 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61blh:Back rootY147_61 tY147_61blh 56 2 44:=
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
def tY147_61bhl:Shape:= ⟨7163232505033175040,66039161717244334080,95973591482116469760⟩
theorem fY147_61bhl:Front rootY147_61 vY147_61 tY147_61bhl 146 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61bhl:Back rootY147_61 tY147_61bhl 56 2 30:=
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
def tY147_61bhhl:Shape:= ⟨3582031125505044480,61472090138503219200,95925437113765248000⟩
theorem fY147_61bhhl:Front rootY147_61 vY147_61 tY147_61bhhl 146 46 52:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61bhhl:Back rootY147_61 tY147_61bhhl 56 2 15:=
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
def tY147_61bhhhl:Shape:= ⟨1433969331251712000,61472090138503219200,95925437113765248000⟩
theorem fY147_61bhhhl:Front rootY147_61 vY147_61 tY147_61bhhhl 146 53 56:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61bhhhl:Back rootY147_61 tY147_61bhhhl 56 2 8:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
def tY147_61bhhhhlla:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fY147_61bhhhhlla:Front rootY147_61 vY147_61 tY147_61bhhhhlla 118 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61bhhhhlla:Back rootY147_61 tY147_61bhhhhlla 56 2 4:=
  (back (by unfold Three; decide +kernel))
def tY147_61bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fY147_61bhhhhllb:Front rootY147_61 vY147_61 tY147_61bhhhhllb 146 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61bhhhhllb:Back rootY147_61 tY147_61bhhhhllb 28 2 4:=
  (back (by unfold Three; decide +kernel))
def tY147_61bhhhhlh:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fY147_61bhhhhlh:Front rootY147_61 vY147_61 tY147_61bhhhhlh 146 58 58:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61bhhhhlh:Back rootY147_61 tY147_61bhhhhlh 56 2 3:=
  (back (by unfold Three; decide +kernel))
def tY147_61bhhhhh:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fY147_61bhhhhh:Front rootY147_61 vY147_61 tY147_61bhhhhh 146 59 59:=
  (front (by unfold Three; decide +kernel))
theorem gY147_61bhhhhh:Back rootY147_61 tY147_61bhhhhh 56 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY147_61 (ha:Ray a):PairCheck rootY147_61 vY147_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY147_61 147 61 z ≤ dot vY147_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY147_61a :x.j ≤ 30
    · exact pair fY147_61al gY147_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY147_61ah :x.j ≤ 45
      · exact pair fY147_61ahl gY147_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY147_61ahh gY147_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY147_61b :x.j ≤ 30
    · by_cases hY147_61bl :x.j ≤ 16
      · by_cases hY147_61bll :x.j ≤ 9
        · exact pair fY147_61blll gY147_61blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY147_61bllh gY147_61bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY147_61blh gY147_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY147_61bh :x.j ≤ 45
      · exact pair fY147_61bhl gY147_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY147_61bhh :x.j ≤ 52
        · exact pair fY147_61bhhl gY147_61bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY147_61bhhh :x.j ≤ 56
          · exact pair fY147_61bhhhl gY147_61bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY147_61bhhhh :x.j ≤ 58
            · by_cases hY147_61bhhhhl :x.j ≤ 57
              · by_cases hY147_61bhhhhll :x.b ≤ 118
                · exact pair fY147_61bhhhhlla gY147_61bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY147_61bhhhhllb gY147_61bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY147_61bhhhhlh gY147_61bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY147_61bhhhhh gY147_61bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY147_61:Packing rootY147_61 vY147_61:=
  ⟨checkY147_61 (Or.inl rfl),checkY147_61 (Or.inr (Or.inl rfl)),checkY147_61 (Or.inr (Or.inr rfl))⟩
def tY147_61:Pass86.Tag:=⟨rootY147_61,vY147_61,by decide,by decide,packY147_61⟩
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
def vY114_60:Shape:= ⟨775410476692817203200,3414250830513359001600,81608141239361740800⟩
def rootY114_60:Shape:= ⟨114,60,18⟩
def tY114_60al:Shape:= ⟨12893472024686557867,118363778026223325867,171502817899711505067⟩
theorem fY114_60al:Front rootY114_60 vY114_60 tY114_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY114_60al:Back rootY114_60 tY114_60al 99 2 54:=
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
def tY114_60ah:Shape:= ⟨6446967820480750934,122950329442757222400,191193215661488332800⟩
theorem fY114_60ah:Front rootY114_60 vY114_60 tY114_60ah 90 31 58:=
  (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY114_60ah:Back rootY114_60 tY114_60ah 113 2 29:=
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
def tY114_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY114_60b:Front rootY114_60 vY114_60 tY114_60b 113 2 58:=
  (Front.join 30
    (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 55
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY114_60b:Back rootY114_60 tY114_60b 23 2 58:=
  (Back.join 30
    (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 44
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 55
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 57
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY114_60 (ha:Ray a):PairCheck rootY114_60 vY114_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY114_60 114 60 z ≤ dot vY114_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 114 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY114_60a :x.j ≤ 30
    · exact pair fY114_60al gY114_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY114_60ah gY114_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY114_60b gY114_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY114_60:Packing rootY114_60 vY114_60:=
  ⟨checkY114_60 (Or.inl rfl),checkY114_60 (Or.inr (Or.inl rfl)),checkY114_60 (Or.inr (Or.inr rfl))⟩
def tY114_60:Pass86.Tag:=⟨rootY114_60,vY114_60,by decide,by decide,packY114_60⟩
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
def vY142_61:Shape:= ⟨803131929706738176000,4267519123601593497600,49004374223243059200⟩
def rootY142_61:Shape:= ⟨142,61,19⟩
def tY142_61al:Shape:= ⟨12893472024686557867,131700471988128989867,191559088000820906667⟩
theorem fY142_61al:Front rootY142_61 vY142_61 tY142_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY142_61al:Back rootY142_61 tY142_61al 113 2 54:=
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
def tY142_61ahl:Shape:= ⟨7163232505033175040,146678772682995609600,227963235451837593600⟩
theorem fY142_61ahl:Front rootY142_61 vY142_61 tY142_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY142_61ahl:Back rootY142_61 tY142_61ahl 135 2 30:=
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
def tY142_61ahh:Shape:= ⟨3582031125505044480,153150166293969715200,237991422667387392000⟩
theorem fY142_61ahh:Front rootY142_61 vY142_61 tY142_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY142_61ahh:Back rootY142_61 tY142_61ahh 141 2 15:=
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
def tY142_61bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY142_61bll:Front rootY142_61 vY142_61 tY142_61bll 141 2 16:=
  (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY142_61bll:Back rootY142_61 tY142_61bll 51 2 56:=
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
def tY142_61blh:Shape:= ⟨10028334830112153600,66984020276937237943,95774138503363408458⟩
theorem fY142_61blh:Front rootY142_61 vY142_61 tY142_61blh 141 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61blh:Back rootY142_61 tY142_61blh 51 2 44:=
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
def tY142_61bhl:Shape:= ⟨7163232505033175040,61285813783658465280,88810636551433512960⟩
theorem fY142_61bhl:Front rootY142_61 vY142_61 tY142_61bhl 141 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61bhl:Back rootY142_61 tY142_61bhl 51 2 30:=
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
def tY142_61bhhl:Shape:= ⟨3582031125505044480,56079262129358131200,87568614434140416000⟩
theorem fY142_61bhhl:Front rootY142_61 vY142_61 tY142_61bhhl 141 46 52:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61bhhl:Back rootY142_61 tY142_61bhhl 51 2 15:=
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
def tY142_61bhhhl:Shape:= ⟨1433969331251712000,56079262129358131200,87568614434140416000⟩
theorem fY142_61bhhhl:Front rootY142_61 vY142_61 tY142_61bhhhl 141 53 56:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61bhhhl:Back rootY142_61 tY142_61bhhhl 51 2 8:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
def tY142_61bhhhhlla:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fY142_61bhhhhlla:Front rootY142_61 vY142_61 tY142_61bhhhhlla 116 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61bhhhhlla:Back rootY142_61 tY142_61bhhhhlla 51 2 4:=
  (back (by unfold Three; decide +kernel))
def tY142_61bhhhhllb:Shape:= ⟨979771007352268800,28036556481803673600,44113136500091289600⟩
theorem fY142_61bhhhhllb:Front rootY142_61 vY142_61 tY142_61bhhhhllb 141 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61bhhhhllb:Back rootY142_61 tY142_61bhhhhllb 25 2 4:=
  (back (by unfold Three; decide +kernel))
def tY142_61bhhhhlh:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fY142_61bhhhhlh:Front rootY142_61 vY142_61 tY142_61bhhhhlh 141 58 58:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61bhhhhlh:Back rootY142_61 tY142_61bhhhhlh 51 2 3:=
  (back (by unfold Three; decide +kernel))
def tY142_61bhhhhh:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fY142_61bhhhhh:Front rootY142_61 vY142_61 tY142_61bhhhhh 141 59 59:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61bhhhhh:Back rootY142_61 tY142_61bhhhhh 51 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY142_61 (ha:Ray a):PairCheck rootY142_61 vY142_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY142_61 142 61 z ≤ dot vY142_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY142_61a :x.j ≤ 30
    · exact pair fY142_61al gY142_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY142_61ah :x.j ≤ 45
      · exact pair fY142_61ahl gY142_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY142_61ahh gY142_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY142_61b :x.j ≤ 30
    · by_cases hY142_61bl :x.j ≤ 16
      · exact pair fY142_61bll gY142_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY142_61blh gY142_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY142_61bh :x.j ≤ 45
      · exact pair fY142_61bhl gY142_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY142_61bhh :x.j ≤ 52
        · exact pair fY142_61bhhl gY142_61bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY142_61bhhh :x.j ≤ 56
          · exact pair fY142_61bhhhl gY142_61bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY142_61bhhhh :x.j ≤ 58
            · by_cases hY142_61bhhhhl :x.j ≤ 57
              · by_cases hY142_61bhhhhll :x.b ≤ 116
                · exact pair fY142_61bhhhhlla gY142_61bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY142_61bhhhhllb gY142_61bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY142_61bhhhhlh gY142_61bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY142_61bhhhhh gY142_61bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY142_61:Packing rootY142_61 vY142_61:=
  ⟨checkY142_61 (Or.inl rfl),checkY142_61 (Or.inr (Or.inl rfl)),checkY142_61 (Or.inr (Or.inr rfl))⟩
def tY142_61:Pass86.Tag:=⟨rootY142_61,vY142_61,by decide,by decide,packY142_61⟩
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
def vY153_60:Shape:= ⟨775410476692817203200,4469378591731917312000,100873992793599590400⟩
def rootY153_60:Shape:= ⟨153,60,18⟩
def tY153_60al:Shape:= ⟨12893472024686557867,136463576974523869867,199550038341113164800⟩
theorem fY153_60al:Front rootY153_60 vY153_60 tY153_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY153_60al:Back rootY153_60 tY153_60al 118 2 54:=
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
def tY153_60ah:Shape:= ⟨6446967820480750934,165014387914088908800,256376432562562022400⟩
theorem fY153_60ah:Front rootY153_60 vY153_60 tY153_60ah 90 31 58:=
  (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY153_60ah:Back rootY153_60 tY153_60ah 152 2 29:=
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
def tY153_60b:Shape:= ⟨12893472024686557867,83116801126901213867,118496961203922372267⟩
theorem fY153_60b:Front rootY153_60 vY153_60 tY153_60b 152 2 58:=
  (Front.join 30
    (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 55
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY153_60b:Back rootY153_60 tY153_60b 62 2 58:=
  (Back.join 30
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 44
    (Back.join 37
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 51
    (Back.join 48
    (Back.join 46
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 55
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 57
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY153_60 (ha:Ray a):PairCheck rootY153_60 vY153_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY153_60 153 60 z ≤ dot vY153_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY153_60a :x.j ≤ 30
    · exact pair fY153_60al gY153_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY153_60ah gY153_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY153_60b gY153_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY153_60:Packing rootY153_60 vY153_60:=
  ⟨checkY153_60 (Or.inl rfl),checkY153_60 (Or.inr (Or.inl rfl)),checkY153_60 (Or.inr (Or.inr rfl))⟩
def tY153_60:Pass86.Tag:=⟨rootY153_60,vY153_60,by decide,by decide,packY153_60⟩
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
def vY151_58:Shape:= ⟨722190554768511590400,4262542148931495782400,51968349414403891200⟩
def rootY151_58:Shape:= ⟨151,58,18⟩
def tY151_58al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fY151_58al:Front rootY151_58 vY151_58 tY151_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY151_58al:Back rootY151_58 tY151_58al 116 2 53:=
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
def tY151_58ah:Shape:= ⟨6446967820480750934,162857256710430873600,253033703490712089600⟩
theorem fY151_58ah:Front rootY151_58 vY151_58 tY151_58ah 90 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY151_58ah:Back rootY151_58 tY151_58ah 150 2 28:=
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
def tY151_58blll:Shape:= ⟨12177185803092841412,79799220909794556989,113890653369371334777⟩
theorem fY151_58blll:Front rootY151_58 vY151_58 tY151_58blll 150 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY151_58blll:Back rootY151_58 tY151_58blll 60 2 52:=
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
    (back (by unfold Three; decide +kernel)))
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
def tY151_58bllh:Shape:= ⟨11460900703220025600,78385297569213696000,112149553468863590400⟩
theorem fY151_58bllh:Front rootY151_58 vY151_58 tY151_58bllh 150 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY151_58bllh:Back rootY151_58 tY151_58bllh 60 2 49:=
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
def tY151_58blh:Shape:= ⟨10028334830112153600,75551336861356514743,108667455847526235429⟩
theorem fY151_58blh:Front rootY151_58 vY151_58 tY151_58blh 150 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY151_58blh:Back rootY151_58 tY151_58blh 60 2 42:=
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
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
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
def tY151_58bhl:Shape:= ⟨6446967820480750934,68399067575346926934,102610895257465113600⟩
theorem fY151_58bhl:Front rootY151_58 vY151_58 tY151_58bhl 150 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY151_58bhl:Back rootY151_58 tY151_58bhl 60 2 28:=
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
def tY151_58bhhl:Shape:= ⟨2865873228782361600,65786352545819289600,102610895257465113600⟩
theorem fY151_58bhhl:Front rootY151_58 vY151_58 tY151_58bhhl 150 44 50:=
  (front (by unfold Three; decide +kernel))
theorem gY151_58bhhl:Back rootY151_58 tY151_58bhhl 60 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY151_58bhhhl:Shape:= ⟨1433969331251712000,65786352545819289600,102610895257465113600⟩
theorem fY151_58bhhhl:Front rootY151_58 vY151_58 tY151_58bhhhl 150 51 53:=
  (front (by unfold Three; decide +kernel))
theorem gY151_58bhhhl:Back rootY151_58 tY151_58bhhhl 60 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY151_58bhhhhlla:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fY151_58bhhhhlla:Front rootY151_58 vY151_58 tY151_58bhhhhlla 120 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY151_58bhhhhlla:Back rootY151_58 tY151_58bhhhhlla 60 2 4:=
  (back (by unfold Three; decide +kernel))
def tY151_58bhhhhllb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fY151_58bhhhhllb:Front rootY151_58 vY151_58 tY151_58bhhhhllb 150 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY151_58bhhhhllb:Back rootY151_58 tY151_58bhhhhllb 30 2 4:=
  (back (by unfold Three; decide +kernel))
def tY151_58bhhhhlh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fY151_58bhhhhlh:Front rootY151_58 vY151_58 tY151_58bhhhhlh 150 55 55:=
  (front (by unfold Three; decide +kernel))
theorem gY151_58bhhhhlh:Back rootY151_58 tY151_58bhhhhlh 60 2 3:=
  (back (by unfold Three; decide +kernel))
def tY151_58bhhhhh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fY151_58bhhhhh:Front rootY151_58 vY151_58 tY151_58bhhhhh 150 56 56:=
  (front (by unfold Three; decide +kernel))
theorem gY151_58bhhhhh:Back rootY151_58 tY151_58bhhhhh 60 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY151_58 (ha:Ray a):PairCheck rootY151_58 vY151_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY151_58 151 58 z ≤ dot vY151_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY151_58a :x.j ≤ 29
    · exact pair fY151_58al gY151_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY151_58ah gY151_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY151_58b :x.j ≤ 29
    · by_cases hY151_58bl :x.j ≤ 15
      · by_cases hY151_58bll :x.j ≤ 8
        · exact pair fY151_58blll gY151_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY151_58bllh gY151_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY151_58blh gY151_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY151_58bh :x.j ≤ 43
      · exact pair fY151_58bhl gY151_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY151_58bhh :x.j ≤ 50
        · exact pair fY151_58bhhl gY151_58bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY151_58bhhh :x.j ≤ 53
          · exact pair fY151_58bhhhl gY151_58bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY151_58bhhhh :x.j ≤ 55
            · by_cases hY151_58bhhhhl :x.j ≤ 54
              · by_cases hY151_58bhhhhll :x.b ≤ 120
                · exact pair fY151_58bhhhhlla gY151_58bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY151_58bhhhhllb gY151_58bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY151_58bhhhhlh gY151_58bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY151_58bhhhhh gY151_58bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY151_58:Packing rootY151_58 vY151_58:=
  ⟨checkY151_58 (Or.inl rfl),checkY151_58 (Or.inr (Or.inl rfl)),checkY151_58 (Or.inr (Or.inr rfl))⟩
def tY151_58:Pass86.Tag:=⟨rootY151_58,vY151_58,by decide,by decide,packY151_58⟩
end
end Koala6979.Solve12.Packs
