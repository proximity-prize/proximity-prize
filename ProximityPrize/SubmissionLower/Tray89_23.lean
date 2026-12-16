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
def vY147_60:Shape:= ⟨775410476692817203200,4307051243852139110400,97910015631409152000⟩
def rootY147_60:Shape:= ⟨147,60,18⟩
def tY147_60al:Shape:= ⟨12893472024686557867,133605713982686941867,194535944733338265600⟩
theorem fY147_60al:Front rootY147_60 vY147_60 tY147_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY147_60al:Back rootY147_60 tY147_60al 115 2 54:=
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
def tY147_60ah:Shape:= ⟨6446967820480750934,158542994303114803200,246348245347012224000⟩
theorem fY147_60ah:Front rootY147_60 vY147_60 tY147_60ah 90 31 58:=
  (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY147_60ah:Back rootY147_60 tY147_60ah 146 2 29:=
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
def tY147_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY147_60b:Front rootY147_60 vY147_60 tY147_60b 146 2 58:=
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
theorem gY147_60b:Back rootY147_60 tY147_60b 56 2 58:=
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
theorem checkY147_60 (ha:Ray a):PairCheck rootY147_60 vY147_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY147_60 147 60 z ≤ dot vY147_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY147_60a :x.j ≤ 30
    · exact pair fY147_60al gY147_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY147_60ah gY147_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY147_60b gY147_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY147_60:Packing rootY147_60 vY147_60:=
  ⟨checkY147_60 (Or.inl rfl),checkY147_60 (Or.inr (Or.inl rfl)),checkY147_60 (Or.inr (Or.inr rfl))⟩
def tY147_60:Pass86.Tag:=⟨rootY147_60,vY147_60,by decide,by decide,packY147_60⟩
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
def vY150_60:Shape:= ⟨775410476692817203200,4388214917792028211200,99392004212504371200⟩
def rootY150_60:Shape:= ⟨150,60,18⟩
def tY150_60al:Shape:= ⟨12893472024686557867,135510955977244893867,197878673805188198400⟩
theorem fY150_60al:Front rootY150_60 vY150_60 tY150_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY150_60al:Back rootY150_60 tY150_60al 117 2 54:=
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
def tY150_60ah:Shape:= ⟨6446967820480750934,161778691108601856000,251362338954787123200⟩
theorem fY150_60ah:Front rootY150_60 vY150_60 tY150_60ah 90 31 58:=
  (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY150_60ah:Back rootY150_60 tY150_60ah 149 2 29:=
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
def tY150_60b:Shape:= ⟨12893472024686557867,80258938135064285867,114199189039398929067⟩
theorem fY150_60b:Front rootY150_60 vY150_60 tY150_60b 149 2 58:=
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
theorem gY150_60b:Back rootY150_60 tY150_60b 59 2 58:=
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
theorem checkY150_60 (ha:Ray a):PairCheck rootY150_60 vY150_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY150_60 150 60 z ≤ dot vY150_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY150_60a :x.j ≤ 30
    · exact pair fY150_60al gY150_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY150_60ah gY150_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY150_60b gY150_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY150_60:Packing rootY150_60 vY150_60:=
  ⟨checkY150_60 (Or.inl rfl),checkY150_60 (Or.inr (Or.inl rfl)),checkY150_60 (Or.inr (Or.inr rfl))⟩
def tY150_60:Pass86.Tag:=⟨rootY150_60,vY150_60,by decide,by decide,packY150_60⟩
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
def vY130_61:Shape:= ⟨803131929706738176000,3936343671580820428800,45447603993850060800⟩
def rootY130_61:Shape:= ⟨130,61,19⟩
def tY130_61al:Shape:= ⟨12893472024686557867,125984746004455133867,182963543671774020267⟩
theorem fY130_61al:Front rootY130_61 vY130_61 tY130_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY130_61al:Back rootY130_61 tY130_61al 107 2 54:=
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
def tY130_61ahl:Shape:= ⟨7163232505033175040,140207379072021504000,217935048236287795200⟩
theorem fY130_61ahl:Front rootY130_61 vY130_61 tY130_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY130_61ahl:Back rootY130_61 tY130_61ahl 129 2 30:=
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
def tY130_61ahh:Shape:= ⟨3582031125505044480,140207379072021504000,217935048236287795200⟩
theorem fY130_61ahh:Front rootY130_61 vY130_61 tY130_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY130_61ahh:Back rootY130_61 tY130_61ahh 129 2 15:=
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
def tY130_61bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY130_61bll:Front rootY130_61 vY130_61 tY130_61bll 129 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY130_61bll:Back rootY130_61 tY130_61bll 39 2 53:=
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
def tY130_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY130_61blh:Front rootY130_61 vY130_61 tY130_61blh 129 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY130_61blh:Back rootY130_61 tY130_61blh 39 2 44:=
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
def tY130_61bhl:Shape:= ⟨7163232505033175040,49877778743052380160,71619544717794416640⟩
theorem fY130_61bhl:Front rootY130_61 vY130_61 tY130_61bhl 129 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY130_61bhl:Back rootY130_61 tY130_61bhl 39 2 30:=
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
def tY130_61bhh:Shape:= ⟨3582031125505044480,43136474907409920000,67512240003040819200⟩
theorem fY130_61bhh:Front rootY130_61 vY130_61 tY130_61bhh 129 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY130_61bhh:Back rootY130_61 tY130_61bhh 39 2 15:=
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
theorem checkY130_61 (ha:Ray a):PairCheck rootY130_61 vY130_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY130_61 130 61 z ≤ dot vY130_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY130_61a :x.j ≤ 30
    · exact pair fY130_61al gY130_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY130_61ah :x.j ≤ 45
      · exact pair fY130_61ahl gY130_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_61ahh gY130_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY130_61b :x.j ≤ 30
    · by_cases hY130_61bl :x.j ≤ 16
      · exact pair fY130_61bll gY130_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_61blh gY130_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY130_61bh :x.j ≤ 45
      · exact pair fY130_61bhl gY130_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_61bhh gY130_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY130_61:Packing rootY130_61 vY130_61:=
  ⟨checkY130_61 (Or.inl rfl),checkY130_61 (Or.inr (Or.inl rfl)),checkY130_61 (Or.inr (Or.inr rfl))⟩
def tY130_61:Pass86.Tag:=⟨rootY130_61,vY130_61,by decide,by decide,packY130_61⟩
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
def vY127_61:Shape:= ⟨803131929706738176000,3853549808575627161600,44558411436501811200⟩
def rootY127_61:Shape:= ⟨127,61,19⟩
def tY127_61al:Shape:= ⟨12893472024686557867,124079504009897181867,180098362228758391467⟩
theorem fY127_61al:Front rootY127_61 vY127_61 tY127_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY127_61al:Back rootY127_61 tY127_61al 105 2 54:=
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
def tY127_61ahl:Shape:= ⟨7163232505033175040,136971682266534451200,212920954628512896000⟩
theorem fY127_61ahl:Front rootY127_61 vY127_61 tY127_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY127_61ahl:Back rootY127_61 tY127_61ahl 126 2 30:=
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
def tY127_61ahh:Shape:= ⟨3582031125505044480,136971682266534451200,212920954628512896000⟩
theorem fY127_61ahh:Front rootY127_61 vY127_61 tY127_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY127_61ahh:Back rootY127_61 tY127_61ahh 126 2 15:=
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
def tY127_61bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY127_61bll:Front rootY127_61 vY127_61 tY127_61bll 126 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY127_61bll:Back rootY127_61 tY127_61bll 36 2 52:=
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
def tY127_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY127_61blh:Front rootY127_61 vY127_61 tY127_61blh 126 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY127_61blh:Back rootY127_61 tY127_61blh 36 2 44:=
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
def tY127_61bhl:Shape:= ⟨7163232505033175040,47025769982900858880,67321771759384642560⟩
theorem fY127_61bhl:Front rootY127_61 vY127_61 tY127_61bhl 126 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY127_61bhl:Back rootY127_61 tY127_61bhl 36 2 30:=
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
def tY127_61bhh:Shape:= ⟨3582031125505044480,39900778101922867200,62498146395265920000⟩
theorem fY127_61bhh:Front rootY127_61 vY127_61 tY127_61bhh 126 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY127_61bhh:Back rootY127_61 tY127_61bhh 36 2 15:=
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
theorem checkY127_61 (ha:Ray a):PairCheck rootY127_61 vY127_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY127_61 127 61 z ≤ dot vY127_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 127 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY127_61a :x.j ≤ 30
    · exact pair fY127_61al gY127_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY127_61ah :x.j ≤ 45
      · exact pair fY127_61ahl gY127_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY127_61ahh gY127_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY127_61b :x.j ≤ 30
    · by_cases hY127_61bl :x.j ≤ 16
      · exact pair fY127_61bll gY127_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY127_61blh gY127_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY127_61bh :x.j ≤ 45
      · exact pair fY127_61bhl gY127_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY127_61bhh gY127_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY127_61:Packing rootY127_61 vY127_61:=
  ⟨checkY127_61 (Or.inl rfl),checkY127_61 (Or.inr (Or.inl rfl)),checkY127_61 (Or.inr (Or.inr rfl))⟩
def tY127_61:Pass86.Tag:=⟨rootY127_61,vY127_61,by decide,by decide,packY127_61⟩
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
def vY118_54:Shape:= ⟨620690678769973248000,3113587978814428876800,84572118401552179200⟩
def rootY118_54:Shape:= ⟨118,54,16⟩
def tY118_54al:Shape:= ⟨11460900703220025600,112668676786846694400,163722820931681779200⟩
theorem fY118_54al:Front rootY118_54 vY118_54 tY118_54al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY118_54al:Back rootY118_54 tY118_54al 96 2 51:=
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
def tY118_54ah:Shape:= ⟨5730710763630451200,127264591850073292800,197878673805188198400⟩
theorem fY118_54ah:Front rootY118_54 vY118_54 tY118_54ah 90 28 52:=
  (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY118_54ah:Back rootY118_54 tY118_54ah 117 2 26:=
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
def tY118_54b:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY118_54b:Front rootY118_54 vY118_54 tY118_54b 117 2 52:=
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
theorem gY118_54b:Back rootY118_54 tY118_54b 27 2 52:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY118_54 (ha:Ray a):PairCheck rootY118_54 vY118_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY118_54 118 54 z ≤ dot vY118_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY118_54a :x.j ≤ 27
    · exact pair fY118_54al gY118_54al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY118_54ah gY118_54ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY118_54b gY118_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY118_54:Packing rootY118_54 vY118_54:=
  ⟨checkY118_54 (Or.inl rfl),checkY118_54 (Or.inr (Or.inl rfl)),checkY118_54 (Or.inr (Or.inr rfl))⟩
def tY118_54:Pass86.Tag:=⟨rootY118_54,vY118_54,by decide,by decide,packY118_54⟩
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
def vY119_61:Shape:= ⟨803131929706738176000,3632766173895111782400,42187231283573145600⟩
def rootY119_61:Shape:= ⟨119,61,19⟩
def tY119_61al:Shape:= ⟨12893472024686557867,120269020020781277867,174367999342727133867⟩
theorem fY119_61al:Front rootY119_61 vY119_61 tY119_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY119_61al:Back rootY119_61 tY119_61al 101 2 54:=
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
def tY119_61ahl:Shape:= ⟨7163232505033175040,128343157451902310400,199550038341113164800⟩
theorem fY119_61ahl:Front rootY119_61 vY119_61 tY119_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY119_61ahl:Back rootY119_61 tY119_61ahl 118 2 30:=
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
def tY119_61ahh:Shape:= ⟨3582031125505044480,128343157451902310400,199550038341113164800⟩
theorem fY119_61ahh:Front rootY119_61 vY119_61 tY119_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY119_61ahh:Back rootY119_61 tY119_61ahh 118 2 15:=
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
def tY119_61bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY119_61bll:Front rootY119_61 vY119_61 tY119_61bll 118 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY119_61bll:Back rootY119_61 tY119_61bll 28 2 49:=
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
def tY119_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY119_61blh:Front rootY119_61 vY119_61 tY119_61blh 118 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY119_61blh:Back rootY119_61 tY119_61blh 28 2 44:=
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
def tY119_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY119_61bhl:Front rootY119_61 vY119_61 tY119_61bhl 118 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY119_61bhl:Back rootY119_61 tY119_61bhl 28 2 30:=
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
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY119_61bhh:Shape:= ⟨3582031125505044480,32174591563884134400,49127230107866188800⟩
theorem fY119_61bhh:Front rootY119_61 vY119_61 tY119_61bhh 118 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY119_61bhh:Back rootY119_61 tY119_61bhh 28 2 15:=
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
theorem checkY119_61 (ha:Ray a):PairCheck rootY119_61 vY119_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY119_61 119 61 z ≤ dot vY119_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 119 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY119_61a :x.j ≤ 30
    · exact pair fY119_61al gY119_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY119_61ah :x.j ≤ 45
      · exact pair fY119_61ahl gY119_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY119_61ahh gY119_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY119_61b :x.j ≤ 30
    · by_cases hY119_61bl :x.j ≤ 16
      · exact pair fY119_61bll gY119_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY119_61blh gY119_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY119_61bh :x.j ≤ 45
      · exact pair fY119_61bhl gY119_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY119_61bhh gY119_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY119_61:Packing rootY119_61 vY119_61:=
  ⟨checkY119_61 (Or.inl rfl),checkY119_61 (Or.inr (Or.inl rfl)),checkY119_61 (Or.inr (Or.inr rfl))⟩
def tY119_61:Pass86.Tag:=⟨rootY119_61,vY119_61,by decide,by decide,packY119_61⟩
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
def vY144_53:Shape:= ⟨596723600080359014400,3671026339834435276800,72592699740513638400⟩
def rootY144_53:Shape:= ⟨144,53,16⟩
def tY144_53al:Shape:= ⟨11460900703220025600,124096469859391027200,182836392981863500800⟩
theorem fY144_53al:Front rootY144_53 vY144_53 tY144_53al 90 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY144_53al:Back rootY144_53 tY144_53al 108 2 50:=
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
def tY144_53ah:Shape:= ⟨5730710763630451200,155307297497627750400,241334151739237324800⟩
theorem fY144_53ah:Front rootY144_53 vY144_53 tY144_53ah 90 27 51:=
  (Front.join 39
    (Front.join 33
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY144_53ah:Back rootY144_53 tY144_53ah 143 2 26:=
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
def tY144_53bl:Shape:= ⟨11460900703220025600,71719084943562835200,102121418128871164800⟩
theorem fY144_53bl:Front rootY144_53 vY144_53 tY144_53bl 143 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY144_53bl:Back rootY144_53 tY144_53bl 53 2 51:=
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
def tY144_53bh:Shape:= ⟨5730710763630451200,60298512856029043200,90911343505990348800⟩
theorem fY144_53bh:Front rootY144_53 vY144_53 tY144_53bh 143 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY144_53bh:Back rootY144_53 tY144_53bh 53 2 26:=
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
theorem checkY144_53 (ha:Ray a):PairCheck rootY144_53 vY144_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY144_53 144 53 z ≤ dot vY144_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY144_53a :x.j ≤ 26
    · exact pair fY144_53al gY144_53al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY144_53ah gY144_53ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY144_53b :x.j ≤ 26
    · exact pair fY144_53bl gY144_53bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY144_53bh gY144_53bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY144_53:Packing rootY144_53 vY144_53:=
  ⟨checkY144_53 (Or.inl rfl),checkY144_53 (Or.inr (Or.inl rfl)),checkY144_53 (Or.inr (Or.inr rfl))⟩
def tY144_53:Pass86.Tag:=⟨rootY144_53,vY144_53,by decide,by decide,packY144_53⟩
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
def vY117_54:Shape:= ⟨620690678769973248000,3089398601615909529600,84078122207853772800⟩
def rootY117_54:Shape:= ⟨117,54,16⟩
def tY117_54al:Shape:= ⟨11460900703220025600,112668676786846694400,163722820931681779200⟩
theorem fY117_54al:Front rootY117_54 vY117_54 tY117_54al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY117_54al:Back rootY117_54 tY117_54al 96 2 51:=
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
def tY117_54ah:Shape:= ⟨5730710763630451200,126186026248244275200,196207309269263232000⟩
theorem fY117_54ah:Front rootY117_54 vY117_54 tY117_54ah 90 28 52:=
  (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY117_54ah:Back rootY117_54 tY117_54ah 116 2 26:=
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
def tY117_54b:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY117_54b:Front rootY117_54 vY117_54 tY117_54b 116 2 52:=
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
theorem gY117_54b:Back rootY117_54 tY117_54b 26 2 52:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY117_54 (ha:Ray a):PairCheck rootY117_54 vY117_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY117_54 117 54 z ≤ dot vY117_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 117 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY117_54a :x.j ≤ 27
    · exact pair fY117_54al gY117_54al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY117_54ah gY117_54ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY117_54b gY117_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY117_54:Packing rootY117_54 vY117_54:=
  ⟨checkY117_54 (Or.inl rfl),checkY117_54 (Or.inr (Or.inl rfl)),checkY117_54 (Or.inr (Or.inr rfl))⟩
def tY117_54:Pass86.Tag:=⟨rootY117_54,vY117_54,by decide,by decide,packY117_54⟩
end
end Koala6979.Solve12.Packs
