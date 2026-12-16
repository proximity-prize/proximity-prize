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
def vY135_58:Shape:= ⟨722190554768511590400,3843896325822014515200,47225989108546560000⟩
def rootY135_58:Shape:= ⟨135,58,18⟩
def tY135_58al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fY135_58al:Front rootY135_58 vY135_58 tY135_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY135_58al:Back rootY135_58 tY135_58al 108 2 53:=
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
def tY135_58ah:Shape:= ⟨6446967820480750934,145600207081166592000,226291870915912627200⟩
theorem fY135_58ah:Front rootY135_58 vY135_58 tY135_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY135_58ah:Back rootY135_58 tY135_58ah 134 2 28:=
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
def tY135_58bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY135_58bll:Front rootY135_58 vY135_58 tY135_58bll 134 2 15:=
  (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY135_58bll:Back rootY135_58 tY135_58bll 44 2 53:=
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
def tY135_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY135_58blh:Front rootY135_58 vY135_58 tY135_58blh 134 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY135_58blh:Back rootY135_58 tY135_58blh 44 2 42:=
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
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY135_58bh:Shape:= ⟨6446967820480750934,53196159830119355734,77041880826158011734⟩
theorem fY135_58bh:Front rootY135_58 vY135_58 tY135_58bh 134 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY135_58bh:Back rootY135_58 tY135_58bh 44 2 28:=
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
theorem checkY135_58 (ha:Ray a):PairCheck rootY135_58 vY135_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY135_58 135 58 z ≤ dot vY135_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY135_58a :x.j ≤ 29
    · exact pair fY135_58al gY135_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY135_58ah gY135_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY135_58b :x.j ≤ 29
    · by_cases hY135_58bl :x.j ≤ 15
      · exact pair fY135_58bll gY135_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY135_58blh gY135_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY135_58bh gY135_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY135_58:Packing rootY135_58 vY135_58:=
  ⟨checkY135_58 (Or.inl rfl),checkY135_58 (Or.inr (Or.inl rfl)),checkY135_58 (Or.inr (Or.inr rfl))⟩
def tY135_58:Pass86.Tag:=⟨rootY135_58,vY135_58,by decide,by decide,packY135_58⟩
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
def vY140_57:Shape:= ⟨695901692145312460800,3880686764462730393600,94946038469218713600⟩
def rootY140_57:Shape:= ⟨140,57,17⟩
def tY140_57al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fY140_57al:Front rootY140_57 vY140_57 tY140_57al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY140_57al:Back rootY140_57 tY140_57al 109 2 52:=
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
def tY140_57ah:Shape:= ⟨6446967820480750934,150993035090311680000,234648693595537459200⟩
theorem fY140_57ah:Front rootY140_57 vY140_57 tY140_57ah 90 29 55:=
  (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY140_57ah:Back rootY140_57 tY140_57ah 139 2 28:=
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
def tY140_57b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY140_57b:Front rootY140_57 vY140_57 tY140_57b 139 2 55:=
  (Front.join 28
    (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 52
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY140_57b:Back rootY140_57 tY140_57b 49 2 55:=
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
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 42
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (Back.join 39
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 49
    (Back.join 46
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 52
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 54
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY140_57 (ha:Ray a):PairCheck rootY140_57 vY140_57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY140_57 140 57 z ≤ dot vY140_57 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY140_57a :x.j ≤ 28
    · exact pair fY140_57al gY140_57al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY140_57ah gY140_57ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY140_57b gY140_57b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY140_57:Packing rootY140_57 vY140_57:=
  ⟨checkY140_57 (Or.inl rfl),checkY140_57 (Or.inr (Or.inl rfl)),checkY140_57 (Or.inr (Or.inr rfl))⟩
def tY140_57:Pass86.Tag:=⟨rootY140_57,vY140_57,by decide,by decide,packY140_57⟩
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
def vY147_58:Shape:= ⟨722190554768511590400,4157880693154125465600,50782759337939558400⟩
def rootY147_58:Shape:= ⟨147,58,18⟩
def tY147_58al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fY147_58al:Front rootY147_58 vY147_58 tY147_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY147_58al:Back rootY147_58 tY147_58al 114 2 53:=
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
def tY147_58ah:Shape:= ⟨6446967820480750934,158542994303114803200,246348245347012224000⟩
theorem fY147_58ah:Front rootY147_58 vY147_58 tY147_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY147_58ah:Back rootY147_58 tY147_58ah 146 2 28:=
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
def tY147_58blll:Shape:= ⟨12177185803092841412,75989310864961536000,108160290405508083953⟩
theorem fY147_58blll:Front rootY147_58 vY147_58 tY147_58blll 146 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58blll:Back rootY147_58 tY147_58blll 56 2 51:=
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
def tY147_58bllh:Shape:= ⟨11460900703220025600,74576033211698918400,106419190417439347200⟩
theorem fY147_58bllh:Front rootY147_58 vY147_58 tY147_58bllh 146 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58bllh:Back rootY147_58 tY147_58bllh 56 2 49:=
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
def tY147_58blh:Shape:= ⟨10028334830112153600,71743640601614613943,102937092583453867886⟩
theorem fY147_58blh:Front rootY147_58 vY147_58 tY147_58blh 146 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58blh:Back rootY147_58 tY147_58blh 56 2 42:=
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
def tY147_58bhl:Shape:= ⟨6446967820480750934,64598340639040034134,95925437113765248000⟩
theorem fY147_58bhl:Front rootY147_58 vY147_58 tY147_58bhl 146 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58bhl:Back rootY147_58 tY147_58bhl 56 2 28:=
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
def tY147_58bhhl:Shape:= ⟨2865873228782361600,61472090138503219200,95925437113765248000⟩
theorem fY147_58bhhl:Front rootY147_58 vY147_58 tY147_58bhhl 146 44 50:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58bhhl:Back rootY147_58 tY147_58bhhl 56 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY147_58bhhhl:Shape:= ⟨1433969331251712000,61472090138503219200,95925437113765248000⟩
theorem fY147_58bhhhl:Front rootY147_58 vY147_58 tY147_58bhhhl 146 51 53:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58bhhhl:Back rootY147_58 tY147_58bhhhl 56 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY147_58bhhhhlla:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fY147_58bhhhhlla:Front rootY147_58 vY147_58 tY147_58bhhhhlla 118 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58bhhhhlla:Back rootY147_58 tY147_58bhhhhlla 56 2 4:=
  (back (by unfold Three; decide +kernel))
def tY147_58bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fY147_58bhhhhllb:Front rootY147_58 vY147_58 tY147_58bhhhhllb 146 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58bhhhhllb:Back rootY147_58 tY147_58bhhhhllb 28 2 4:=
  (back (by unfold Three; decide +kernel))
def tY147_58bhhhhlh:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fY147_58bhhhhlh:Front rootY147_58 vY147_58 tY147_58bhhhhlh 146 55 55:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58bhhhhlh:Back rootY147_58 tY147_58bhhhhlh 56 2 3:=
  (back (by unfold Three; decide +kernel))
def tY147_58bhhhhh:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fY147_58bhhhhh:Front rootY147_58 vY147_58 tY147_58bhhhhh 146 56 56:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58bhhhhh:Back rootY147_58 tY147_58bhhhhh 56 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY147_58 (ha:Ray a):PairCheck rootY147_58 vY147_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY147_58 147 58 z ≤ dot vY147_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY147_58a :x.j ≤ 29
    · exact pair fY147_58al gY147_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY147_58ah gY147_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY147_58b :x.j ≤ 29
    · by_cases hY147_58bl :x.j ≤ 15
      · by_cases hY147_58bll :x.j ≤ 8
        · exact pair fY147_58blll gY147_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY147_58bllh gY147_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY147_58blh gY147_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY147_58bh :x.j ≤ 43
      · exact pair fY147_58bhl gY147_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY147_58bhh :x.j ≤ 50
        · exact pair fY147_58bhhl gY147_58bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY147_58bhhh :x.j ≤ 53
          · exact pair fY147_58bhhhl gY147_58bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY147_58bhhhh :x.j ≤ 55
            · by_cases hY147_58bhhhhl :x.j ≤ 54
              · by_cases hY147_58bhhhhll :x.b ≤ 118
                · exact pair fY147_58bhhhhlla gY147_58bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY147_58bhhhhllb gY147_58bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY147_58bhhhhlh gY147_58bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY147_58bhhhhh gY147_58bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY147_58:Packing rootY147_58 vY147_58:=
  ⟨checkY147_58 (Or.inl rfl),checkY147_58 (Or.inr (Or.inl rfl)),checkY147_58 (Or.inr (Or.inr rfl))⟩
def tY147_58:Pass86.Tag:=⟨rootY147_58,vY147_58,by decide,by decide,packY147_58⟩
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
def vY145_55:Shape:= ⟨645546951002450534400,3862837030172885452800,50486361818823475200⟩
def rootY145_55:Shape:= ⟨145,55,17⟩
def tY145_55all:Shape:= ⟨9312054722513675816,102680843448316486893,152751831335214105600⟩
theorem fY145_55all:Front rootY145_55 vY145_55 tY145_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55all:Back rootY145_55 tY145_55all 90 2 39:=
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
def tY145_55alh:Shape:= ⟨9312054722513675816,121714499830801754585,186179122053713433600⟩
theorem fY145_55alh:Front rootY145_55 vY145_55 tY145_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55alh:Back rootY145_55 tY145_55alh 110 2 40:=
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
def tY145_55ahl:Shape:= ⟨6446967820480750934,140207379072021504000,217935048236287795200⟩
theorem fY145_55ahl:Front rootY145_55 vY145_55 tY145_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55ahl:Back rootY145_55 tY145_55ahl 129 2 27:=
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
def tY145_55ahh:Shape:= ⟨2865873228782361600,156385863099456768000,243005516275162291200⟩
theorem fY145_55ahh:Front rootY145_55 vY145_55 tY145_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY145_55ahh:Back rootY145_55 tY145_55ahh 144 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY145_55blll:Shape:= ⟨11460900703220025600,72671401032941529600,103554008891727225600⟩
theorem fY145_55blll:Front rootY145_55 vY145_55 tY145_55blll 144 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55blll:Back rootY145_55 tY145_55blll 54 2 50:=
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
def tY145_55bllh:Shape:= ⟨10744616949412290560,71256673219163095040,101812940631598991360⟩
theorem fY145_55bllh:Front rootY145_55 vY145_55 tY145_55bllh 144 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55bllh:Back rootY145_55 tY145_55bllh 54 2 46:=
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
def tY145_55blh:Shape:= ⟨9312054722513675816,68420261959843005047,98330928754247979324⟩
theorem fY145_55blh:Front rootY145_55 vY145_55 tY145_55blh 144 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55blh:Back rootY145_55 tY145_55blh 54 2 40:=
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
def tY145_55bhl:Shape:= ⟨6446967820480750934,62697977170886587734,92582708041915315200⟩
theorem fY145_55bhl:Front rootY145_55 vY145_55 tY145_55bhl 144 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55bhl:Back rootY145_55 tY145_55bhl 54 2 27:=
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
def tY145_55bhhl:Shape:= ⟨2865873228782361600,59314958934845184000,92582708041915315200⟩
theorem fY145_55bhhl:Front rootY145_55 vY145_55 tY145_55bhhl 144 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55bhhl:Back rootY145_55 tY145_55bhhl 54 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY145_55bhhhl:Shape:= ⟨1433969331251712000,59314958934845184000,92582708041915315200⟩
theorem fY145_55bhhhl:Front rootY145_55 vY145_55 tY145_55bhhhl 144 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55bhhhl:Back rootY145_55 tY145_55bhhhl 54 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY145_55bhhhhlla:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fY145_55bhhhhlla:Front rootY145_55 vY145_55 tY145_55bhhhhlla 117 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55bhhhhlla:Back rootY145_55 tY145_55bhhhhlla 54 2 4:=
  (back (by unfold Three; decide +kernel))
def tY145_55bhhhhllb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fY145_55bhhhhllb:Front rootY145_55 vY145_55 tY145_55bhhhhllb 144 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55bhhhhllb:Back rootY145_55 tY145_55bhhhhllb 27 2 4:=
  (back (by unfold Three; decide +kernel))
def tY145_55bhhhhlh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fY145_55bhhhhlh:Front rootY145_55 vY145_55 tY145_55bhhhhlh 144 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55bhhhhlh:Back rootY145_55 tY145_55bhhhhlh 54 2 3:=
  (back (by unfold Three; decide +kernel))
def tY145_55bhhhhh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fY145_55bhhhhh:Front rootY145_55 vY145_55 tY145_55bhhhhh 144 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55bhhhhh:Back rootY145_55 tY145_55bhhhhh 54 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY145_55 (ha:Ray a):PairCheck rootY145_55 vY145_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY145_55 145 55 z ≤ dot vY145_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY145_55a :x.j ≤ 27
    · by_cases hY145_55al :x.j ≤ 14
      · exact pair fY145_55all gY145_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY145_55alh gY145_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY145_55ah :x.j ≤ 40
      · exact pair fY145_55ahl gY145_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY145_55ahh gY145_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY145_55b :x.j ≤ 27
    · by_cases hY145_55bl :x.j ≤ 14
      · by_cases hY145_55bll :x.j ≤ 8
        · exact pair fY145_55blll gY145_55blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY145_55bllh gY145_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY145_55blh gY145_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY145_55bh :x.j ≤ 40
      · exact pair fY145_55bhl gY145_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY145_55bhh :x.j ≤ 47
        · exact pair fY145_55bhhl gY145_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY145_55bhhh :x.j ≤ 50
          · exact pair fY145_55bhhhl gY145_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY145_55bhhhh :x.j ≤ 52
            · by_cases hY145_55bhhhhl :x.j ≤ 51
              · by_cases hY145_55bhhhhll :x.b ≤ 117
                · exact pair fY145_55bhhhhlla gY145_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY145_55bhhhhllb gY145_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY145_55bhhhhlh gY145_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY145_55bhhhhh gY145_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY145_55:Packing rootY145_55 vY145_55:=
  ⟨checkY145_55 (Or.inl rfl),checkY145_55 (Or.inr (Or.inl rfl)),checkY145_55 (Or.inr (Or.inr rfl))⟩
def tY145_55:Pass86.Tag:=⟨rootY145_55,vY145_55,by decide,by decide,packY145_55⟩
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
def vY125_60:Shape:= ⟨775410476692817203200,3711850968292952371200,87042099370044211200⟩
def rootY125_60:Shape:= ⟨125,60,18⟩
def tY125_60al:Shape:= ⟨12893472024686557867,123126883012618205867,178665771507250577067⟩
theorem fY125_60al:Front rootY125_60 vY125_60 tY125_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY125_60al:Back rootY125_60 tY125_60al 104 2 54:=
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
def tY125_60ah:Shape:= ⟨6446967820480750934,134814551062876416000,209578225556662963200⟩
theorem fY125_60ah:Front rootY125_60 vY125_60 tY125_60ah 90 31 58:=
  (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY125_60ah:Back rootY125_60 tY125_60ah 124 2 29:=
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
def tY125_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY125_60b:Front rootY125_60 vY125_60 tY125_60b 124 2 58:=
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
theorem gY125_60b:Back rootY125_60 tY125_60b 34 2 58:=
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
theorem checkY125_60 (ha:Ray a):PairCheck rootY125_60 vY125_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY125_60 125 60 z ≤ dot vY125_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY125_60a :x.j ≤ 30
    · exact pair fY125_60al gY125_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY125_60ah gY125_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY125_60b gY125_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY125_60:Packing rootY125_60 vY125_60:=
  ⟨checkY125_60 (Or.inl rfl),checkY125_60 (Or.inr (Or.inl rfl)),checkY125_60 (Or.inr (Or.inr rfl))⟩
def tY125_60:Pass86.Tag:=⟨rootY125_60,vY125_60,by decide,by decide,packY125_60⟩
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
def vY138_59:Shape:= ⟨748578217221759283200,3993309767607114700800,69431124889255680000⟩
def rootY138_59:Shape:= ⟨138,59,18⟩
def tY138_59al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fY138_59al:Front rootY138_59 vY138_59 tY138_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY138_59al:Back rootY138_59 tY138_59al 109 2 53:=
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
def tY138_59ah:Shape:= ⟨6446967820480750934,148835903886653644800,231305964523687526400⟩
theorem fY138_59ah:Front rootY138_59 vY138_59 tY138_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY138_59ah:Back rootY138_59 tY138_59ah 137 2 29:=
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
def tY138_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY138_59bl:Front rootY138_59 vY138_59 tY138_59bl 137 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY138_59bl:Back rootY138_59 tY138_59bl 47 2 57:=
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
def tY138_59bh:Shape:= ⟨6446967820480750934,56046705032349525334,81339653983039368534⟩
theorem fY138_59bh:Front rootY138_59 vY138_59 tY138_59bh 137 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY138_59bh:Back rootY138_59 tY138_59bh 47 2 29:=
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
theorem checkY138_59 (ha:Ray a):PairCheck rootY138_59 vY138_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY138_59 138 59 z ≤ dot vY138_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY138_59a :x.j ≤ 29
    · exact pair fY138_59al gY138_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY138_59ah gY138_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY138_59b :x.j ≤ 29
    · exact pair fY138_59bl gY138_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY138_59bh gY138_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY138_59:Packing rootY138_59 vY138_59:=
  ⟨checkY138_59 (Or.inl rfl),checkY138_59 (Or.inr (Or.inl rfl)),checkY138_59 (Or.inr (Or.inr rfl))⟩
def tY138_59:Pass86.Tag:=⟨rootY138_59,vY138_59,by decide,by decide,packY138_59⟩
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
def vY149_55:Shape:= ⟨645546951002450534400,3961768124387368396800,51671951895287808000⟩
def rootY149_55:Shape:= ⟨149,55,17⟩
def tY149_55all:Shape:= ⟨9312054722513675816,104584209086565013662,156094560407064038400⟩
theorem fY149_55all:Front rootY149_55 vY149_55 tY149_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55all:Back rootY149_55 tY149_55all 92 2 39:=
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
def tY149_55alh:Shape:= ⟨9312054722513675816,123617865469050281354,189521851125563366400⟩
theorem fY149_55alh:Front rootY149_55 vY149_55 tY149_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55alh:Back rootY149_55 tY149_55alh 112 2 40:=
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
def tY149_55ahl:Shape:= ⟨6446967820480750934,142364510275679539200,221277777308137728000⟩
theorem fY149_55ahl:Front rootY149_55 vY149_55 tY149_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55ahl:Back rootY149_55 tY149_55ahl 131 2 27:=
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
def tY149_55ahh:Shape:= ⟨2865873228782361600,160700125506772838400,249690974418862156800⟩
theorem fY149_55ahh:Front rootY149_55 vY149_55 tY149_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY149_55ahh:Back rootY149_55 tY149_55ahh 148 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY149_55bllll:Shape:= ⟨11460900703220025600,76480665390456307200,109284371943151468800⟩
theorem fY149_55bllll:Front rootY149_55 vY149_55 tY149_55bllll 148 2 5:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55bllll:Back rootY149_55 tY149_55bllll 58 2 48:=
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
def tY149_55blllh:Shape:= ⟨11460900703220025600,76480665390456307200,109284371943151468800⟩
theorem fY149_55blllh:Front rootY149_55 vY149_55 tY149_55blllh 148 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55blllh:Back rootY149_55 tY149_55blllh 58 2 49:=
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
def tY149_55bllh:Shape:= ⟨10744616949412290560,75065205797717196800,107543303782259025920⟩
theorem fY149_55bllh:Front rootY149_55 vY149_55 tY149_55bllh 148 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55bllh:Back rootY149_55 tY149_55bllh 58 2 46:=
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
def tY149_55blh:Shape:= ⟨9312054722513675816,72226993236340058585,104061292149180731077⟩
theorem fY149_55blh:Front rootY149_55 vY149_55 tY149_55blh 148 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55blh:Back rootY149_55 tY149_55blh 58 2 40:=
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
def tY149_55bhl:Shape:= ⟨6446967820480750934,66498704107193480534,99268166185615180800⟩
theorem fY149_55bhl:Front rootY149_55 vY149_55 tY149_55bhl 148 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55bhl:Back rootY149_55 tY149_55bhl 58 2 27:=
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
def tY149_55bhhl:Shape:= ⟨2865873228782361600,63629221342161254400,99268166185615180800⟩
theorem fY149_55bhhl:Front rootY149_55 vY149_55 tY149_55bhhl 148 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55bhhl:Back rootY149_55 tY149_55bhhl 58 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY149_55bhhhl:Shape:= ⟨1433969331251712000,63629221342161254400,99268166185615180800⟩
theorem fY149_55bhhhl:Front rootY149_55 vY149_55 tY149_55bhhhl 148 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55bhhhl:Back rootY149_55 tY149_55bhhhl 58 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY149_55bhhhhlla:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fY149_55bhhhhlla:Front rootY149_55 vY149_55 tY149_55bhhhhlla 119 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55bhhhhlla:Back rootY149_55 tY149_55bhhhhlla 58 2 4:=
  (back (by unfold Three; decide +kernel))
def tY149_55bhhhhllb:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fY149_55bhhhhllb:Front rootY149_55 vY149_55 tY149_55bhhhhllb 148 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55bhhhhllb:Back rootY149_55 tY149_55bhhhhllb 29 2 4:=
  (back (by unfold Three; decide +kernel))
def tY149_55bhhhhlh:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fY149_55bhhhhlh:Front rootY149_55 vY149_55 tY149_55bhhhhlh 148 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55bhhhhlh:Back rootY149_55 tY149_55bhhhhlh 58 2 3:=
  (back (by unfold Three; decide +kernel))
def tY149_55bhhhhh:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fY149_55bhhhhh:Front rootY149_55 vY149_55 tY149_55bhhhhh 148 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY149_55bhhhhh:Back rootY149_55 tY149_55bhhhhh 58 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY149_55 (ha:Ray a):PairCheck rootY149_55 vY149_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY149_55 149 55 z ≤ dot vY149_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY149_55a :x.j ≤ 27
    · by_cases hY149_55al :x.j ≤ 14
      · exact pair fY149_55all gY149_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY149_55alh gY149_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY149_55ah :x.j ≤ 40
      · exact pair fY149_55ahl gY149_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY149_55ahh gY149_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY149_55b :x.j ≤ 27
    · by_cases hY149_55bl :x.j ≤ 14
      · by_cases hY149_55bll :x.j ≤ 8
        · by_cases hY149_55blll :x.j ≤ 5
          · exact pair fY149_55bllll gY149_55bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY149_55blllh gY149_55blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY149_55bllh gY149_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY149_55blh gY149_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY149_55bh :x.j ≤ 40
      · exact pair fY149_55bhl gY149_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY149_55bhh :x.j ≤ 47
        · exact pair fY149_55bhhl gY149_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY149_55bhhh :x.j ≤ 50
          · exact pair fY149_55bhhhl gY149_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY149_55bhhhh :x.j ≤ 52
            · by_cases hY149_55bhhhhl :x.j ≤ 51
              · by_cases hY149_55bhhhhll :x.b ≤ 119
                · exact pair fY149_55bhhhhlla gY149_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY149_55bhhhhllb gY149_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY149_55bhhhhlh gY149_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY149_55bhhhhh gY149_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY149_55:Packing rootY149_55 vY149_55:=
  ⟨checkY149_55 (Or.inl rfl),checkY149_55 (Or.inr (Or.inl rfl)),checkY149_55 (Or.inr (Or.inr rfl))⟩
def tY149_55:Pass86.Tag:=⟨rootY149_55,vY149_55,by decide,by decide,packY149_55⟩
end
end Koala6979.Solve12.Packs
