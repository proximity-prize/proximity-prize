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
def vY140_58:Shape:= ⟨722190554768511590400,3974723145543727411200,48707976704126976000⟩
def rootY140_58:Shape:= ⟨140,58,18⟩
def tY140_58al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fY140_58al:Front rootY140_58 vY140_58 tY140_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY140_58al:Back rootY140_58 tY140_58al 110 2 53:=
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
def tY140_58ah:Shape:= ⟨6446967820480750934,150993035090311680000,234648693595537459200⟩
theorem fY140_58ah:Front rootY140_58 vY140_58 tY140_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY140_58ah:Back rootY140_58 tY140_58ah 139 2 28:=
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
def tY140_58blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY140_58blll:Front rootY140_58 vY140_58 tY140_58blll 139 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY140_58blll:Back rootY140_58 tY140_58blll 49 2 48:=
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
    (back (by unfold Three; decide +kernel))))
    (Back.join 37
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 43
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 46
    (back (by unfold Three; decide +kernel))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY140_58bllh:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY140_58bllh:Front rootY140_58 vY140_58 tY140_58bllh 139 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY140_58bllh:Back rootY140_58 tY140_58bllh 49 2 49:=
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
    (back (by unfold Three; decide +kernel))))
    (Back.join 37
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 43
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 46
    (back (by unfold Three; decide +kernel))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY140_58blh:Shape:= ⟨10028334830112153600,65080172147066287543,92908956871327224686⟩
theorem fY140_58blh:Front rootY140_58 vY140_58 tY140_58blh 139 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY140_58blh:Back rootY140_58 tY140_58blh 49 2 42:=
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
def tY140_58bhl:Shape:= ⟨6446967820480750934,57947068500502971734,84225885362290483200⟩
theorem fY140_58bhl:Front rootY140_58 vY140_58 tY140_58bhl 139 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY140_58bhl:Back rootY140_58 tY140_58bhl 49 2 28:=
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
def tY140_58bhh:Shape:= ⟨2865873228782361600,53922130925700096000,84225885362290483200⟩
theorem fY140_58bhh:Front rootY140_58 vY140_58 tY140_58bhh 139 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY140_58bhh:Back rootY140_58 tY140_58bhh 49 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY140_58 (ha:Ray a):PairCheck rootY140_58 vY140_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY140_58 140 58 z ≤ dot vY140_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY140_58a :x.j ≤ 29
    · exact pair fY140_58al gY140_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY140_58ah gY140_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY140_58b :x.j ≤ 29
    · by_cases hY140_58bl :x.j ≤ 15
      · by_cases hY140_58bll :x.j ≤ 8
        · exact pair fY140_58blll gY140_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY140_58bllh gY140_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY140_58blh gY140_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY140_58bh :x.j ≤ 43
      · exact pair fY140_58bhl gY140_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY140_58bhh gY140_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY140_58:Packing rootY140_58 vY140_58:=
  ⟨checkY140_58 (Or.inl rfl),checkY140_58 (Or.inr (Or.inl rfl)),checkY140_58 (Or.inr (Or.inr rfl))⟩
def tY140_58:Pass86.Tag:=⟨rootY140_58,vY140_58,by decide,by decide,packY140_58⟩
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
def vY139_56:Shape:= ⟨670502023064976384000,3785086040625682790400,70221518602070169600⟩
def rootY139_56:Shape:= ⟨139,56,17⟩
def tY139_56al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fY139_56al:Front rootY139_56 vY139_56 tY139_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY139_56al:Back rootY139_56 tY139_56al 108 2 52:=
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
def tY139_56ah:Shape:= ⟨6446967820480750934,149914469488482662400,232977329059612492800⟩
theorem fY139_56ah:Front rootY139_56 vY139_56 tY139_56ah 90 29 54:=
  (Front.join 41
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY139_56ah:Back rootY139_56 tY139_56ah 138 2 27:=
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
def tY139_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY139_56bl:Front rootY139_56 vY139_56 tY139_56bl 138 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY139_56bl:Back rootY139_56 tY139_56bl 48 2 54:=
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
def tY139_56bh:Shape:= ⟨6446967820480750934,56996886766426248534,82772245035333154134⟩
theorem fY139_56bh:Front rootY139_56 vY139_56 tY139_56bh 138 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY139_56bh:Back rootY139_56 tY139_56bh 48 2 27:=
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
theorem checkY139_56 (ha:Ray a):PairCheck rootY139_56 vY139_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY139_56 139 56 z ≤ dot vY139_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY139_56a :x.j ≤ 28
    · exact pair fY139_56al gY139_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY139_56ah gY139_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY139_56b :x.j ≤ 28
    · exact pair fY139_56bl gY139_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY139_56bh gY139_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY139_56:Packing rootY139_56 vY139_56:=
  ⟨checkY139_56 (Or.inl rfl),checkY139_56 (Or.inr (Or.inl rfl)),checkY139_56 (Or.inr (Or.inr rfl))⟩
def tY139_56:Pass86.Tag:=⟨rootY139_56,vY139_56,by decide,by decide,packY139_56⟩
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
def vY138_55:Shape:= ⟨645546951002450534400,3689707615297540300800,48411579185010892800⟩
def rootY138_55:Shape:= ⟨138,55,17⟩
def tY138_55all:Shape:= ⟨9312054722513675816,99825794990943696739,147737737727439206400⟩
theorem fY138_55all:Front rootY138_55 vY138_55 tY138_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY138_55all:Back rootY138_55 tY138_55all 87 2 39:=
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
def tY138_55alh:Shape:= ⟨9312054722513675816,117907768554304701047,179493663910013568000⟩
theorem fY138_55alh:Front rootY138_55 vY138_55 tY138_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY138_55alh:Back rootY138_55 tY138_55alh 106 2 40:=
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
def tY138_55ahl:Shape:= ⟨6446967820480750934,136971682266534451200,212920954628512896000⟩
theorem fY138_55ahl:Front rootY138_55 vY138_55 tY138_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY138_55ahl:Back rootY138_55 tY138_55ahl 126 2 27:=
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
def tY138_55ahh:Shape:= ⟨2865873228782361600,148835903886653644800,231305964523687526400⟩
theorem fY138_55ahh:Front rootY138_55 vY138_55 tY138_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY138_55ahh:Back rootY138_55 tY138_55ahh 137 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY138_55blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY138_55blll:Front rootY138_55 vY138_55 tY138_55blll 137 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY138_55blll:Back rootY138_55 tY138_55blll 47 2 48:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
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
def tY138_55bllh:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY138_55bllh:Front rootY138_55 vY138_55 tY138_55bllh 137 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY138_55bllh:Back rootY138_55 tY138_55bllh 47 2 46:=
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
def tY138_55blh:Shape:= ⟨9312054722513675816,61758482225973161354,88302792813115663754⟩
theorem fY138_55blh:Front rootY138_55 vY138_55 tY138_55blh 137 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY138_55blh:Back rootY138_55 tY138_55blh 47 2 40:=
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
def tY138_55bhl:Shape:= ⟨6446967820480750934,56046705032349525334,81339653983039368534⟩
theorem fY138_55bhl:Front rootY138_55 vY138_55 tY138_55bhl 137 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY138_55bhl:Back rootY138_55 tY138_55bhl 47 2 27:=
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
def tY138_55bhh:Shape:= ⟨2865873228782361600,51764999722042060800,80883156290440550400⟩
theorem fY138_55bhh:Front rootY138_55 vY138_55 tY138_55bhh 137 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY138_55bhh:Back rootY138_55 tY138_55bhh 47 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY138_55 (ha:Ray a):PairCheck rootY138_55 vY138_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY138_55 138 55 z ≤ dot vY138_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY138_55a :x.j ≤ 27
    · by_cases hY138_55al :x.j ≤ 14
      · exact pair fY138_55all gY138_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY138_55alh gY138_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY138_55ah :x.j ≤ 40
      · exact pair fY138_55ahl gY138_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY138_55ahh gY138_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY138_55b :x.j ≤ 27
    · by_cases hY138_55bl :x.j ≤ 14
      · by_cases hY138_55bll :x.j ≤ 8
        · exact pair fY138_55blll gY138_55blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY138_55bllh gY138_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY138_55blh gY138_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY138_55bh :x.j ≤ 40
      · exact pair fY138_55bhl gY138_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY138_55bhh gY138_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY138_55:Packing rootY138_55 vY138_55:=
  ⟨checkY138_55 (Or.inl rfl),checkY138_55 (Or.inr (Or.inl rfl)),checkY138_55 (Or.inr (Or.inr rfl))⟩
def tY138_55:Pass86.Tag:=⟨rootY138_55,vY138_55,by decide,by decide,packY138_55⟩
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
def vY143_52:Shape:= ⟨573201118408555008000,3575573815003324416000,50189964299707392000⟩
def rootY143_52:Shape:= ⟨143,52,16⟩
def tY143_52all:Shape:= ⟨9312054722513675816,101729160629192223508,151080466799289139200⟩
theorem fY143_52all:Front rootY143_52 vY143_52 tY143_52all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52all:Back rootY143_52 tY143_52all 89 2 39:=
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
def tY143_52alh:Shape:= ⟨8595777129542272000,117421691623266841600,181165028445938534400⟩
theorem fY143_52alh:Front rootY143_52 vY143_52 tY143_52alh 90 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52alh:Back rootY143_52 tY143_52alh 107 2 37:=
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
def tY143_52ah:Shape:= ⟨5730710763630451200,154228731895798732800,239662787203312358400⟩
theorem fY143_52ah:Front rootY143_52 vY143_52 tY143_52ah 90 27 50:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY143_52ah:Back rootY143_52 tY143_52ah 142 2 25:=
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
def tY143_52bllll:Shape:= ⟨10744616949412290560,69352406929886044160,98947759056268974080⟩
theorem fY143_52bllll:Front rootY143_52 vY143_52 tY143_52bllll 142 2 5:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52bllll:Back rootY143_52 tY143_52bllll 52 2 47:=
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
def tY143_52blllh:Shape:= ⟨10744616949412290560,69352406929886044160,98947759056268974080⟩
theorem fY143_52blllh:Front rootY143_52 vY143_52 tY143_52blllh 142 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52blllh:Back rootY143_52 tY143_52blllh 52 2 46:=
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
def tY143_52bllh:Shape:= ⟨10028334830112153600,67935944341872713143,97206729319381500343⟩
theorem fY143_52bllh:Front rootY143_52 vY143_52 tY143_52bllh 142 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52bllh:Back rootY143_52 tY143_52bllh 52 2 43:=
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
def tY143_52blh:Shape:= ⟨8595777129542272000,65094616510985113600,93724824137041177600⟩
theorem fY143_52blh:Front rootY143_52 vY143_52 tY143_52blh 142 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52blh:Back rootY143_52 tY143_52blh 52 2 37:=
  (Back.join 19
    (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 15
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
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
    (back (by unfold Three; decide +kernel))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY143_52bhl:Shape:= ⟨5730710763630451200,59348940937752883200,89239978970065382400⟩
theorem fY143_52bhl:Front rootY143_52 vY143_52 tY143_52bhl 142 27 38:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52bhl:Back rootY143_52 tY143_52bhl 52 2 25:=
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
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY143_52bhhl:Shape:= ⟨2865873228782361600,57157827731187148800,89239978970065382400⟩
theorem fY143_52bhhl:Front rootY143_52 vY143_52 tY143_52bhhl 142 39 44:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52bhhl:Back rootY143_52 tY143_52bhhl 52 2 13:=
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
def tY143_52bhhhl:Shape:= ⟨1433969331251712000,57157827731187148800,89239978970065382400⟩
theorem fY143_52bhhhl:Front rootY143_52 vY143_52 tY143_52bhhhl 142 45 47:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52bhhhl:Back rootY143_52 tY143_52bhhhl 52 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY143_52bhhhhlla:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_52bhhhhlla:Front rootY143_52 vY143_52 tY143_52bhhhhlla 116 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52bhhhhlla:Back rootY143_52 tY143_52bhhhhlla 52 2 4:=
  (back (by unfold Three; decide +kernel))
def tY143_52bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fY143_52bhhhhllb:Front rootY143_52 vY143_52 tY143_52bhhhhllb 142 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52bhhhhllb:Back rootY143_52 tY143_52bhhhhllb 26 2 4:=
  (back (by unfold Three; decide +kernel))
def tY143_52bhhhhlh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_52bhhhhlh:Front rootY143_52 vY143_52 tY143_52bhhhhlh 142 49 49:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52bhhhhlh:Back rootY143_52 tY143_52bhhhhlh 52 2 3:=
  (back (by unfold Three; decide +kernel))
def tY143_52bhhhhh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_52bhhhhh:Front rootY143_52 vY143_52 tY143_52bhhhhh 142 50 50:=
  (front (by unfold Three; decide +kernel))
theorem gY143_52bhhhhh:Back rootY143_52 tY143_52bhhhhh 52 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY143_52 (ha:Ray a):PairCheck rootY143_52 vY143_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY143_52 143 52 z ≤ dot vY143_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY143_52a :x.j ≤ 26
    · by_cases hY143_52al :x.j ≤ 14
      · exact pair fY143_52all gY143_52all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_52alh gY143_52alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY143_52ah gY143_52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY143_52b :x.j ≤ 26
    · by_cases hY143_52bl :x.j ≤ 14
      · by_cases hY143_52bll :x.j ≤ 8
        · by_cases hY143_52blll :x.j ≤ 5
          · exact pair fY143_52bllll gY143_52bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY143_52blllh gY143_52blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY143_52bllh gY143_52bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_52blh gY143_52blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY143_52bh :x.j ≤ 38
      · exact pair fY143_52bhl gY143_52bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY143_52bhh :x.j ≤ 44
        · exact pair fY143_52bhhl gY143_52bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY143_52bhhh :x.j ≤ 47
          · exact pair fY143_52bhhhl gY143_52bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY143_52bhhhh :x.j ≤ 49
            · by_cases hY143_52bhhhhl :x.j ≤ 48
              · by_cases hY143_52bhhhhll :x.b ≤ 116
                · exact pair fY143_52bhhhhlla gY143_52bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY143_52bhhhhllb gY143_52bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY143_52bhhhhlh gY143_52bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY143_52bhhhhh gY143_52bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY143_52:Packing rootY143_52 vY143_52:=
  ⟨checkY143_52 (Or.inl rfl),checkY143_52 (Or.inr (Or.inl rfl)),checkY143_52 (Or.inr (Or.inr rfl))⟩
def tY143_52:Pass86.Tag:=⟨rootY143_52,vY143_52,by decide,by decide,packY143_52⟩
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
def vY121_56:Shape:= ⟨670502023064976384000,3331893370339925452800,63107975186739763200⟩
def rootY121_56:Shape:= ⟨121,56,17⟩
def tY121_56al:Shape:= ⟨12177185803092841412,116945843846916511624,169761692267038030306⟩
theorem fY121_56al:Front rootY121_56 vY121_56 tY121_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY121_56al:Back rootY121_56 tY121_56al 99 2 52:=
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
def tY121_56ah:Shape:= ⟨6446967820480750934,130500288655560345600,202892767412963097600⟩
theorem fY121_56ah:Front rootY121_56 vY121_56 tY121_56ah 90 29 54:=
  (Front.join 41
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY121_56ah:Back rootY121_56 tY121_56ah 120 2 27:=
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
def tY121_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY121_56bl:Front rootY121_56 vY121_56 tY121_56bl 120 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY121_56bl:Back rootY121_56 tY121_56bl 30 2 54:=
  (Back.join 28
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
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
def tY121_56bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fY121_56bh:Front rootY121_56 vY121_56 tY121_56bh 120 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY121_56bh:Back rootY121_56 tY121_56bh 30 2 27:=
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
theorem checkY121_56 (ha:Ray a):PairCheck rootY121_56 vY121_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY121_56 121 56 z ≤ dot vY121_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY121_56a :x.j ≤ 28
    · exact pair fY121_56al gY121_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY121_56ah gY121_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY121_56b :x.j ≤ 28
    · exact pair fY121_56bl gY121_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY121_56bh gY121_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY121_56:Packing rootY121_56 vY121_56:=
  ⟨checkY121_56 (Or.inl rfl),checkY121_56 (Or.inr (Or.inl rfl)),checkY121_56 (Or.inr (Or.inr rfl))⟩
def tY121_56:Pass86.Tag:=⟨rootY121_56,vY121_56,by decide,by decide,packY121_56⟩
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
def vY145_56:Shape:= ⟨670502023064976384000,3936150264054268569600,72592699740513638400⟩
def rootY145_56:Shape:= ⟨145,56,17⟩
def tY145_56al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fY145_56al:Front rootY145_56 vY145_56 tY145_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY145_56al:Back rootY145_56 tY145_56al 111 2 52:=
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
def tY145_56ah:Shape:= ⟨6446967820480750934,156385863099456768000,243005516275162291200⟩
theorem fY145_56ah:Front rootY145_56 vY145_56 tY145_56ah 90 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY145_56ah:Back rootY145_56 tY145_56ah 144 2 27:=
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
def tY145_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY145_56bl:Front rootY145_56 vY145_56 tY145_56bl 144 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY145_56bl:Back rootY145_56 tY145_56bl 54 2 54:=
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
def tY145_56bh:Shape:= ⟨6446967820480750934,62697977170886587734,92582708041915315200⟩
theorem fY145_56bh:Front rootY145_56 vY145_56 tY145_56bh 144 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY145_56bh:Back rootY145_56 tY145_56bh 54 2 27:=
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
theorem checkY145_56 (ha:Ray a):PairCheck rootY145_56 vY145_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY145_56 145 56 z ≤ dot vY145_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY145_56a :x.j ≤ 28
    · exact pair fY145_56al gY145_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY145_56ah gY145_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY145_56b :x.j ≤ 28
    · exact pair fY145_56bl gY145_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY145_56bh gY145_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY145_56:Packing rootY145_56 vY145_56:=
  ⟨checkY145_56 (Or.inl rfl),checkY145_56 (Or.inr (Or.inl rfl)),checkY145_56 (Or.inr (Or.inr rfl))⟩
def tY145_56:Pass86.Tag:=⟨rootY145_56,vY145_56,by decide,by decide,packY145_56⟩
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
def vY146_57:Shape:= ⟨695901692145312460800,4034418569998177536000,97910015631409152000⟩
def rootY146_57:Shape:= ⟨146,57,17⟩
def tY146_57al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fY146_57al:Front rootY146_57 vY146_57 tY146_57al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY146_57al:Back rootY146_57 tY146_57al 112 2 52:=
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
def tY146_57ah:Shape:= ⟨6446967820480750934,157464428701285785600,244676880811087257600⟩
theorem fY146_57ah:Front rootY146_57 vY146_57 tY146_57ah 90 29 55:=
  (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY146_57ah:Back rootY146_57 tY146_57ah 145 2 28:=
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
def tY146_57b:Shape:= ⟨12177185803092841412,75036833353753280753,106727699664542271248⟩
theorem fY146_57b:Front rootY146_57 vY146_57 tY146_57b 145 2 55:=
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
theorem gY146_57b:Back rootY146_57 tY146_57b 55 2 55:=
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
    (Back.join 42
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 49
    (Back.join 46
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 52
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 54
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY146_57 (ha:Ray a):PairCheck rootY146_57 vY146_57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY146_57 146 57 z ≤ dot vY146_57 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY146_57a :x.j ≤ 28
    · exact pair fY146_57al gY146_57al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY146_57ah gY146_57ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY146_57b gY146_57b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY146_57:Packing rootY146_57 vY146_57:=
  ⟨checkY146_57 (Or.inl rfl),checkY146_57 (Or.inr (Or.inl rfl)),checkY146_57 (Or.inr (Or.inr rfl))⟩
def tY146_57:Pass86.Tag:=⟨rootY146_57,vY146_57,by decide,by decide,packY146_57⟩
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
def vY144_58:Shape:= ⟨722190554768511590400,4079384601321097728000,49893566780591308800⟩
def rootY144_58:Shape:= ⟨144,58,18⟩
def tY144_58al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fY144_58al:Front rootY144_58 vY144_58 tY144_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY144_58al:Back rootY144_58 tY144_58al 112 2 53:=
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
def tY144_58ah:Shape:= ⟨6446967820480750934,155307297497627750400,241334151739237324800⟩
theorem fY144_58ah:Front rootY144_58 vY144_58 tY144_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY144_58ah:Back rootY144_58 tY144_58ah 143 2 28:=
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
def tY144_58blll:Shape:= ⟨11460900703220025600,71719084943562835200,102121418128871164800⟩
theorem fY144_58blll:Front rootY144_58 vY144_58 tY144_58blll 143 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY144_58blll:Back rootY144_58 tY144_58blll 53 2 50:=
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
def tY144_58bllh:Shape:= ⟨11460900703220025600,71719084943562835200,102121418128871164800⟩
theorem fY144_58bllh:Front rootY144_58 vY144_58 tY144_58bllh 143 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY144_58bllh:Back rootY144_58 tY144_58bllh 53 2 49:=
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
def tY144_58blh:Shape:= ⟨10028334830112153600,68887868406808188343,98639320135399592229⟩
theorem fY144_58blh:Front rootY144_58 vY144_58 tY144_58blh 143 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY144_58blh:Back rootY144_58 tY144_58blh 53 2 42:=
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
def tY144_58bhl:Shape:= ⟨6446967820480750934,61747795436809864534,90911343505990348800⟩
theorem fY144_58bhl:Front rootY144_58 vY144_58 tY144_58bhl 143 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY144_58bhl:Back rootY144_58 tY144_58bhl 53 2 28:=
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
def tY144_58bhhl:Shape:= ⟨2865873228782361600,58236393333016166400,90911343505990348800⟩
theorem fY144_58bhhl:Front rootY144_58 vY144_58 tY144_58bhhl 143 44 50:=
  (front (by unfold Three; decide +kernel))
theorem gY144_58bhhl:Back rootY144_58 tY144_58bhhl 53 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY144_58bhhhl:Shape:= ⟨1433969331251712000,58236393333016166400,90911343505990348800⟩
theorem fY144_58bhhhl:Front rootY144_58 vY144_58 tY144_58bhhhl 143 51 53:=
  (front (by unfold Three; decide +kernel))
theorem gY144_58bhhhl:Back rootY144_58 tY144_58bhhhl 53 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY144_58bhhhhlla:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fY144_58bhhhhlla:Front rootY144_58 vY144_58 tY144_58bhhhhlla 117 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY144_58bhhhhlla:Back rootY144_58 tY144_58bhhhhlla 53 2 4:=
  (back (by unfold Three; decide +kernel))
def tY144_58bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fY144_58bhhhhllb:Front rootY144_58 vY144_58 tY144_58bhhhhllb 143 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY144_58bhhhhllb:Back rootY144_58 tY144_58bhhhhllb 26 2 4:=
  (back (by unfold Three; decide +kernel))
def tY144_58bhhhhlh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fY144_58bhhhhlh:Front rootY144_58 vY144_58 tY144_58bhhhhlh 143 55 55:=
  (front (by unfold Three; decide +kernel))
theorem gY144_58bhhhhlh:Back rootY144_58 tY144_58bhhhhlh 53 2 3:=
  (back (by unfold Three; decide +kernel))
def tY144_58bhhhhh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fY144_58bhhhhh:Front rootY144_58 vY144_58 tY144_58bhhhhh 143 56 56:=
  (front (by unfold Three; decide +kernel))
theorem gY144_58bhhhhh:Back rootY144_58 tY144_58bhhhhh 53 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY144_58 (ha:Ray a):PairCheck rootY144_58 vY144_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY144_58 144 58 z ≤ dot vY144_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY144_58a :x.j ≤ 29
    · exact pair fY144_58al gY144_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY144_58ah gY144_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY144_58b :x.j ≤ 29
    · by_cases hY144_58bl :x.j ≤ 15
      · by_cases hY144_58bll :x.j ≤ 8
        · exact pair fY144_58blll gY144_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY144_58bllh gY144_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY144_58blh gY144_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY144_58bh :x.j ≤ 43
      · exact pair fY144_58bhl gY144_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY144_58bhh :x.j ≤ 50
        · exact pair fY144_58bhhl gY144_58bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY144_58bhhh :x.j ≤ 53
          · exact pair fY144_58bhhhl gY144_58bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY144_58bhhhh :x.j ≤ 55
            · by_cases hY144_58bhhhhl :x.j ≤ 54
              · by_cases hY144_58bhhhhll :x.b ≤ 117
                · exact pair fY144_58bhhhhlla gY144_58bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY144_58bhhhhllb gY144_58bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY144_58bhhhhlh gY144_58bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY144_58bhhhhh gY144_58bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY144_58:Packing rootY144_58 vY144_58:=
  ⟨checkY144_58 (Or.inl rfl),checkY144_58 (Or.inr (Or.inl rfl)),checkY144_58 (Or.inr (Or.inr rfl))⟩
def tY144_58:Pass86.Tag:=⟨rootY144_58,vY144_58,by decide,by decide,packY144_58⟩
end
end Koala6979.Solve12.Packs
