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
def vY145_60:Shape:= ⟨775410476692817203200,4252942127892213043200,96922023244012339200⟩
def rootY145_60:Shape:= ⟨145,60,18⟩
def tY145_60al:Shape:= ⟨12893472024686557867,132653092985407965867,192991678722328721067⟩
theorem fY145_60al:Front rootY145_60 vY145_60 tY145_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY145_60al:Back rootY145_60 tY145_60al 114 2 54:=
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
def tY145_60ah:Shape:= ⟨6446967820480750934,156385863099456768000,243005516275162291200⟩
theorem fY145_60ah:Front rootY145_60 vY145_60 tY145_60ah 90 31 58:=
  (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY145_60ah:Back rootY145_60 tY145_60ah 144 2 29:=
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
def tY145_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY145_60b:Front rootY145_60 vY145_60 tY145_60b 144 2 58:=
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
theorem gY145_60b:Back rootY145_60 tY145_60b 54 2 58:=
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
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 44
    (Back.join 37
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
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
theorem checkY145_60 (ha:Ray a):PairCheck rootY145_60 vY145_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY145_60 145 60 z ≤ dot vY145_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY145_60a :x.j ≤ 30
    · exact pair fY145_60al gY145_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY145_60ah gY145_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY145_60b gY145_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY145_60:Packing rootY145_60 vY145_60:=
  ⟨checkY145_60 (Or.inl rfl),checkY145_60 (Or.inr (Or.inl rfl)),checkY145_60 (Or.inr (Or.inr rfl))⟩
def tY145_60:Pass86.Tag:=⟨rootY145_60,vY145_60,by decide,by decide,packY145_60⟩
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
def vY140_55:Shape:= ⟨645546951002450534400,3739173162404781772800,49004374223243059200⟩
def rootY140_55:Shape:= ⟨140,55,17⟩
def tY140_55all:Shape:= ⟨9312054722513675816,100777477810067960124,149409102263364172800⟩
theorem fY140_55all:Front rootY140_55 vY140_55 tY140_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55all:Back rootY140_55 tY140_55all 88 2 39:=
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
def tY140_55alh:Shape:= ⟨9312054722513675816,118859451373428964431,181165028445938534400⟩
theorem fY140_55alh:Front rootY140_55 vY140_55 tY140_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55alh:Back rootY140_55 tY140_55alh 107 2 40:=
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
def tY140_55ahl:Shape:= ⟨6446967820480750934,138050247868363468800,214592319164437862400⟩
theorem fY140_55ahl:Front rootY140_55 vY140_55 tY140_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55ahl:Back rootY140_55 tY140_55ahl 127 2 27:=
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
def tY140_55ahh:Shape:= ⟨2865873228782361600,150993035090311680000,234648693595537459200⟩
theorem fY140_55ahh:Front rootY140_55 vY140_55 tY140_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY140_55ahh:Back rootY140_55 tY140_55ahh 139 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY140_55blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY140_55blll:Front rootY140_55 vY140_55 tY140_55blll 139 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55blll:Back rootY140_55 tY140_55blll 49 2 48:=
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
def tY140_55bllh:Shape:= ⟨10744616949412290560,66496007495970467840,94649986693273948160⟩
theorem fY140_55bllh:Front rootY140_55 vY140_55 tY140_55bllh 139 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55bllh:Back rootY140_55 tY140_55bllh 49 2 46:=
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
def tY140_55blh:Shape:= ⟨9312054722513675816,63661847864221688124,91167974510582039631⟩
theorem fY140_55blh:Front rootY140_55 vY140_55 tY140_55blh 139 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55blh:Back rootY140_55 tY140_55blh 49 2 40:=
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
def tY140_55bhl:Shape:= ⟨6446967820480750934,57947068500502971734,84225885362290483200⟩
theorem fY140_55bhl:Front rootY140_55 vY140_55 tY140_55bhl 139 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55bhl:Back rootY140_55 tY140_55bhl 49 2 27:=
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
def tY140_55bhhl:Shape:= ⟨2865873228782361600,53922130925700096000,84225885362290483200⟩
theorem fY140_55bhhl:Front rootY140_55 vY140_55 tY140_55bhhl 139 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55bhhl:Back rootY140_55 tY140_55bhhl 49 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY140_55bhhhl:Shape:= ⟨1433969331251712000,53922130925700096000,84225885362290483200⟩
theorem fY140_55bhhhl:Front rootY140_55 vY140_55 tY140_55bhhhl 139 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55bhhhl:Back rootY140_55 tY140_55bhhhl 49 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY140_55bhhhhlla:Shape:= ⟨979771007352268800,53922130925700096000,84225885362290483200⟩
theorem fY140_55bhhhhlla:Front rootY140_55 vY140_55 tY140_55bhhhhlla 115 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55bhhhhlla:Back rootY140_55 tY140_55bhhhhlla 49 2 4:=
  (back (by unfold Three; decide +kernel))
def tY140_55bhhhhllb:Shape:= ⟨979771007352268800,26957990879974656000,42441771964166323200⟩
theorem fY140_55bhhhhllb:Front rootY140_55 vY140_55 tY140_55bhhhhllb 139 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55bhhhhllb:Back rootY140_55 tY140_55bhhhhllb 24 2 4:=
  (back (by unfold Three; decide +kernel))
def tY140_55bhhhhlh:Shape:= ⟨979771007352268800,53922130925700096000,84225885362290483200⟩
theorem fY140_55bhhhhlh:Front rootY140_55 vY140_55 tY140_55bhhhhlh 139 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55bhhhhlh:Back rootY140_55 tY140_55bhhhhlh 49 2 3:=
  (back (by unfold Three; decide +kernel))
def tY140_55bhhhhh:Shape:= ⟨979771007352268800,53922130925700096000,84225885362290483200⟩
theorem fY140_55bhhhhh:Front rootY140_55 vY140_55 tY140_55bhhhhh 139 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55bhhhhh:Back rootY140_55 tY140_55bhhhhh 49 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY140_55 (ha:Ray a):PairCheck rootY140_55 vY140_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY140_55 140 55 z ≤ dot vY140_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY140_55a :x.j ≤ 27
    · by_cases hY140_55al :x.j ≤ 14
      · exact pair fY140_55all gY140_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY140_55alh gY140_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY140_55ah :x.j ≤ 40
      · exact pair fY140_55ahl gY140_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY140_55ahh gY140_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY140_55b :x.j ≤ 27
    · by_cases hY140_55bl :x.j ≤ 14
      · by_cases hY140_55bll :x.j ≤ 8
        · exact pair fY140_55blll gY140_55blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY140_55bllh gY140_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY140_55blh gY140_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY140_55bh :x.j ≤ 40
      · exact pair fY140_55bhl gY140_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY140_55bhh :x.j ≤ 47
        · exact pair fY140_55bhhl gY140_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY140_55bhhh :x.j ≤ 50
          · exact pair fY140_55bhhhl gY140_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY140_55bhhhh :x.j ≤ 52
            · by_cases hY140_55bhhhhl :x.j ≤ 51
              · by_cases hY140_55bhhhhll :x.b ≤ 115
                · exact pair fY140_55bhhhhlla gY140_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY140_55bhhhhllb gY140_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY140_55bhhhhlh gY140_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY140_55bhhhhh gY140_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY140_55:Packing rootY140_55 vY140_55:=
  ⟨checkY140_55 (Or.inl rfl),checkY140_55 (Or.inr (Or.inl rfl)),checkY140_55 (Or.inr (Or.inr rfl))⟩
def tY140_55:Pass86.Tag:=⟨rootY140_55,vY140_55,by decide,by decide,packY140_55⟩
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
def vY146_51:Shape:= ⟨549777436566799564800,3549412596996555264000,98898008018805964800⟩
def rootY146_51:Shape:= ⟨146,51,15⟩
def tY146_51al:Shape:= ⟨10744616949412290560,121719729885004943360,181165028445938534400⟩
theorem fY146_51al:Front rootY146_51 vY146_51 tY146_51al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY146_51al:Back rootY146_51 tY146_51al 107 2 49:=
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
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY146_51ah:Shape:= ⟨5730710763630451200,155307297497627750400,241334151739237324800⟩
theorem fY146_51ah:Front rootY146_51 vY146_51 tY146_51ah 90 26 49:=
  (Front.join 37
    (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY146_51ah:Back rootY146_51 tY146_51ah 143 2 25:=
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
def tY146_51b:Shape:= ⟨10744616949412290560,72208806363801620480,103245531419264000000⟩
theorem fY146_51b:Front rootY146_51 vY146_51 tY146_51b 145 2 49:=
  (Front.join 25
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 37
    (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 43
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (Front.join 45
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY146_51b:Back rootY146_51 tY146_51b 55 2 49:=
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
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY146_51 (ha:Ray a):PairCheck rootY146_51 vY146_51 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY146_51 146 51 z ≤ dot vY146_51 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY146_51a :x.j ≤ 25
    · exact pair fY146_51al gY146_51al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY146_51ah gY146_51ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY146_51b gY146_51b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY146_51:Packing rootY146_51 vY146_51:=
  ⟨checkY146_51 (Or.inl rfl),checkY146_51 (Or.inr (Or.inl rfl)),checkY146_51 (Or.inr (Or.inr rfl))⟩
def tY146_51:Pass86.Tag:=⟨rootY146_51,vY146_51,by decide,by decide,packY146_51⟩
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
def vY148_59:Shape:= ⟨748578217221759283200,4259409377228642764800,73383093453328128000⟩
def rootY148_59:Shape:= ⟨148,59,18⟩
def tY148_59al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fY148_59al:Front rootY148_59 vY148_59 tY148_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY148_59al:Back rootY148_59 tY148_59al 114 2 53:=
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
def tY148_59ah:Shape:= ⟨6446967820480750934,159621559904943820800,248019609882937190400⟩
theorem fY148_59ah:Front rootY148_59 vY148_59 tY148_59ah 90 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY148_59ah:Back rootY148_59 tY148_59ah 147 2 29:=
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
def tY148_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY148_59bl:Front rootY148_59 vY148_59 tY148_59bl 147 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY148_59bl:Back rootY148_59 tY148_59bl 57 2 57:=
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
def tY148_59bh:Shape:= ⟨6446967820480750934,65548522373116757334,97596801649690214400⟩
theorem fY148_59bh:Front rootY148_59 vY148_59 tY148_59bh 147 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY148_59bh:Back rootY148_59 tY148_59bh 57 2 29:=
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
theorem checkY148_59 (ha:Ray a):PairCheck rootY148_59 vY148_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY148_59 148 59 z ≤ dot vY148_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY148_59a :x.j ≤ 29
    · exact pair fY148_59al gY148_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY148_59ah gY148_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY148_59b :x.j ≤ 29
    · exact pair fY148_59bl gY148_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY148_59bh gY148_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY148_59:Packing rootY148_59 vY148_59:=
  ⟨checkY148_59 (Or.inl rfl),checkY148_59 (Or.inr (Or.inl rfl)),checkY148_59 (Or.inr (Or.inr rfl))⟩
def tY148_59:Pass86.Tag:=⟨rootY148_59,vY148_59,by decide,by decide,packY148_59⟩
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
def vY129_61:Shape:= ⟨803131929706738176000,3908745717245756006400,45151206474733977600⟩
def rootY129_61:Shape:= ⟨129,61,19⟩
def tY129_61al:Shape:= ⟨12893472024686557867,125032125007176157867,181530952950266205867⟩
theorem fY129_61al:Front rootY129_61 vY129_61 tY129_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY129_61al:Back rootY129_61 tY129_61al 106 2 54:=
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
def tY129_61ahl:Shape:= ⟨7163232505033175040,139128813470192486400,216263683700362828800⟩
theorem fY129_61ahl:Front rootY129_61 vY129_61 tY129_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY129_61ahl:Back rootY129_61 tY129_61ahl 128 2 30:=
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
def tY129_61ahh:Shape:= ⟨3582031125505044480,139128813470192486400,216263683700362828800⟩
theorem fY129_61ahh:Front rootY129_61 vY129_61 tY129_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY129_61ahh:Back rootY129_61 tY129_61ahh 128 2 15:=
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
def tY129_61bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY129_61bll:Front rootY129_61 vY129_61 tY129_61bll 128 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY129_61bll:Back rootY129_61 tY129_61bll 38 2 52:=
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
def tY129_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY129_61blh:Front rootY129_61 vY129_61 tY129_61blh 128 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY129_61blh:Back rootY129_61 tY129_61blh 38 2 44:=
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
def tY129_61bhl:Shape:= ⟨7163232505033175040,48927109156335206400,70186953731657825280⟩
theorem fY129_61bhl:Front rootY129_61 vY129_61 tY129_61bhl 128 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY129_61bhl:Back rootY129_61 tY129_61bhl 38 2 30:=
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
def tY129_61bhh:Shape:= ⟨3582031125505044480,42057909305580902400,65840875467115852800⟩
theorem fY129_61bhh:Front rootY129_61 vY129_61 tY129_61bhh 128 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY129_61bhh:Back rootY129_61 tY129_61bhh 38 2 15:=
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
theorem checkY129_61 (ha:Ray a):PairCheck rootY129_61 vY129_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY129_61 129 61 z ≤ dot vY129_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY129_61a :x.j ≤ 30
    · exact pair fY129_61al gY129_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY129_61ah :x.j ≤ 45
      · exact pair fY129_61ahl gY129_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY129_61ahh gY129_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY129_61b :x.j ≤ 30
    · by_cases hY129_61bl :x.j ≤ 16
      · exact pair fY129_61bll gY129_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY129_61blh gY129_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY129_61bh :x.j ≤ 45
      · exact pair fY129_61bhl gY129_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY129_61bhh gY129_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY129_61:Packing rootY129_61 vY129_61:=
  ⟨checkY129_61 (Or.inl rfl),checkY129_61 (Or.inr (Or.inl rfl)),checkY129_61 (Or.inr (Or.inr rfl))⟩
def tY129_61:Pass86.Tag:=⟨rootY129_61,vY129_61,by decide,by decide,packY129_61⟩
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
def vY140_60:Shape:= ⟨775410476692817203200,4117669337992397875200,94452042275520307200⟩
def rootY140_60:Shape:= ⟨140,60,18⟩
def tY140_60al:Shape:= ⟨12893472024686557867,130747850990850013867,190126497279313092267⟩
theorem fY140_60al:Front rootY140_60 vY140_60 tY140_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY140_60al:Back rootY140_60 tY140_60al 112 2 54:=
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
def tY140_60ah:Shape:= ⟨6446967820480750934,150993035090311680000,234648693595537459200⟩
theorem fY140_60ah:Front rootY140_60 vY140_60 tY140_60ah 90 31 58:=
  (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY140_60ah:Back rootY140_60 tY140_60ah 139 2 29:=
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
def tY140_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY140_60b:Front rootY140_60 vY140_60 tY140_60b 139 2 58:=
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
theorem gY140_60b:Back rootY140_60 tY140_60b 49 2 58:=
  (Back.join 30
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
theorem checkY140_60 (ha:Ray a):PairCheck rootY140_60 vY140_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY140_60 140 60 z ≤ dot vY140_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY140_60a :x.j ≤ 30
    · exact pair fY140_60al gY140_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY140_60ah gY140_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY140_60b gY140_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY140_60:Packing rootY140_60 vY140_60:=
  ⟨checkY140_60 (Or.inl rfl),checkY140_60 (Or.inr (Or.inl rfl)),checkY140_60 (Or.inr (Or.inr rfl))⟩
def tY140_60:Pass86.Tag:=⟨rootY140_60,vY140_60,by decide,by decide,packY140_60⟩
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
def vY130_56:Shape:= ⟨670502023064976384000,3558489705482804121600,66664746894404966400⟩
def rootY130_56:Shape:= ⟨130,56,17⟩
def tY130_56al:Shape:= ⟨12177185803092841412,121708231402957787859,176924645971867093836⟩
theorem fY130_56al:Front rootY130_56 vY130_56 tY130_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY130_56al:Back rootY130_56 tY130_56al 104 2 52:=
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
def tY130_56ah:Shape:= ⟨6446967820480750934,140207379072021504000,217935048236287795200⟩
theorem fY130_56ah:Front rootY130_56 vY130_56 tY130_56ah 90 29 54:=
  (Front.join 41
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY130_56ah:Back rootY130_56 tY130_56ah 129 2 27:=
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
def tY130_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY130_56bl:Front rootY130_56 vY130_56 tY130_56bl 129 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY130_56bl:Back rootY130_56 tY130_56bl 39 2 54:=
  (Back.join 28
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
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
def tY130_56bh:Shape:= ⟨6446967820480750934,48445251159735739734,69878925564689083734⟩
theorem fY130_56bh:Front rootY130_56 vY130_56 tY130_56bh 129 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY130_56bh:Back rootY130_56 tY130_56bh 39 2 27:=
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
theorem checkY130_56 (ha:Ray a):PairCheck rootY130_56 vY130_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY130_56 130 56 z ≤ dot vY130_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY130_56a :x.j ≤ 28
    · exact pair fY130_56al gY130_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY130_56ah gY130_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY130_56b :x.j ≤ 28
    · exact pair fY130_56bl gY130_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY130_56bh gY130_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY130_56:Packing rootY130_56 vY130_56:=
  ⟨checkY130_56 (Or.inl rfl),checkY130_56 (Or.inr (Or.inl rfl)),checkY130_56 (Or.inr (Or.inr rfl))⟩
def tY130_56:Pass86.Tag:=⟨rootY130_56,vY130_56,by decide,by decide,packY130_56⟩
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
def vY123_53:Shape:= ⟨596723600080359014400,3172385956039543756800,64293565755961497600⟩
def rootY123_53:Shape:= ⟨123,53,16⟩
def tY123_53al:Shape:= ⟨11460900703220025600,113620992876225388800,165155411694537840000⟩
theorem fY123_53al:Front rootY123_53 vY123_53 tY123_53al 90 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY123_53al:Back rootY123_53 tY123_53al 97 2 50:=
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
def tY123_53ah:Shape:= ⟨5730710763630451200,132657419859218380800,206235496484813030400⟩
theorem fY123_53ah:Front rootY123_53 vY123_53 tY123_53ah 90 27 51:=
  (Front.join 39
    (Front.join 33
    (Front.join 30
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY123_53ah:Back rootY123_53 tY123_53ah 122 2 26:=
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
def tY123_53bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY123_53bl:Front rootY123_53 vY123_53 tY123_53bl 122 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY123_53bl:Back rootY123_53 tY123_53bl 32 2 51:=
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
def tY123_53bh:Shape:= ⟨5730710763630451200,40357502572229683200,58110348258314649600⟩
theorem fY123_53bh:Front rootY123_53 vY123_53 tY123_53bh 122 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY123_53bh:Back rootY123_53 tY123_53bh 32 2 26:=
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
theorem checkY123_53 (ha:Ray a):PairCheck rootY123_53 vY123_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY123_53 123 53 z ≤ dot vY123_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY123_53a :x.j ≤ 26
    · exact pair fY123_53al gY123_53al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY123_53ah gY123_53ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY123_53b :x.j ≤ 26
    · exact pair fY123_53bl gY123_53bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY123_53bh gY123_53bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY123_53:Packing rootY123_53 vY123_53:=
  ⟨checkY123_53 (Or.inl rfl),checkY123_53 (Or.inr (Or.inl rfl)),checkY123_53 (Or.inr (Or.inr rfl))⟩
def tY123_53:Pass86.Tag:=⟨rootY123_53,vY123_53,by decide,by decide,packY123_53⟩
end
end Koala6979.Solve12.Packs
