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
def vY154_52:Shape:= ⟨573201118408555008000,3831875829795212236800,53450337009984307200⟩
def rootY154_52:Shape:= ⟨154,52,16⟩
def tY154_52all:Shape:= ⟨9312054722513675816,107439257543937803816,161108654014838937600⟩
theorem fY154_52all:Front rootY154_52 vY154_52 tY154_52all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52all:Back rootY154_52 tY154_52all 95 2 39:=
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
def tY154_52alh:Shape:= ⟨8595777129542272000,123130099817333939200,191193215661488332800⟩
theorem fY154_52alh:Front rootY154_52 vY154_52 tY154_52alh 90 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52alh:Back rootY154_52 tY154_52alh 113 2 37:=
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
def tY154_52ah:Shape:= ⟨5730710763630451200,161778691108601856000,251362338954787123200⟩
theorem fY154_52ah:Front rootY154_52 vY154_52 tY154_52ah 90 27 50:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY154_52ah:Back rootY154_52 tY154_52ah 149 2 25:=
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
def tY154_52bllllll:Shape:= ⟨10744616949412290560,79825871520909824000,114706257720584069120⟩
theorem fY154_52bllllll:Front rootY154_52 vY154_52 tY154_52bllllll 153 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52bllllll:Back rootY154_52 tY154_52bllllll 63 2 47:=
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
def tY154_52blllllh:Shape:= ⟨11460900703220025600,81242245837349779200,116447325757431772800⟩
theorem fY154_52blllllh:Front rootY154_52 vY154_52 tY154_52blllllh 153 3 3:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52blllllh:Back rootY154_52 tY154_52blllllh 63 2 48:=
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
def tY154_52bllllh:Shape:= ⟨11460900703220025600,81242245837349779200,116447325757431772800⟩
theorem fY154_52bllllh:Front rootY154_52 vY154_52 tY154_52bllllh 153 4 5:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52bllllh:Back rootY154_52 tY154_52bllllh 63 2 48:=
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
def tY154_52blllh:Shape:= ⟨10744616949412290560,79825871520909824000,114706257720584069120⟩
theorem fY154_52blllh:Front rootY154_52 vY154_52 tY154_52blllh 153 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52blllh:Back rootY154_52 tY154_52blllh 63 2 46:=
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
def tY154_52bllh:Shape:= ⟨10028334830112153600,78407109056162940343,112965228295580511086⟩
theorem fY154_52bllh:Front rootY154_52 vY154_52 tY154_52bllh 153 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52bllh:Back rootY154_52 tY154_52bllh 63 2 43:=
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
def tY154_52blh:Shape:= ⟨8595777129542272000,75560031533441459200,109483323892949977600⟩
theorem fY154_52blh:Front rootY154_52 vY154_52 tY154_52blh 153 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52blh:Back rootY154_52 tY154_52blh 63 2 37:=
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
def tY154_52bhl:Shape:= ⟨5730710763630451200,69794232038790643200,107624988865240012800⟩
theorem fY154_52bhl:Front rootY154_52 vY154_52 tY154_52bhl 153 27 38:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52bhl:Back rootY154_52 tY154_52bhl 63 2 25:=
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
def tY154_52bhhl:Shape:= ⟨2865873228782361600,69022049351306342400,107624988865240012800⟩
theorem fY154_52bhhl:Front rootY154_52 vY154_52 tY154_52bhhl 153 39 44:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52bhhl:Back rootY154_52 tY154_52bhhl 63 2 13:=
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
def tY154_52bhhhl:Shape:= ⟨1433969331251712000,69022049351306342400,107624988865240012800⟩
theorem fY154_52bhhhl:Front rootY154_52 vY154_52 tY154_52bhhhl 153 45 47:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52bhhhl:Back rootY154_52 tY154_52bhhhl 63 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY154_52bhhhhlla:Shape:= ⟨979771007352268800,69022049351306342400,107624988865240012800⟩
theorem fY154_52bhhhhlla:Front rootY154_52 vY154_52 tY154_52bhhhhlla 122 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52bhhhhlla:Back rootY154_52 tY154_52bhhhhlla 63 2 4:=
  (back (by unfold Three; decide +kernel))
def tY154_52bhhhhllb:Shape:= ⟨979771007352268800,34507950092777779200,54141323715641088000⟩
theorem fY154_52bhhhhllb:Front rootY154_52 vY154_52 tY154_52bhhhhllb 153 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52bhhhhllb:Back rootY154_52 tY154_52bhhhhllb 31 2 4:=
  (back (by unfold Three; decide +kernel))
def tY154_52bhhhhlh:Shape:= ⟨979771007352268800,69022049351306342400,107624988865240012800⟩
theorem fY154_52bhhhhlh:Front rootY154_52 vY154_52 tY154_52bhhhhlh 153 49 49:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52bhhhhlh:Back rootY154_52 tY154_52bhhhhlh 63 2 3:=
  (back (by unfold Three; decide +kernel))
def tY154_52bhhhhh:Shape:= ⟨979771007352268800,69022049351306342400,107624988865240012800⟩
theorem fY154_52bhhhhh:Front rootY154_52 vY154_52 tY154_52bhhhhh 153 50 50:=
  (front (by unfold Three; decide +kernel))
theorem gY154_52bhhhhh:Back rootY154_52 tY154_52bhhhhh 63 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY154_52 (ha:Ray a):PairCheck rootY154_52 vY154_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY154_52 154 52 z ≤ dot vY154_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 154 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY154_52a :x.j ≤ 26
    · by_cases hY154_52al :x.j ≤ 14
      · exact pair fY154_52all gY154_52all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY154_52alh gY154_52alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY154_52ah gY154_52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY154_52b :x.j ≤ 26
    · by_cases hY154_52bl :x.j ≤ 14
      · by_cases hY154_52bll :x.j ≤ 8
        · by_cases hY154_52blll :x.j ≤ 5
          · by_cases hY154_52bllll :x.j ≤ 3
            · by_cases hY154_52blllll :x.j ≤ 2
              · exact pair fY154_52bllllll gY154_52bllllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY154_52blllllh gY154_52blllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY154_52bllllh gY154_52bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY154_52blllh gY154_52blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY154_52bllh gY154_52bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY154_52blh gY154_52blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY154_52bh :x.j ≤ 38
      · exact pair fY154_52bhl gY154_52bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY154_52bhh :x.j ≤ 44
        · exact pair fY154_52bhhl gY154_52bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY154_52bhhh :x.j ≤ 47
          · exact pair fY154_52bhhhl gY154_52bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY154_52bhhhh :x.j ≤ 49
            · by_cases hY154_52bhhhhl :x.j ≤ 48
              · by_cases hY154_52bhhhhll :x.b ≤ 122
                · exact pair fY154_52bhhhhlla gY154_52bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY154_52bhhhhllb gY154_52bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY154_52bhhhhlh gY154_52bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY154_52bhhhhh gY154_52bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY154_52:Packing rootY154_52 vY154_52:=
  ⟨checkY154_52 (Or.inl rfl),checkY154_52 (Or.inr (Or.inl rfl)),checkY154_52 (Or.inr (Or.inr rfl))⟩
def tY154_52:Pass86.Tag:=⟨rootY154_52,vY154_52,by decide,by decide,packY154_52⟩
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
def vY153_55:Shape:= ⟨645546951002450534400,4060699218601851340800,52857541971752140800⟩
def rootY153_55:Shape:= ⟨153,55,17⟩
def tY153_55all:Shape:= ⟨9312054722513675816,106487574724813540431,159437289478913971200⟩
theorem fY153_55all:Front rootY153_55 vY153_55 tY153_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55all:Back rootY153_55 tY153_55all 94 2 39:=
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
def tY153_55alh:Shape:= ⟨9312054722513675816,125521231107298808124,192864580197413299200⟩
theorem fY153_55alh:Front rootY153_55 vY153_55 tY153_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55alh:Back rootY153_55 tY153_55alh 114 2 40:=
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
def tY153_55ahl:Shape:= ⟨6446967820480750934,144521641479337574400,224620506379987660800⟩
theorem fY153_55ahl:Front rootY153_55 vY153_55 tY153_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55ahl:Back rootY153_55 tY153_55ahl 133 2 27:=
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
def tY153_55ahh:Shape:= ⟨2865873228782361600,165014387914088908800,256376432562562022400⟩
theorem fY153_55ahh:Front rootY153_55 vY153_55 tY153_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY153_55ahh:Back rootY153_55 tY153_55ahh 152 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY153_55bllll:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fY153_55bllll:Front rootY153_55 vY153_55 tY153_55bllll 152 2 5:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55bllll:Back rootY153_55 tY153_55bllll 62 2 50:=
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
def tY153_55blllh:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fY153_55blllh:Front rootY153_55 vY153_55 tY153_55blllh 152 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55blllh:Back rootY153_55 tY153_55blllh 62 2 49:=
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
def tY153_55bllh:Shape:= ⟨10744616949412290560,78873738376271298560,113273666932919060480⟩
theorem fY153_55bllh:Front rootY153_55 vY153_55 tY153_55bllh 152 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55bllh:Back rootY153_55 tY153_55bllh 62 2 46:=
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
def tY153_55blh:Shape:= ⟨9312054722513675816,76033724512837112124,109791655544113482831⟩
theorem fY153_55blh:Front rootY153_55 vY153_55 tY153_55blh 152 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55blh:Back rootY153_55 tY153_55blh 62 2 40:=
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
def tY153_55bhl:Shape:= ⟨6446967820480750934,70299431043500373334,105953624329315046400⟩
theorem fY153_55bhl:Front rootY153_55 vY153_55 tY153_55bhl 152 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55bhl:Back rootY153_55 tY153_55bhl 62 2 27:=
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
def tY153_55bhhl:Shape:= ⟨2865873228782361600,67943483749477324800,105953624329315046400⟩
theorem fY153_55bhhl:Front rootY153_55 vY153_55 tY153_55bhhl 152 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55bhhl:Back rootY153_55 tY153_55bhhl 62 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY153_55bhhhl:Shape:= ⟨1433969331251712000,67943483749477324800,105953624329315046400⟩
theorem fY153_55bhhhl:Front rootY153_55 vY153_55 tY153_55bhhhl 152 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55bhhhl:Back rootY153_55 tY153_55bhhhl 62 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY153_55bhhhhlla:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fY153_55bhhhhlla:Front rootY153_55 vY153_55 tY153_55bhhhhlla 121 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55bhhhhlla:Back rootY153_55 tY153_55bhhhhlla 62 2 4:=
  (back (by unfold Three; decide +kernel))
def tY153_55bhhhhllb:Shape:= ⟨979771007352268800,34507950092777779200,54141323715641088000⟩
theorem fY153_55bhhhhllb:Front rootY153_55 vY153_55 tY153_55bhhhhllb 152 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55bhhhhllb:Back rootY153_55 tY153_55bhhhhllb 31 2 4:=
  (back (by unfold Three; decide +kernel))
def tY153_55bhhhhlh:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fY153_55bhhhhlh:Front rootY153_55 vY153_55 tY153_55bhhhhlh 152 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55bhhhhlh:Back rootY153_55 tY153_55bhhhhlh 62 2 3:=
  (back (by unfold Three; decide +kernel))
def tY153_55bhhhhh:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fY153_55bhhhhh:Front rootY153_55 vY153_55 tY153_55bhhhhh 152 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY153_55bhhhhh:Back rootY153_55 tY153_55bhhhhh 62 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY153_55 (ha:Ray a):PairCheck rootY153_55 vY153_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY153_55 153 55 z ≤ dot vY153_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY153_55a :x.j ≤ 27
    · by_cases hY153_55al :x.j ≤ 14
      · exact pair fY153_55all gY153_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY153_55alh gY153_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY153_55ah :x.j ≤ 40
      · exact pair fY153_55ahl gY153_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY153_55ahh gY153_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY153_55b :x.j ≤ 27
    · by_cases hY153_55bl :x.j ≤ 14
      · by_cases hY153_55bll :x.j ≤ 8
        · by_cases hY153_55blll :x.j ≤ 5
          · exact pair fY153_55bllll gY153_55bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY153_55blllh gY153_55blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY153_55bllh gY153_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY153_55blh gY153_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY153_55bh :x.j ≤ 40
      · exact pair fY153_55bhl gY153_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY153_55bhh :x.j ≤ 47
        · exact pair fY153_55bhhl gY153_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY153_55bhhh :x.j ≤ 50
          · exact pair fY153_55bhhhl gY153_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY153_55bhhhh :x.j ≤ 52
            · by_cases hY153_55bhhhhl :x.j ≤ 51
              · by_cases hY153_55bhhhhll :x.b ≤ 121
                · exact pair fY153_55bhhhhlla gY153_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY153_55bhhhhllb gY153_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY153_55bhhhhlh gY153_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY153_55bhhhhh gY153_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY153_55:Packing rootY153_55 vY153_55:=
  ⟨checkY153_55 (Or.inl rfl),checkY153_55 (Or.inr (Or.inl rfl)),checkY153_55 (Or.inr (Or.inr rfl))⟩
def tY153_55:Pass86.Tag:=⟨rootY153_55,vY153_55,by decide,by decide,packY153_55⟩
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
def vY134_60:Shape:= ⟨775410476692817203200,3955341990112619673600,91488065113329868800⟩
def rootY134_60:Shape:= ⟨134,60,18⟩
def tY134_60al:Shape:= ⟨12893472024686557867,127889987999013085867,185828725114789649067⟩
theorem fY134_60al:Front rootY134_60 vY134_60 tY134_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY134_60al:Back rootY134_60 tY134_60al 109 2 54:=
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
def tY134_60ah:Shape:= ⟨6446967820480750934,144521641479337574400,224620506379987660800⟩
theorem fY134_60ah:Front rootY134_60 vY134_60 tY134_60ah 90 31 58:=
  (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY134_60ah:Back rootY134_60 tY134_60ah 133 2 29:=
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
def tY134_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY134_60b:Front rootY134_60 vY134_60 tY134_60b 133 2 58:=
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
theorem gY134_60b:Back rootY134_60 tY134_60b 43 2 58:=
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
theorem checkY134_60 (ha:Ray a):PairCheck rootY134_60 vY134_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY134_60 134 60 z ≤ dot vY134_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY134_60a :x.j ≤ 30
    · exact pair fY134_60al gY134_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY134_60ah gY134_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY134_60b gY134_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY134_60:Packing rootY134_60 vY134_60:=
  ⟨checkY134_60 (Or.inl rfl),checkY134_60 (Or.inr (Or.inl rfl)),checkY134_60 (Or.inr (Or.inr rfl))⟩
def tY134_60:Pass86.Tag:=⟨rootY134_60,vY134_60,by decide,by decide,packY134_60⟩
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
def vY126_58:Shape:= ⟨722190554768511590400,3608408050322931302400,44558411436501811200⟩
def rootY126_58:Shape:= ⟨126,58,18⟩
def tY126_58al:Shape:= ⟨12177185803092841412,120755753891749532612,175492055230901281130⟩
theorem fY126_58al:Front rootY126_58 vY126_58 tY126_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY126_58al:Back rootY126_58 tY126_58al 103 2 53:=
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
def tY126_58ah:Shape:= ⟨6446967820480750934,135893116664705433600,211249590092587929600⟩
theorem fY126_58ah:Front rootY126_58 vY126_58 tY126_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY126_58ah:Back rootY126_58 tY126_58ah 125 2 28:=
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
def tY126_58bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY126_58bll:Front rootY126_58 vY126_58 tY126_58bll 125 2 15:=
  (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY126_58bll:Back rootY126_58 tY126_58bll 35 2 51:=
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
    (back (by unfold Three; decide +kernel))
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY126_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY126_58blh:Front rootY126_58 vY126_58 tY126_58blh 125 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY126_58blh:Back rootY126_58 tY126_58blh 35 2 42:=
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
def tY126_58bh:Shape:= ⟨6446967820480750934,44644524223428846934,64148561355513941334⟩
theorem fY126_58bh:Front rootY126_58 vY126_58 tY126_58bh 125 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY126_58bh:Back rootY126_58 tY126_58bh 35 2 28:=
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
theorem checkY126_58 (ha:Ray a):PairCheck rootY126_58 vY126_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY126_58 126 58 z ≤ dot vY126_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY126_58a :x.j ≤ 29
    · exact pair fY126_58al gY126_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY126_58ah gY126_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY126_58b :x.j ≤ 29
    · by_cases hY126_58bl :x.j ≤ 15
      · exact pair fY126_58bll gY126_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY126_58blh gY126_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY126_58bh gY126_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY126_58:Packing rootY126_58 vY126_58:=
  ⟨checkY126_58 (Or.inl rfl),checkY126_58 (Or.inr (Or.inl rfl)),checkY126_58 (Or.inr (Or.inr rfl))⟩
def tY126_58:Pass86.Tag:=⟨rootY126_58,vY126_58,by decide,by decide,packY126_58⟩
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
def vY141_56:Shape:= ⟨670502023064976384000,3835440781768544716800,71011912314884659200⟩
def rootY141_56:Shape:= ⟨141,56,17⟩
def tY141_56al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fY141_56al:Front rootY141_56 vY141_56 tY141_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY141_56al:Back rootY141_56 tY141_56al 109 2 52:=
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
def tY141_56ah:Shape:= ⟨6446967820480750934,152071600692140697600,236320058131462425600⟩
theorem fY141_56ah:Front rootY141_56 vY141_56 tY141_56ah 90 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY141_56ah:Back rootY141_56 tY141_56ah 140 2 27:=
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
def tY141_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY141_56bl:Front rootY141_56 vY141_56 tY141_56bl 140 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY141_56bl:Back rootY141_56 tY141_56bl 50 2 54:=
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
def tY141_56bh:Shape:= ⟨6446967820480750934,58897250234579694934,85897249898215449600⟩
theorem fY141_56bh:Front rootY141_56 vY141_56 tY141_56bh 140 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY141_56bh:Back rootY141_56 tY141_56bh 50 2 27:=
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
theorem checkY141_56 (ha:Ray a):PairCheck rootY141_56 vY141_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY141_56 141 56 z ≤ dot vY141_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY141_56a :x.j ≤ 28
    · exact pair fY141_56al gY141_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY141_56ah gY141_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY141_56b :x.j ≤ 28
    · exact pair fY141_56bl gY141_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY141_56bh gY141_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY141_56:Packing rootY141_56 vY141_56:=
  ⟨checkY141_56 (Or.inl rfl),checkY141_56 (Or.inr (Or.inl rfl)),checkY141_56 (Or.inr (Or.inr rfl))⟩
def tY141_56:Pass86.Tag:=⟨rootY141_56,vY141_56,by decide,by decide,packY141_56⟩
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
def vY126_57:Shape:= ⟨695901692145312460800,3521979218213353728000,88030091757441024000⟩
def rootY126_57:Shape:= ⟨126,57,17⟩
def tY126_57al:Shape:= ⟨12177185803092841412,119803276380541277365,174059464489935468424⟩
theorem fY126_57al:Front rootY126_57 vY126_57 tY126_57al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY126_57al:Back rootY126_57 tY126_57al 102 2 52:=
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
def tY126_57ah:Shape:= ⟨6446967820480750934,135893116664705433600,211249590092587929600⟩
theorem fY126_57ah:Front rootY126_57 vY126_57 tY126_57ah 90 29 55:=
  (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY126_57ah:Back rootY126_57 tY126_57ah 125 2 28:=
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
def tY126_57b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY126_57b:Front rootY126_57 vY126_57 tY126_57b 125 2 55:=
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
theorem gY126_57b:Back rootY126_57 tY126_57b 35 2 55:=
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
    (Back.join 42
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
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
theorem checkY126_57 (ha:Ray a):PairCheck rootY126_57 vY126_57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY126_57 126 57 z ≤ dot vY126_57 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY126_57a :x.j ≤ 28
    · exact pair fY126_57al gY126_57al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY126_57ah gY126_57ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY126_57b gY126_57b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY126_57:Packing rootY126_57 vY126_57:=
  ⟨checkY126_57 (Or.inl rfl),checkY126_57 (Or.inr (Or.inl rfl)),checkY126_57 (Or.inr (Or.inr rfl))⟩
def tY126_57:Pass86.Tag:=⟨rootY126_57,vY126_57,by decide,by decide,packY126_57⟩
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
def vY153_54:Shape:= ⟨620690678769973248000,3960216180762606028800,101861985180996403200⟩
def rootY153_54:Shape:= ⟨153,54,16⟩
def tY153_54al:Shape:= ⟨11460900703220025600,129810366395663193600,192864580197413299200⟩
theorem fY153_54al:Front rootY153_54 vY153_54 tY153_54al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY153_54al:Back rootY153_54 tY153_54al 114 2 51:=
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
def tY153_54ah:Shape:= ⟨5730710763630451200,163935822312259891200,254705068026637056000⟩
theorem fY153_54ah:Front rootY153_54 vY153_54 tY153_54ah 90 28 52:=
  (Front.join 40
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY153_54ah:Back rootY153_54 tY153_54ah 151 2 26:=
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
def tY153_54b:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fY153_54b:Front rootY153_54 vY153_54 tY153_54b 152 2 52:=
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
theorem gY153_54b:Back rootY153_54 tY153_54b 62 2 52:=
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
theorem checkY153_54 (ha:Ray a):PairCheck rootY153_54 vY153_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY153_54 153 54 z ≤ dot vY153_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY153_54a :x.j ≤ 27
    · exact pair fY153_54al gY153_54al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY153_54ah gY153_54ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY153_54b gY153_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY153_54:Packing rootY153_54 vY153_54:=
  ⟨checkY153_54 (Or.inl rfl),checkY153_54 (Or.inr (Or.inl rfl)),checkY153_54 (Or.inr (Or.inr rfl))⟩
def tY153_54:Pass86.Tag:=⟨rootY153_54,vY153_54,by decide,by decide,packY153_54⟩
end
end Koala6979.Solve12.Packs
