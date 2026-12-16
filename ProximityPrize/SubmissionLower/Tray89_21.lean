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
def vY155_53:Shape:= ⟨596723600080359014400,3932218921822235596800,76939865160993331200⟩
def rootY155_53:Shape:= ⟨155,53,16⟩
def tY155_53al:Shape:= ⟨11460900703220025600,128858050306284499200,191193215661488332800⟩
theorem fY155_53al:Front rootY155_53 vY155_53 tY155_53al 90 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY155_53al:Back rootY155_53 tY155_53al 113 2 50:=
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
def tY155_53ah:Shape:= ⟨5730710763630451200,163935822312259891200,254705068026637056000⟩
theorem fY155_53ah:Front rootY155_53 vY155_53 tY155_53ah 90 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY155_53ah:Back rootY155_53 tY155_53ah 151 2 26:=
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
def tY155_53bl:Shape:= ⟨11460900703220025600,82194561926728473600,117879916520287833600⟩
theorem fY155_53bl:Front rootY155_53 vY155_53 tY155_53bl 154 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY155_53bl:Back rootY155_53 tY155_53bl 64 2 51:=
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
def tY155_53bh:Shape:= ⟨5730710763630451200,70743803957066803200,109296353401164979200⟩
theorem fY155_53bh:Front rootY155_53 vY155_53 tY155_53bh 154 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY155_53bh:Back rootY155_53 tY155_53bh 64 2 26:=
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
theorem checkY155_53 (ha:Ray a):PairCheck rootY155_53 vY155_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY155_53 155 53 z ≤ dot vY155_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 155 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY155_53a :x.j ≤ 26
    · exact pair fY155_53al gY155_53al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY155_53ah gY155_53ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY155_53b :x.j ≤ 26
    · exact pair fY155_53bl gY155_53bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY155_53bh gY155_53bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY155_53:Packing rootY155_53 vY155_53:=
  ⟨checkY155_53 (Or.inl rfl),checkY155_53 (Or.inr (Or.inl rfl)),checkY155_53 (Or.inr (Or.inr rfl))⟩
def tY155_53:Pass86.Tag:=⟨rootY155_53,vY155_53,by decide,by decide,packY155_53⟩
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
def vY149_58:Shape:= ⟨722190554768511590400,4210211421042810624000,51375554376171724800⟩
def rootY149_58:Shape:= ⟨149,58,18⟩
def tY149_58al:Shape:= ⟨12177185803092841412,132185484026248595577,194535944733338265600⟩
theorem fY149_58al:Front rootY149_58 vY149_58 tY149_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY149_58al:Back rootY149_58 tY149_58al 115 2 53:=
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
def tY149_58ah:Shape:= ⟨6446967820480750934,160700125506772838400,249690974418862156800⟩
theorem fY149_58ah:Front rootY149_58 vY149_58 tY149_58ah 90 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY149_58ah:Back rootY149_58 tY149_58ah 148 2 28:=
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
def tY149_58blll:Shape:= ⟨12177185803092841412,77894265887378046495,111025471887439709365⟩
theorem fY149_58blll:Front rootY149_58 vY149_58 tY149_58blll 148 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY149_58blll:Back rootY149_58 tY149_58blll 58 2 51:=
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
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY149_58bllh:Shape:= ⟨11460900703220025600,76480665390456307200,109284371943151468800⟩
theorem fY149_58bllh:Front rootY149_58 vY149_58 tY149_58bllh 148 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY149_58bllh:Back rootY149_58 tY149_58bllh 58 2 49:=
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
def tY149_58blh:Shape:= ⟨10028334830112153600,73647488731485564343,105802274215490051658⟩
theorem fY149_58blh:Front rootY149_58 vY149_58 tY149_58blh 148 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY149_58blh:Back rootY149_58 tY149_58blh 58 2 42:=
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
def tY149_58bhl:Shape:= ⟨6446967820480750934,66498704107193480534,99268166185615180800⟩
theorem fY149_58bhl:Front rootY149_58 vY149_58 tY149_58bhl 148 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY149_58bhl:Back rootY149_58 tY149_58bhl 58 2 28:=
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
def tY149_58bhhl:Shape:= ⟨2865873228782361600,63629221342161254400,99268166185615180800⟩
theorem fY149_58bhhl:Front rootY149_58 vY149_58 tY149_58bhhl 148 44 50:=
  (front (by unfold Three; decide +kernel))
theorem gY149_58bhhl:Back rootY149_58 tY149_58bhhl 58 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY149_58bhhhl:Shape:= ⟨1433969331251712000,63629221342161254400,99268166185615180800⟩
theorem fY149_58bhhhl:Front rootY149_58 vY149_58 tY149_58bhhhl 148 51 53:=
  (front (by unfold Three; decide +kernel))
theorem gY149_58bhhhl:Back rootY149_58 tY149_58bhhhl 58 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY149_58bhhhhlla:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fY149_58bhhhhlla:Front rootY149_58 vY149_58 tY149_58bhhhhlla 119 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY149_58bhhhhlla:Back rootY149_58 tY149_58bhhhhlla 58 2 4:=
  (back (by unfold Three; decide +kernel))
def tY149_58bhhhhllb:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fY149_58bhhhhllb:Front rootY149_58 vY149_58 tY149_58bhhhhllb 148 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY149_58bhhhhllb:Back rootY149_58 tY149_58bhhhhllb 29 2 4:=
  (back (by unfold Three; decide +kernel))
def tY149_58bhhhhlh:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fY149_58bhhhhlh:Front rootY149_58 vY149_58 tY149_58bhhhhlh 148 55 55:=
  (front (by unfold Three; decide +kernel))
theorem gY149_58bhhhhlh:Back rootY149_58 tY149_58bhhhhlh 58 2 3:=
  (back (by unfold Three; decide +kernel))
def tY149_58bhhhhh:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fY149_58bhhhhh:Front rootY149_58 vY149_58 tY149_58bhhhhh 148 56 56:=
  (front (by unfold Three; decide +kernel))
theorem gY149_58bhhhhh:Back rootY149_58 tY149_58bhhhhh 58 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY149_58 (ha:Ray a):PairCheck rootY149_58 vY149_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY149_58 149 58 z ≤ dot vY149_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY149_58a :x.j ≤ 29
    · exact pair fY149_58al gY149_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY149_58ah gY149_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY149_58b :x.j ≤ 29
    · by_cases hY149_58bl :x.j ≤ 15
      · by_cases hY149_58bll :x.j ≤ 8
        · exact pair fY149_58blll gY149_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY149_58bllh gY149_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY149_58blh gY149_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY149_58bh :x.j ≤ 43
      · exact pair fY149_58bhl gY149_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY149_58bhh :x.j ≤ 50
        · exact pair fY149_58bhhl gY149_58bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY149_58bhhh :x.j ≤ 53
          · exact pair fY149_58bhhhl gY149_58bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY149_58bhhhh :x.j ≤ 55
            · by_cases hY149_58bhhhhl :x.j ≤ 54
              · by_cases hY149_58bhhhhll :x.b ≤ 119
                · exact pair fY149_58bhhhhlla gY149_58bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY149_58bhhhhllb gY149_58bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY149_58bhhhhlh gY149_58bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY149_58bhhhhh gY149_58bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY149_58:Packing rootY149_58 vY149_58:=
  ⟨checkY149_58 (Or.inl rfl),checkY149_58 (Or.inr (Or.inl rfl)),checkY149_58 (Or.inr (Or.inr rfl))⟩
def tY149_58:Pass86.Tag:=⟨rootY149_58,vY149_58,by decide,by decide,packY149_58⟩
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
def vY123_62:Shape:= ⟨830952182550707712000,3808122681115649433600,63107975186739763200⟩
def rootY123_62:Shape:= ⟨123,62,19⟩
def tY123_62al:Shape:= ⟨12893472024686557867,124079504009897181867,180098362228758391467⟩
theorem fY123_62al:Front rootY123_62 vY123_62 tY123_62al 90 2 31:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 24
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY123_62al:Back rootY123_62 tY123_62al 105 2 54:=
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
def tY123_62ah:Shape:= ⟨7163232505033175040,132657419859218380800,206235496484813030400⟩
theorem fY123_62ah:Front rootY123_62 vY123_62 tY123_62ah 90 32 60:=
  (Front.join 46
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (Front.join 57
    (Front.join 55
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY123_62ah:Back rootY123_62 tY123_62ah 122 2 30:=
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
def tY123_62bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fY123_62bl:Front rootY123_62 vY123_62 tY123_62bl 122 2 31:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY123_62bl:Back rootY123_62 tY123_62bl 32 2 60:=
  (Back.join 31
    (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 46
    (Back.join 39
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (Back.join 57
    (Back.join 55
    (back (by unfold Three; decide +kernel))
    (Back.join 56
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY123_62bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY123_62bh:Front rootY123_62 vY123_62 tY123_62bh 122 32 60:=
  (Front.join 46
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (Front.join 57
    (Front.join 55
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY123_62bh:Back rootY123_62 tY123_62bh 32 2 30:=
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
theorem checkY123_62 (ha:Ray a):PairCheck rootY123_62 vY123_62 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY123_62 123 62 z ≤ dot vY123_62 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY123_62a :x.j ≤ 31
    · exact pair fY123_62al gY123_62al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY123_62ah gY123_62ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY123_62b :x.j ≤ 31
    · exact pair fY123_62bl gY123_62bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY123_62bh gY123_62bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY123_62:Packing rootY123_62 vY123_62:=
  ⟨checkY123_62 (Or.inl rfl),checkY123_62 (Or.inr (Or.inl rfl)),checkY123_62 (Or.inr (Or.inr rfl))⟩
def tY123_62:Pass86.Tag:=⟨rootY123_62,vY123_62,by decide,by decide,packY123_62⟩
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
def vY139_55:Shape:= ⟨645546951002450534400,3714440388851161036800,48707976704126976000⟩
def rootY139_55:Shape:= ⟨139,55,17⟩
def tY139_55all:Shape:= ⟨9312054722513675816,99825794990943696739,147737737727439206400⟩
theorem fY139_55all:Front rootY139_55 vY139_55 tY139_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY139_55all:Back rootY139_55 tY139_55all 87 2 39:=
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
def tY139_55alh:Shape:= ⟨9312054722513675816,118859451373428964431,181165028445938534400⟩
theorem fY139_55alh:Front rootY139_55 vY139_55 tY139_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY139_55alh:Back rootY139_55 tY139_55alh 107 2 40:=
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
def tY139_55ahl:Shape:= ⟨6446967820480750934,136971682266534451200,212920954628512896000⟩
theorem fY139_55ahl:Front rootY139_55 vY139_55 tY139_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY139_55ahl:Back rootY139_55 tY139_55ahl 126 2 27:=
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
def tY139_55ahh:Shape:= ⟨2865873228782361600,149914469488482662400,232977329059612492800⟩
theorem fY139_55ahh:Front rootY139_55 vY139_55 tY139_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY139_55ahh:Back rootY139_55 tY139_55ahh 138 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY139_55blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY139_55blll:Front rootY139_55 vY139_55 tY139_55blll 138 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY139_55blll:Back rootY139_55 tY139_55blll 48 2 48:=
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
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 46
    (back (by unfold Three; decide +kernel))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY139_55bllh:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY139_55bllh:Front rootY139_55 vY139_55 tY139_55bllh 138 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY139_55bllh:Back rootY139_55 tY139_55bllh 48 2 46:=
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
def tY139_55blh:Shape:= ⟨9312054722513675816,62710165045097424739,89735383661848851693⟩
theorem fY139_55blh:Front rootY139_55 vY139_55 tY139_55blh 138 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY139_55blh:Back rootY139_55 tY139_55blh 48 2 40:=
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
def tY139_55bhl:Shape:= ⟨6446967820480750934,56996886766426248534,82772245035333154134⟩
theorem fY139_55bhl:Front rootY139_55 vY139_55 tY139_55bhl 138 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY139_55bhl:Back rootY139_55 tY139_55bhl 48 2 27:=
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
def tY139_55bhh:Shape:= ⟨2865873228782361600,52843565323871078400,82554520826365516800⟩
theorem fY139_55bhh:Front rootY139_55 vY139_55 tY139_55bhh 138 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY139_55bhh:Back rootY139_55 tY139_55bhh 48 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY139_55 (ha:Ray a):PairCheck rootY139_55 vY139_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY139_55 139 55 z ≤ dot vY139_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY139_55a :x.j ≤ 27
    · by_cases hY139_55al :x.j ≤ 14
      · exact pair fY139_55all gY139_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY139_55alh gY139_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY139_55ah :x.j ≤ 40
      · exact pair fY139_55ahl gY139_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY139_55ahh gY139_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY139_55b :x.j ≤ 27
    · by_cases hY139_55bl :x.j ≤ 14
      · by_cases hY139_55bll :x.j ≤ 8
        · exact pair fY139_55blll gY139_55blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY139_55bllh gY139_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY139_55blh gY139_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY139_55bh :x.j ≤ 40
      · exact pair fY139_55bhl gY139_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY139_55bhh gY139_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY139_55:Packing rootY139_55 vY139_55:=
  ⟨checkY139_55 (Or.inl rfl),checkY139_55 (Or.inr (Or.inl rfl)),checkY139_55 (Or.inr (Or.inr rfl))⟩
def tY139_55:Pass86.Tag:=⟨rootY139_55,vY139_55,by decide,by decide,packY139_55⟩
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
def vY116_52:Shape:= ⟨573201118408555008000,2946468869605054310400,42187231283573145600⟩
def rootY116_52:Shape:= ⟨116,52,16⟩
def tY116_52all:Shape:= ⟨9312054722513675816,89357283980576799508,129847927426378113970⟩
theorem fY116_52all:Front rootY116_52 vY116_52 tY116_52all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY116_52all:Back rootY116_52 tY116_52all 76 2 39:=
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
def tY116_52alh:Shape:= ⟨8595777129542272000,105053473869454796800,159437289478913971200⟩
theorem fY116_52alh:Front rootY116_52 vY116_52 tY116_52alh 90 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY116_52alh:Back rootY116_52 tY116_52alh 94 2 37:=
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
def tY116_52ah:Shape:= ⟨5730710763630451200,125107460646415257600,194535944733338265600⟩
theorem fY116_52ah:Front rootY116_52 vY116_52 tY116_52ah 90 27 50:=
  (Front.join 38
    (Front.join 32
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY116_52ah:Back rootY116_52 tY116_52ah 115 2 25:=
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
def tY116_52bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY116_52bll:Front rootY116_52 vY116_52 tY116_52bll 115 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY116_52bll:Back rootY116_52 tY116_52bll 25 2 47:=
  (Back.join 24
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 36
    (Back.join 30
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 39
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY116_52blh:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fY116_52blh:Front rootY116_52 vY116_52 tY116_52blh 115 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY116_52blh:Back rootY116_52 tY116_52blh 25 2 37:=
  (Back.join 19
    (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 28
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 33
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY116_52bh:Shape:= ⟨5730710763630451200,35912903019371289600,51405027063760742400⟩
theorem fY116_52bh:Front rootY116_52 vY116_52 tY116_52bh 115 27 50:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY116_52bh:Back rootY116_52 tY116_52bh 25 2 25:=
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
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
theorem checkY116_52 (ha:Ray a):PairCheck rootY116_52 vY116_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY116_52 116 52 z ≤ dot vY116_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 116 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY116_52a :x.j ≤ 26
    · by_cases hY116_52al :x.j ≤ 14
      · exact pair fY116_52all gY116_52all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY116_52alh gY116_52alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY116_52ah gY116_52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY116_52b :x.j ≤ 26
    · by_cases hY116_52bl :x.j ≤ 14
      · exact pair fY116_52bll gY116_52bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY116_52blh gY116_52blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY116_52bh gY116_52bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY116_52:Packing rootY116_52 vY116_52:=
  ⟨checkY116_52 (Or.inl rfl),checkY116_52 (Or.inr (Or.inl rfl)),checkY116_52 (Or.inr (Or.inr rfl))⟩
def tY116_52:Pass86.Tag:=⟨rootY116_52,vY116_52,by decide,by decide,packY116_52⟩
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
def vY137_54:Shape:= ⟨620690678769973248000,3573186145586296473600,93958046081821900800⟩
def rootY137_54:Shape:= ⟨137,54,16⟩
def tY137_54al:Shape:= ⟨11460900703220025600,122191837680633638400,179493663910013568000⟩
theorem fY137_54al:Front rootY137_54 vY137_54 tY137_54al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY137_54al:Back rootY137_54 tY137_54al 106 2 51:=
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
def tY137_54ah:Shape:= ⟨5730710763630451200,147757338284824627200,229634599987762560000⟩
theorem fY137_54ah:Front rootY137_54 vY137_54 tY137_54ah 90 28 52:=
  (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY137_54ah:Back rootY137_54 tY137_54ah 136 2 26:=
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
def tY137_54b:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY137_54b:Front rootY137_54 vY137_54 tY137_54b 136 2 52:=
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
theorem gY137_54b:Back rootY137_54 tY137_54b 46 2 52:=
  (Back.join 27
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 18
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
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
theorem checkY137_54 (ha:Ray a):PairCheck rootY137_54 vY137_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY137_54 137 54 z ≤ dot vY137_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY137_54a :x.j ≤ 27
    · exact pair fY137_54al gY137_54al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY137_54ah gY137_54ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY137_54b gY137_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY137_54:Packing rootY137_54 vY137_54:=
  ⟨checkY137_54 (Or.inl rfl),checkY137_54 (Or.inr (Or.inl rfl)),checkY137_54 (Or.inr (Or.inr rfl))⟩
def tY137_54:Pass86.Tag:=⟨rootY137_54,vY137_54,by decide,by decide,packY137_54⟩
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
def vY124_58:Shape:= ⟨722190554768511590400,3556077322434246144000,43965616398269644800⟩
def rootY124_58:Shape:= ⟨124,58,18⟩
def tY124_58al:Shape:= ⟨12177185803092841412,119803276380541277365,174059464489935468424⟩
theorem fY124_58al:Front rootY124_58 vY124_58 tY124_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY124_58al:Back rootY124_58 tY124_58al 102 2 53:=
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
def tY124_58ah:Shape:= ⟨6446967820480750934,133735985461047398400,207906861020737996800⟩
theorem fY124_58ah:Front rootY124_58 vY124_58 tY124_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY124_58ah:Back rootY124_58 tY124_58ah 123 2 28:=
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
def tY124_58bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY124_58bll:Front rootY124_58 vY124_58 tY124_58bll 123 2 15:=
  (front (by unfold Three; decide +kernel))
theorem gY124_58bll:Back rootY124_58 tY124_58bll 33 2 50:=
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
def tY124_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY124_58blh:Front rootY124_58 vY124_58 tY124_58blh 123 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY124_58blh:Back rootY124_58 tY124_58blh 33 2 42:=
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
def tY124_58bh:Shape:= ⟨6446967820480750934,42744160755275400534,61283379250926370134⟩
theorem fY124_58bh:Front rootY124_58 vY124_58 tY124_58bh 123 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY124_58bh:Back rootY124_58 tY124_58bh 33 2 28:=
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
theorem checkY124_58 (ha:Ray a):PairCheck rootY124_58 vY124_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY124_58 124 58 z ≤ dot vY124_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY124_58a :x.j ≤ 29
    · exact pair fY124_58al gY124_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY124_58ah gY124_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY124_58b :x.j ≤ 29
    · by_cases hY124_58bl :x.j ≤ 15
      · exact pair fY124_58bll gY124_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY124_58blh gY124_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY124_58bh gY124_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY124_58:Packing rootY124_58 vY124_58:=
  ⟨checkY124_58 (Or.inl rfl),checkY124_58 (Or.inr (Or.inl rfl)),checkY124_58 (Or.inr (Or.inr rfl))⟩
def tY124_58:Pass86.Tag:=⟨rootY124_58,vY124_58,by decide,by decide,packY124_58⟩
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
def vY125_58:Shape:= ⟨722190554768511590400,3582242686378588723200,44262013917385728000⟩
def rootY125_58:Shape:= ⟨125,58,18⟩
def tY125_58al:Shape:= ⟨12177185803092841412,120755753891749532612,175492055230901281130⟩
theorem fY125_58al:Front rootY125_58 vY125_58 tY125_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY125_58al:Back rootY125_58 tY125_58al 103 2 53:=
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
def tY125_58ah:Shape:= ⟨6446967820480750934,134814551062876416000,209578225556662963200⟩
theorem fY125_58ah:Front rootY125_58 vY125_58 tY125_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY125_58ah:Back rootY125_58 tY125_58ah 124 2 28:=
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
def tY125_58bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY125_58bll:Front rootY125_58 vY125_58 tY125_58bll 124 2 15:=
  (front (by unfold Three; decide +kernel))
theorem gY125_58bll:Back rootY125_58 tY125_58bll 34 2 50:=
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
def tY125_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY125_58blh:Front rootY125_58 vY125_58 tY125_58blh 124 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY125_58blh:Back rootY125_58 tY125_58blh 34 2 42:=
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
def tY125_58bh:Shape:= ⟨6446967820480750934,43694342489352123734,62715970303220155734⟩
theorem fY125_58bh:Front rootY125_58 vY125_58 tY125_58bh 124 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY125_58bh:Back rootY125_58 tY125_58bh 34 2 28:=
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
theorem checkY125_58 (ha:Ray a):PairCheck rootY125_58 vY125_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY125_58 125 58 z ≤ dot vY125_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY125_58a :x.j ≤ 29
    · exact pair fY125_58al gY125_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY125_58ah gY125_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY125_58b :x.j ≤ 29
    · by_cases hY125_58bl :x.j ≤ 15
      · exact pair fY125_58bll gY125_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY125_58blh gY125_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY125_58bh gY125_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY125_58:Packing rootY125_58 vY125_58:=
  ⟨checkY125_58 (Or.inl rfl),checkY125_58 (Or.inr (Or.inl rfl)),checkY125_58 (Or.inr (Or.inr rfl))⟩
def tY125_58:Pass86.Tag:=⟨rootY125_58,vY125_58,by decide,by decide,packY125_58⟩
end
end Koala6979.Solve12.Packs
