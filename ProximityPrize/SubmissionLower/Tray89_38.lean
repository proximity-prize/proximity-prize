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
def vY154_57:Shape:= ⟨695901692145312460800,4239394310712107059200,101861985180996403200⟩
def rootY154_57:Shape:= ⟨154,57,17⟩
def tY154_57al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fY154_57al:Front rootY154_57 vY154_57 tY154_57al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY154_57al:Back rootY154_57 tY154_57al 116 2 52:=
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
def tY154_57ah:Shape:= ⟨6446967820480750934,166092953515917926400,258047797098486988800⟩
theorem fY154_57ah:Front rootY154_57 vY154_57 tY154_57ah 90 29 55:=
  (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY154_57ah:Back rootY154_57 tY154_57ah 153 2 28:=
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
def tY154_57b:Shape:= ⟨12177185803092841412,82656653443419322730,118188425592268772895⟩
theorem fY154_57b:Front rootY154_57 vY154_57 tY154_57b 153 2 55:=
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
theorem gY154_57b:Back rootY154_57 tY154_57b 63 2 55:=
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
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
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
theorem checkY154_57 (ha:Ray a):PairCheck rootY154_57 vY154_57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY154_57 154 57 z ≤ dot vY154_57 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 154 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY154_57a :x.j ≤ 28
    · exact pair fY154_57al gY154_57al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY154_57ah gY154_57ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY154_57b gY154_57b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY154_57:Packing rootY154_57 vY154_57:=
  ⟨checkY154_57 (Or.inl rfl),checkY154_57 (Or.inr (Or.inl rfl)),checkY154_57 (Or.inr (Or.inr rfl))⟩
def tY154_57:Pass86.Tag:=⟨rootY154_57,vY154_57,by decide,by decide,packY154_57⟩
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
def vY155_55:Shape:= ⟨645546951002450534400,4110164765709092812800,53450337009984307200⟩
def rootY155_55:Shape:= ⟨155,55,17⟩
def tY155_55all:Shape:= ⟨9312054722513675816,107439257543937803816,161108654014838937600⟩
theorem fY155_55all:Front rootY155_55 vY155_55 tY155_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55all:Back rootY155_55 tY155_55all 95 2 39:=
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
def tY155_55alh:Shape:= ⟨9312054722513675816,126472913926423071508,194535944733338265600⟩
theorem fY155_55alh:Front rootY155_55 vY155_55 tY155_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55alh:Back rootY155_55 tY155_55alh 115 2 40:=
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
def tY155_55ahl:Shape:= ⟨6446967820480750934,145600207081166592000,226291870915912627200⟩
theorem fY155_55ahl:Front rootY155_55 vY155_55 tY155_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55ahl:Back rootY155_55 tY155_55ahl 134 2 27:=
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
def tY155_55ahh:Shape:= ⟨2865873228782361600,167171519117746944000,259719161634411955200⟩
theorem fY155_55ahh:Front rootY155_55 vY155_55 tY155_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY155_55ahh:Back rootY155_55 tY155_55ahh 154 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY155_55bllll:Shape:= ⟨11460900703220025600,82194561926728473600,117879916520287833600⟩
theorem fY155_55bllll:Front rootY155_55 vY155_55 tY155_55bllll 154 2 5:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55bllll:Back rootY155_55 tY155_55bllll 64 2 50:=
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
def tY155_55blllh:Shape:= ⟨11460900703220025600,82194561926728473600,117879916520287833600⟩
theorem fY155_55blllh:Front rootY155_55 vY155_55 tY155_55blllh 154 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55blllh:Back rootY155_55 tY155_55blllh 64 2 49:=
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
def tY155_55bllh:Shape:= ⟨10744616949412290560,80778004665548349440,116138848508249077760⟩
theorem fY155_55bllh:Front rootY155_55 vY155_55 tY155_55bllh 154 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55bllh:Back rootY155_55 tY155_55bllh 64 2 46:=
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
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 41
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY155_55blh:Shape:= ⟨9312054722513675816,77937090151085638893,112656837241579858708⟩
theorem fY155_55blh:Front rootY155_55 vY155_55 tY155_55blh 154 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55blh:Back rootY155_55 tY155_55blh 64 2 40:=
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
def tY155_55bhl:Shape:= ⟨6446967820480750934,72199794511653819734,109296353401164979200⟩
theorem fY155_55bhl:Front rootY155_55 vY155_55 tY155_55bhl 154 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55bhl:Back rootY155_55 tY155_55bhl 64 2 27:=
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
def tY155_55bhhl:Shape:= ⟨2865873228782361600,70100614953135360000,109296353401164979200⟩
theorem fY155_55bhhl:Front rootY155_55 vY155_55 tY155_55bhhl 154 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55bhhl:Back rootY155_55 tY155_55bhhl 64 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY155_55bhhhl:Shape:= ⟨1433969331251712000,70100614953135360000,109296353401164979200⟩
theorem fY155_55bhhhl:Front rootY155_55 vY155_55 tY155_55bhhhl 154 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55bhhhl:Back rootY155_55 tY155_55bhhhl 64 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY155_55bhhhhlla:Shape:= ⟨979771007352268800,70100614953135360000,109296353401164979200⟩
theorem fY155_55bhhhhlla:Front rootY155_55 vY155_55 tY155_55bhhhhlla 122 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55bhhhhlla:Back rootY155_55 tY155_55bhhhhlla 64 2 4:=
  (back (by unfold Three; decide +kernel))
def tY155_55bhhhhllb:Shape:= ⟨979771007352268800,35586515694606796800,55812688251566054400⟩
theorem fY155_55bhhhhllb:Front rootY155_55 vY155_55 tY155_55bhhhhllb 154 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55bhhhhllb:Back rootY155_55 tY155_55bhhhhllb 32 2 4:=
  (back (by unfold Three; decide +kernel))
def tY155_55bhhhhlh:Shape:= ⟨979771007352268800,70100614953135360000,109296353401164979200⟩
theorem fY155_55bhhhhlh:Front rootY155_55 vY155_55 tY155_55bhhhhlh 154 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55bhhhhlh:Back rootY155_55 tY155_55bhhhhlh 64 2 3:=
  (back (by unfold Three; decide +kernel))
def tY155_55bhhhhh:Shape:= ⟨979771007352268800,70100614953135360000,109296353401164979200⟩
theorem fY155_55bhhhhh:Front rootY155_55 vY155_55 tY155_55bhhhhh 154 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY155_55bhhhhh:Back rootY155_55 tY155_55bhhhhh 64 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY155_55 (ha:Ray a):PairCheck rootY155_55 vY155_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY155_55 155 55 z ≤ dot vY155_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 155 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY155_55a :x.j ≤ 27
    · by_cases hY155_55al :x.j ≤ 14
      · exact pair fY155_55all gY155_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY155_55alh gY155_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY155_55ah :x.j ≤ 40
      · exact pair fY155_55ahl gY155_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY155_55ahh gY155_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY155_55b :x.j ≤ 27
    · by_cases hY155_55bl :x.j ≤ 14
      · by_cases hY155_55bll :x.j ≤ 8
        · by_cases hY155_55blll :x.j ≤ 5
          · exact pair fY155_55bllll gY155_55bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY155_55blllh gY155_55blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY155_55bllh gY155_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY155_55blh gY155_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY155_55bh :x.j ≤ 40
      · exact pair fY155_55bhl gY155_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY155_55bhh :x.j ≤ 47
        · exact pair fY155_55bhhl gY155_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY155_55bhhh :x.j ≤ 50
          · exact pair fY155_55bhhhl gY155_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY155_55bhhhh :x.j ≤ 52
            · by_cases hY155_55bhhhhl :x.j ≤ 51
              · by_cases hY155_55bhhhhll :x.b ≤ 122
                · exact pair fY155_55bhhhhlla gY155_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY155_55bhhhhllb gY155_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY155_55bhhhhlh gY155_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY155_55bhhhhh gY155_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY155_55:Packing rootY155_55 vY155_55:=
  ⟨checkY155_55 (Or.inl rfl),checkY155_55 (Or.inr (Or.inl rfl)),checkY155_55 (Or.inr (Or.inr rfl))⟩
def tY155_55:Pass86.Tag:=⟨rootY155_55,vY155_55,by decide,by decide,packY155_55⟩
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
def vY159_50:Shape:= ⟨527242948267907174400,3767812719284633702400,78915849443029555200⟩
def rootY159_50:Shape:= ⟨159,50,15⟩
def tY159_50al:Shape:= ⟨10744616949412290560,128384661897474621440,192864580197413299200⟩
theorem fY159_50al:Front rootY159_50 vY159_50 tY159_50al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY159_50al:Back rootY159_50 tY159_50al 114 2 48:=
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
def tY159_50ah:Shape:= ⟨5730710763630451200,160700125506772838400,249690974418862156800⟩
theorem fY159_50ah:Front rootY159_50 vY159_50 tY159_50ah 90 26 48:=
  (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY159_50ah:Back rootY159_50 tY159_50ah 148 2 24:=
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
def tY159_50bl:Shape:= ⟨10744616949412290560,84586537244102451200,121869211658909112320⟩
theorem fY159_50bl:Front rootY159_50 vY159_50 tY159_50bl 158 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY159_50bl:Back rootY159_50 tY159_50bl 68 2 48:=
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
def tY159_50bh:Shape:= ⟨5730710763630451200,74542091630171443200,115981811544864844800⟩
theorem fY159_50bh:Front rootY159_50 vY159_50 tY159_50bh 158 26 48:=
  (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (Front.join 45
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY159_50bh:Back rootY159_50 tY159_50bh 68 2 24:=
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
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkY159_50 (ha:Ray a):PairCheck rootY159_50 vY159_50 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY159_50 159 50 z ≤ dot vY159_50 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 159 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY159_50a :x.j ≤ 25
    · exact pair fY159_50al gY159_50al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY159_50ah gY159_50ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY159_50b :x.j ≤ 25
    · exact pair fY159_50bl gY159_50bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY159_50bh gY159_50bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY159_50:Packing rootY159_50 vY159_50:=
  ⟨checkY159_50 (Or.inl rfl),checkY159_50 (Or.inr (Or.inl rfl)),checkY159_50 (Or.inr (Or.inr rfl))⟩
def tY159_50:Pass86.Tag:=⟨rootY159_50,vY159_50,by decide,by decide,packY159_50⟩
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
def vY154_51:Shape:= ⟨549777436566799564800,3731466891458935296000,102849977568393216000⟩
def rootY154_51:Shape:= ⟨154,51,15⟩
def tY154_51al:Shape:= ⟨10744616949412290560,125528262463559045120,187850486589638400000⟩
theorem fY154_51al:Front rootY154_51 vY154_51 tY154_51al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY154_51al:Back rootY154_51 tY154_51al 111 2 49:=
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
def tY154_51ah:Shape:= ⟨5730710763630451200,159621559904943820800,248019609882937190400⟩
theorem fY154_51ah:Front rootY154_51 vY154_51 tY154_51ah 90 26 49:=
  (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY154_51ah:Back rootY154_51 tY154_51ah 147 2 25:=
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
def tY154_51b:Shape:= ⟨10744616949412290560,79825871520909824000,114706257720584069120⟩
theorem fY154_51b:Front rootY154_51 vY154_51 tY154_51b 153 2 49:=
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
theorem gY154_51b:Back rootY154_51 tY154_51b 63 2 49:=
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
theorem checkY154_51 (ha:Ray a):PairCheck rootY154_51 vY154_51 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY154_51 154 51 z ≤ dot vY154_51 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 154 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY154_51a :x.j ≤ 25
    · exact pair fY154_51al gY154_51al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY154_51ah gY154_51ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY154_51b gY154_51b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY154_51:Packing rootY154_51 vY154_51:=
  ⟨checkY154_51 (Or.inl rfl),checkY154_51 (Or.inr (Or.inl rfl)),checkY154_51 (Or.inr (Or.inr rfl))⟩
def tY154_51:Pass86.Tag:=⟨rootY154_51,vY154_51,by decide,by decide,packY154_51⟩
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
def vY156_52:Shape:= ⟨573201118408555008000,3878476196121010022400,54043132048216473600⟩
def rootY156_52:Shape:= ⟨156,52,16⟩
def tY156_52all:Shape:= ⟨9312054722513675816,108390940363062067200,162780018550763904000⟩
theorem fY156_52all:Front rootY156_52 vY156_52 tY156_52all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52all:Back rootY156_52 tY156_52all 96 2 39:=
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
def tY156_52alh:Shape:= ⟨8595777129542272000,124081501183011788800,192864580197413299200⟩
theorem fY156_52alh:Front rootY156_52 vY156_52 tY156_52alh 90 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52alh:Back rootY156_52 tY156_52alh 114 2 37:=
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
def tY156_52ah:Shape:= ⟨5730710763630451200,162857256710430873600,253033703490712089600⟩
theorem fY156_52ah:Front rootY156_52 vY156_52 tY156_52ah 90 27 50:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY156_52ah:Back rootY156_52 tY156_52ah 150 2 25:=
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
def tY156_52blllllla:Shape:= ⟨8595777129542272000,77462834264797158400,112348505666751577600⟩
theorem fY156_52blllllla:Front rootY156_52 vY156_52 tY156_52blllllla 123 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52blllllla:Back rootY156_52 tY156_52blllllla 65 2 38:=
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
    (Back.join 29
    (Back.join 25
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 34
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 36
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY156_52bllllllba:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY156_52bllllllba:Front rootY156_52 vY156_52 tY156_52bllllllba 139 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bllllllba:Back rootY156_52 tY156_52bllllllba 32 2 43:=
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
    (Back.join 33
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY156_52bllllllbba:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY156_52bllllllbba:Front rootY156_52 vY156_52 tY156_52bllllllbba 147 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bllllllbba:Back rootY156_52 tY156_52bllllllbba 16 2 45:=
  (Back.join 23
    (Back.join 12
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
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
def tY156_52bllllllbbb:Shape:= ⟨5730710763630451200,35912903019371289600,51405027063760742400⟩
theorem fY156_52bllllllbbb:Front rootY156_52 vY156_52 tY156_52bllllllbbb 155 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bllllllbbb:Back rootY156_52 tY156_52bllllllbbb 8 2 24:=
  (Back.join 13
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY156_52blllllh:Shape:= ⟨11460900703220025600,83146878016107168000,119312507283143894400⟩
theorem fY156_52blllllh:Front rootY156_52 vY156_52 tY156_52blllllh 155 3 3:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52blllllh:Back rootY156_52 tY156_52blllllh 65 2 49:=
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
def tY156_52bllllh:Shape:= ⟨11460900703220025600,83146878016107168000,119312507283143894400⟩
theorem fY156_52bllllh:Front rootY156_52 vY156_52 tY156_52bllllh 155 4 5:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bllllh:Back rootY156_52 tY156_52bllllh 65 2 48:=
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
def tY156_52blllh:Shape:= ⟨10744616949412290560,81730137810186874880,117571439295914086400⟩
theorem fY156_52blllh:Front rootY156_52 vY156_52 tY156_52blllh 155 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52blllh:Back rootY156_52 tY156_52blllh 65 2 46:=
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
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 41
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY156_52bllh:Shape:= ⟨10028334830112153600,80310957186033890743,115830409927616694858⟩
theorem fY156_52bllh:Front rootY156_52 vY156_52 tY156_52bllh 155 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bllh:Back rootY156_52 tY156_52bllh 65 2 43:=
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
def tY156_52blh:Shape:= ⟨8595777129542272000,77462834264797158400,112348505666751577600⟩
theorem fY156_52blh:Front rootY156_52 vY156_52 tY156_52blh 155 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52blh:Back rootY156_52 tY156_52blh 65 2 37:=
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
def tY156_52bhl:Shape:= ⟨5730710763630451200,71693375875342963200,110967717937089945600⟩
theorem fY156_52bhl:Front rootY156_52 vY156_52 tY156_52bhl 155 27 38:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bhl:Back rootY156_52 tY156_52bhl 65 2 25:=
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
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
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
def tY156_52bhhl:Shape:= ⟨2865873228782361600,71179180554964377600,110967717937089945600⟩
theorem fY156_52bhhl:Front rootY156_52 vY156_52 tY156_52bhhl 155 39 44:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bhhl:Back rootY156_52 tY156_52bhhl 65 2 13:=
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
def tY156_52bhhhl:Shape:= ⟨1433969331251712000,71179180554964377600,110967717937089945600⟩
theorem fY156_52bhhhl:Front rootY156_52 vY156_52 tY156_52bhhhl 155 45 47:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bhhhl:Back rootY156_52 tY156_52bhhhl 65 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY156_52bhhhhlla:Shape:= ⟨979771007352268800,71179180554964377600,110967717937089945600⟩
theorem fY156_52bhhhhlla:Front rootY156_52 vY156_52 tY156_52bhhhhlla 123 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bhhhhlla:Back rootY156_52 tY156_52bhhhhlla 65 2 4:=
  (back (by unfold Three; decide +kernel))
def tY156_52bhhhhllb:Shape:= ⟨979771007352268800,35586515694606796800,55812688251566054400⟩
theorem fY156_52bhhhhllb:Front rootY156_52 vY156_52 tY156_52bhhhhllb 155 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bhhhhllb:Back rootY156_52 tY156_52bhhhhllb 32 2 4:=
  (back (by unfold Three; decide +kernel))
def tY156_52bhhhhlh:Shape:= ⟨979771007352268800,71179180554964377600,110967717937089945600⟩
theorem fY156_52bhhhhlh:Front rootY156_52 vY156_52 tY156_52bhhhhlh 155 49 49:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bhhhhlh:Back rootY156_52 tY156_52bhhhhlh 65 2 3:=
  (back (by unfold Three; decide +kernel))
def tY156_52bhhhhh:Shape:= ⟨979771007352268800,71179180554964377600,110967717937089945600⟩
theorem fY156_52bhhhhh:Front rootY156_52 vY156_52 tY156_52bhhhhh 155 50 50:=
  (front (by unfold Three; decide +kernel))
theorem gY156_52bhhhhh:Back rootY156_52 tY156_52bhhhhh 65 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY156_52 (ha:Ray a):PairCheck rootY156_52 vY156_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY156_52 156 52 z ≤ dot vY156_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 156 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY156_52a :x.j ≤ 26
    · by_cases hY156_52al :x.j ≤ 14
      · exact pair fY156_52all gY156_52all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY156_52alh gY156_52alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY156_52ah gY156_52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY156_52b :x.j ≤ 26
    · by_cases hY156_52bl :x.j ≤ 14
      · by_cases hY156_52bll :x.j ≤ 8
        · by_cases hY156_52blll :x.j ≤ 5
          · by_cases hY156_52bllll :x.j ≤ 3
            · by_cases hY156_52blllll :x.j ≤ 2
              · by_cases hY156_52bllllll :x.b ≤ 123
                · exact pair fY156_52blllllla gY156_52blllllla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases hY156_52bllllllb :x.b ≤ 139
                  · exact pair fY156_52bllllllba gY156_52bllllllba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                  · by_cases hY156_52bllllllbb :x.b ≤ 147
                    · exact pair fY156_52bllllllbba gY156_52bllllllbba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                    · exact pair fY156_52bllllllbbb gY156_52bllllllbbb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY156_52blllllh gY156_52blllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY156_52bllllh gY156_52bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY156_52blllh gY156_52blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY156_52bllh gY156_52bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY156_52blh gY156_52blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY156_52bh :x.j ≤ 38
      · exact pair fY156_52bhl gY156_52bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY156_52bhh :x.j ≤ 44
        · exact pair fY156_52bhhl gY156_52bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY156_52bhhh :x.j ≤ 47
          · exact pair fY156_52bhhhl gY156_52bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY156_52bhhhh :x.j ≤ 49
            · by_cases hY156_52bhhhhl :x.j ≤ 48
              · by_cases hY156_52bhhhhll :x.b ≤ 123
                · exact pair fY156_52bhhhhlla gY156_52bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY156_52bhhhhllb gY156_52bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY156_52bhhhhlh gY156_52bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY156_52bhhhhh gY156_52bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY156_52:Packing rootY156_52 vY156_52:=
  ⟨checkY156_52 (Or.inl rfl),checkY156_52 (Or.inr (Or.inl rfl)),checkY156_52 (Or.inr (Or.inr rfl))⟩
def tY156_52:Pass86.Tag:=⟨rootY156_52,vY156_52,by decide,by decide,packY156_52⟩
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
def vY152_53:Shape:= ⟨596723600080359014400,3860984581280108236800,75754274591771596800⟩
def rootY152_53:Shape:= ⟨152,53,16⟩
def tY152_53al:Shape:= ⟨11460900703220025600,127905734216905804800,189521851125563366400⟩
theorem fY152_53al:Front rootY152_53 vY152_53 tY152_53al 90 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY152_53al:Back rootY152_53 tY152_53al 112 2 50:=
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
def tY152_53ah:Shape:= ⟨5730710763630451200,161778691108601856000,251362338954787123200⟩
theorem fY152_53ah:Front rootY152_53 vY152_53 tY152_53ah 90 27 51:=
  (Front.join 39
    (Front.join 33
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY152_53ah:Back rootY152_53 tY152_53ah 149 2 26:=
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
def tY152_53bl:Shape:= ⟨11460900703220025600,79337613658592390400,113582144231719651200⟩
theorem fY152_53bl:Front rootY152_53 vY152_53 tY152_53bl 151 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY152_53bl:Back rootY152_53 tY152_53bl 61 2 51:=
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
def tY152_53bh:Shape:= ⟨5730710763630451200,67895088202238323200,104282259793390080000⟩
theorem fY152_53bh:Front rootY152_53 vY152_53 tY152_53bh 151 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY152_53bh:Back rootY152_53 tY152_53bh 61 2 26:=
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
theorem checkY152_53 (ha:Ray a):PairCheck rootY152_53 vY152_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY152_53 152 53 z ≤ dot vY152_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY152_53a :x.j ≤ 26
    · exact pair fY152_53al gY152_53al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY152_53ah gY152_53ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY152_53b :x.j ≤ 26
    · exact pair fY152_53bl gY152_53bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY152_53bh gY152_53bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY152_53:Packing rootY152_53 vY152_53:=
  ⟨checkY152_53 (Or.inl rfl),checkY152_53 (Or.inr (Or.inl rfl)),checkY152_53 (Or.inr (Or.inr rfl))⟩
def tY152_53:Pass86.Tag:=⟨rootY152_53,vY152_53,by decide,by decide,packY152_53⟩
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
def vY154_55:Shape:= ⟨645546951002450534400,4085431992155472076800,53153939490868224000⟩
def rootY154_55:Shape:= ⟨154,55,17⟩
def tY154_55all:Shape:= ⟨9312054722513675816,107439257543937803816,161108654014838937600⟩
theorem fY154_55all:Front rootY154_55 vY154_55 tY154_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55all:Back rootY154_55 tY154_55all 95 2 39:=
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
def tY154_55alh:Shape:= ⟨9312054722513675816,125521231107298808124,192864580197413299200⟩
theorem fY154_55alh:Front rootY154_55 vY154_55 tY154_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55alh:Back rootY154_55 tY154_55alh 114 2 40:=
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
def tY154_55ahl:Shape:= ⟨6446967820480750934,145600207081166592000,226291870915912627200⟩
theorem fY154_55ahl:Front rootY154_55 vY154_55 tY154_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55ahl:Back rootY154_55 tY154_55ahl 134 2 27:=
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
def tY154_55ahh:Shape:= ⟨2865873228782361600,166092953515917926400,258047797098486988800⟩
theorem fY154_55ahh:Front rootY154_55 vY154_55 tY154_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY154_55ahh:Back rootY154_55 tY154_55ahh 153 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY154_55bllll:Shape:= ⟨11460900703220025600,81242245837349779200,116447325757431772800⟩
theorem fY154_55bllll:Front rootY154_55 vY154_55 tY154_55bllll 153 2 5:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55bllll:Back rootY154_55 tY154_55bllll 63 2 50:=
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
def tY154_55blllh:Shape:= ⟨11460900703220025600,81242245837349779200,116447325757431772800⟩
theorem fY154_55blllh:Front rootY154_55 vY154_55 tY154_55blllh 153 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55blllh:Back rootY154_55 tY154_55blllh 63 2 49:=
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
def tY154_55bllh:Shape:= ⟨10744616949412290560,79825871520909824000,114706257720584069120⟩
theorem fY154_55bllh:Front rootY154_55 vY154_55 tY154_55bllh 153 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55bllh:Back rootY154_55 tY154_55bllh 63 2 46:=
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
def tY154_55blh:Shape:= ⟨9312054722513675816,76985407331961375508,111224246392846670770⟩
theorem fY154_55blh:Front rootY154_55 vY154_55 tY154_55blh 153 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55blh:Back rootY154_55 tY154_55blh 63 2 40:=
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
def tY154_55bhl:Shape:= ⟨6446967820480750934,71249612777577096534,107624988865240012800⟩
theorem fY154_55bhl:Front rootY154_55 vY154_55 tY154_55bhl 153 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55bhl:Back rootY154_55 tY154_55bhl 63 2 27:=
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
def tY154_55bhhl:Shape:= ⟨2865873228782361600,69022049351306342400,107624988865240012800⟩
theorem fY154_55bhhl:Front rootY154_55 vY154_55 tY154_55bhhl 153 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55bhhl:Back rootY154_55 tY154_55bhhl 63 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY154_55bhhhl:Shape:= ⟨1433969331251712000,69022049351306342400,107624988865240012800⟩
theorem fY154_55bhhhl:Front rootY154_55 vY154_55 tY154_55bhhhl 153 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55bhhhl:Back rootY154_55 tY154_55bhhhl 63 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY154_55bhhhhlla:Shape:= ⟨979771007352268800,69022049351306342400,107624988865240012800⟩
theorem fY154_55bhhhhlla:Front rootY154_55 vY154_55 tY154_55bhhhhlla 122 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55bhhhhlla:Back rootY154_55 tY154_55bhhhhlla 63 2 4:=
  (back (by unfold Three; decide +kernel))
def tY154_55bhhhhllb:Shape:= ⟨979771007352268800,34507950092777779200,54141323715641088000⟩
theorem fY154_55bhhhhllb:Front rootY154_55 vY154_55 tY154_55bhhhhllb 153 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55bhhhhllb:Back rootY154_55 tY154_55bhhhhllb 31 2 4:=
  (back (by unfold Three; decide +kernel))
def tY154_55bhhhhlh:Shape:= ⟨979771007352268800,69022049351306342400,107624988865240012800⟩
theorem fY154_55bhhhhlh:Front rootY154_55 vY154_55 tY154_55bhhhhlh 153 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55bhhhhlh:Back rootY154_55 tY154_55bhhhhlh 63 2 3:=
  (back (by unfold Three; decide +kernel))
def tY154_55bhhhhh:Shape:= ⟨979771007352268800,69022049351306342400,107624988865240012800⟩
theorem fY154_55bhhhhh:Front rootY154_55 vY154_55 tY154_55bhhhhh 153 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY154_55bhhhhh:Back rootY154_55 tY154_55bhhhhh 63 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY154_55 (ha:Ray a):PairCheck rootY154_55 vY154_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY154_55 154 55 z ≤ dot vY154_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 154 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY154_55a :x.j ≤ 27
    · by_cases hY154_55al :x.j ≤ 14
      · exact pair fY154_55all gY154_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY154_55alh gY154_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY154_55ah :x.j ≤ 40
      · exact pair fY154_55ahl gY154_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY154_55ahh gY154_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY154_55b :x.j ≤ 27
    · by_cases hY154_55bl :x.j ≤ 14
      · by_cases hY154_55bll :x.j ≤ 8
        · by_cases hY154_55blll :x.j ≤ 5
          · exact pair fY154_55bllll gY154_55bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY154_55blllh gY154_55blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY154_55bllh gY154_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY154_55blh gY154_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY154_55bh :x.j ≤ 40
      · exact pair fY154_55bhl gY154_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY154_55bhh :x.j ≤ 47
        · exact pair fY154_55bhhl gY154_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY154_55bhhh :x.j ≤ 50
          · exact pair fY154_55bhhhl gY154_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY154_55bhhhh :x.j ≤ 52
            · by_cases hY154_55bhhhhl :x.j ≤ 51
              · by_cases hY154_55bhhhhll :x.b ≤ 122
                · exact pair fY154_55bhhhhlla gY154_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY154_55bhhhhllb gY154_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY154_55bhhhhlh gY154_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY154_55bhhhhh gY154_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY154_55:Packing rootY154_55 vY154_55:=
  ⟨checkY154_55 (Or.inl rfl),checkY154_55 (Or.inr (Or.inl rfl)),checkY154_55 (Or.inr (Or.inr rfl))⟩
def tY154_55:Pass86.Tag:=⟨rootY154_55,vY154_55,by decide,by decide,packY154_55⟩
end
end Koala6979.Solve12.Packs
