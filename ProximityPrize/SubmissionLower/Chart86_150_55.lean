import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY150_55:Shape:= ⟨645546951002450534400,3986500897940989132800,51968349414403891200⟩
def rootY150_55:Shape:= ⟨150,55,17⟩
def tY150_55al:Shape:= ⟨6446967820480750934,81379231057977062400,253321880969491660800⟩
theorem fY150_55al:Front rootY150_55 vY150_55 tY150_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY150_55al:Back rootY150_55 tY150_55al 149 2 27:=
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
def tY150_55ahl:Shape:= ⟨6446967820480750934,81379231057977062400,253321880969491660800⟩
theorem fY150_55ahl:Front rootY150_55 vY150_55 tY150_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY150_55ahl:Back rootY150_55 tY150_55ahl 149 2 27:=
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
def tY150_55ahh:Shape:= ⟨2865873228782361600,81379231057977062400,253321880969491660800⟩
theorem fY150_55ahh:Front rootY150_55 vY150_55 tY150_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY150_55ahh:Back rootY150_55 tY150_55ahh 149 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY150_55bl:Shape:= ⟨6446967820480750934,36947926830875477334,111424682251526297600⟩
theorem fY150_55bl:Front rootY150_55 vY150_55 tY150_55bl 149 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY150_55bl:Back rootY150_55 tY150_55bl 59 2 27:=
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
def tY150_55bhl:Shape:= ⟨6446967820480750934,36947926830875477334,111424682251526297600⟩
theorem fY150_55bhl:Front rootY150_55 vY150_55 tY150_55bhl 149 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY150_55bhl:Back rootY150_55 tY150_55bhl 59 2 27:=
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
def tY150_55bhhl:Shape:= ⟨2865873228782361600,32843778975671270400,102899072736244684800⟩
theorem fY150_55bhhl:Front rootY150_55 vY150_55 tY150_55bhhl 149 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY150_55bhhl:Back rootY150_55 tY150_55bhhl 59 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY150_55bhhhl:Shape:= ⟨1433969331251712000,32843778975671270400,102899072736244684800⟩
theorem fY150_55bhhhl:Front rootY150_55 vY150_55 tY150_55bhhhl 149 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY150_55bhhhl:Back rootY150_55 tY150_55bhhhl 59 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY150_55bhhhhlla:Shape:= ⟨979771007352268800,32843778975671270400,102899072736244684800⟩
theorem fY150_55bhhhhlla:Front rootY150_55 vY150_55 tY150_55bhhhhlla 120 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY150_55bhhhhlla:Back rootY150_55 tY150_55bhhhhlla 59 2 4:=
  (back (by unfold Three; decide +kernel))
def tY150_55bhhhhllb:Shape:= ⟨979771007352268800,16665294948236006400,52758136658495692800⟩
theorem fY150_55bhhhhllb:Front rootY150_55 vY150_55 tY150_55bhhhhllb 149 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY150_55bhhhhllb:Back rootY150_55 tY150_55bhhhhllb 29 2 4:=
  (back (by unfold Three; decide +kernel))
def tY150_55bhhhhlh:Shape:= ⟨979771007352268800,32843778975671270400,102899072736244684800⟩
theorem fY150_55bhhhhlh:Front rootY150_55 vY150_55 tY150_55bhhhhlh 149 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY150_55bhhhhlh:Back rootY150_55 tY150_55bhhhhlh 59 2 3:=
  (back (by unfold Three; decide +kernel))
def tY150_55bhhhhh:Shape:= ⟨979771007352268800,32843778975671270400,102899072736244684800⟩
theorem fY150_55bhhhhh:Front rootY150_55 vY150_55 tY150_55bhhhhh 149 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY150_55bhhhhh:Back rootY150_55 tY150_55bhhhhh 59 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY150_55 (ha:Ray a):PairCheck rootY150_55 vY150_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY150_55 150 55 z ≤ dot vY150_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY150_55a :x.j ≤ 27
    · exact pair fY150_55al gY150_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY150_55ah :x.j ≤ 40
      · exact pair fY150_55ahl gY150_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY150_55ahh gY150_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY150_55b :x.j ≤ 27
    · exact pair fY150_55bl gY150_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY150_55bh :x.j ≤ 40
      · exact pair fY150_55bhl gY150_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY150_55bhh :x.j ≤ 47
        · exact pair fY150_55bhhl gY150_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY150_55bhhh :x.j ≤ 50
          · exact pair fY150_55bhhhl gY150_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY150_55bhhhh :x.j ≤ 52
            · by_cases hY150_55bhhhhl :x.j ≤ 51
              · by_cases hY150_55bhhhhll :x.b ≤ 120
                · exact pair fY150_55bhhhhlla gY150_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY150_55bhhhhllb gY150_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY150_55bhhhhlh gY150_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY150_55bhhhhh gY150_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY150_55:Packing rootY150_55 vY150_55:=
  ⟨checkY150_55 (Or.inl rfl),checkY150_55 (Or.inr (Or.inl rfl)),checkY150_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
