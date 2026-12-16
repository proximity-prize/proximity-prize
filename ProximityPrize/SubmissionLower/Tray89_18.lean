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
def vY145_49:Shape:= ⟨505153056986825011200,3383561418734150553600,51079156857055641600⟩
def rootY145_49:Shape:= ⟨145,49,15⟩
def tY145_49all:Shape:= ⟨8595777129542272000,100296467041065548800,151080466799289139200⟩
theorem fY145_49all:Front rootY145_49 vY145_49 tY145_49all 90 2 13:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49all:Back rootY145_49 tY145_49all 89 2 38:=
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
def tY145_49alh:Shape:= ⟨7879502737005325964,114321804628125081600,177822299374088601600⟩
theorem fY145_49alh:Front rootY145_49 vY145_49 tY145_49alh 90 14 24:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49alh:Back rootY145_49 tY145_49alh 105 2 35:=
  (Back.join 18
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
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 27
    (Back.join 23
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 31
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY145_49ahl:Shape:= ⟨5730710763630451200,133735985461047398400,207906861020737996800⟩
theorem fY145_49ahl:Front rootY145_49 vY145_49 tY145_49ahl 90 25 36:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49ahl:Back rootY145_49 tY145_49ahl 123 2 24:=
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
def tY145_49ahh:Shape:= ⟨2865873228782361600,152071600692140697600,236320058131462425600⟩
theorem fY145_49ahh:Front rootY145_49 vY145_49 tY145_49ahh 90 37 47:=
  (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY145_49ahh:Back rootY145_49 tY145_49ahh 140 2 12:=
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
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY145_49blllllla:Shape:= ⟨8595777129542272000,66997419242340812800,96590005910842777600⟩
theorem fY145_49blllllla:Front rootY145_49 vY145_49 tY145_49blllllla 117 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49blllllla:Back rootY145_49 tY145_49blllllla 54 2 36:=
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
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY145_49bllllllba:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fY145_49bllllllba:Front rootY145_49 vY145_49 tY145_49bllllllba 131 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49bllllllba:Back rootY145_49 tY145_49bllllllba 27 2 41:=
  (Back.join 21
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 31
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 36
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY145_49bllllllbb:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fY145_49bllllllbb:Front rootY145_49 vY145_49 tY145_49bllllllbb 144 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49bllllllbb:Back rootY145_49 tY145_49bllllllbb 13 2 39:=
  (Back.join 20
    (Back.join 11
    (Back.join 6
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 30
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY145_49blllllh:Shape:= ⟨10744616949412290560,71256673219163095040,101812940631598991360⟩
theorem fY145_49blllllh:Front rootY145_49 vY145_49 tY145_49blllllh 144 3 3:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49blllllh:Back rootY145_49 tY145_49blllllh 54 2 45:=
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
    (Back.join 40
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 43
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY145_49bllllh:Shape:= ⟨10744616949412290560,71256673219163095040,101812940631598991360⟩
theorem fY145_49bllllh:Front rootY145_49 vY145_49 tY145_49bllllh 144 4 4:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49bllllh:Back rootY145_49 tY145_49bllllh 54 2 45:=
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
    (Back.join 40
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 43
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY145_49blllh:Shape:= ⟨10028334830112153600,69839792471743663543,100071910951417684115⟩
theorem fY145_49blllh:Front rootY145_49 vY145_49 tY145_49blllh 144 5 7:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49blllh:Back rootY145_49 tY145_49blllh 54 2 44:=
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
def tY145_49bllh:Shape:= ⟨9312054722513675816,68420261959843005047,98330928754247979324⟩
theorem fY145_49bllh:Front rootY145_49 vY145_49 tY145_49bllh 144 8 13:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49bllh:Back rootY145_49 tY145_49bllh 54 2 41:=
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
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY145_49blh:Shape:= ⟨7879502737005325964,65570360990436668510,94849158608592397964⟩
theorem fY145_49blh:Front rootY145_49 vY145_49 tY145_49blh 144 14 24:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49blh:Back rootY145_49 tY145_49blh 54 2 35:=
  (Back.join 18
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
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 27
    (Back.join 23
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 31
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY145_49bhl:Shape:= ⟨5730710763630451200,61248084774305203200,92582708041915315200⟩
theorem fY145_49bhl:Front rootY145_49 vY145_49 tY145_49bhl 144 25 36:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49bhl:Back rootY145_49 tY145_49bhl 54 2 24:=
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
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY145_49bhhl:Shape:= ⟨2865873228782361600,59314958934845184000,92582708041915315200⟩
theorem fY145_49bhhl:Front rootY145_49 vY145_49 tY145_49bhhl 144 37 42:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY145_49bhhl:Back rootY145_49 tY145_49bhhl 54 2 12:=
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
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY145_49bhhhll:Shape:= ⟨1433969331251712000,59314958934845184000,92582708041915315200⟩
theorem fY145_49bhhhll:Front rootY145_49 vY145_49 tY145_49bhhhll 144 43 44:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49bhhhll:Back rootY145_49 tY145_49bhhhll 54 2 6:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY145_49bhhhlha:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fY145_49bhhhlha:Front rootY145_49 vY145_49 tY145_49bhhhlha 117 45 45:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49bhhhlha:Back rootY145_49 tY145_49bhhhlha 54 2 4:=
  (back (by unfold Three; decide +kernel))
def tY145_49bhhhlhb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fY145_49bhhhlhb:Front rootY145_49 vY145_49 tY145_49bhhhlhb 144 45 45:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49bhhhlhb:Back rootY145_49 tY145_49bhhhlhb 27 2 4:=
  (back (by unfold Three; decide +kernel))
def tY145_49bhhhh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fY145_49bhhhh:Front rootY145_49 vY145_49 tY145_49bhhhh 144 46 47:=
  (front (by unfold Three; decide +kernel))
theorem gY145_49bhhhh:Back rootY145_49 tY145_49bhhhh 54 2 3:=
  (back (by unfold Three; decide +kernel))
theorem checkY145_49 (ha:Ray a):PairCheck rootY145_49 vY145_49 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY145_49 145 49 z ≤ dot vY145_49 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY145_49a :x.j ≤ 24
    · by_cases hY145_49al :x.j ≤ 13
      · exact pair fY145_49all gY145_49all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY145_49alh gY145_49alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY145_49ah :x.j ≤ 36
      · exact pair fY145_49ahl gY145_49ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY145_49ahh gY145_49ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY145_49b :x.j ≤ 24
    · by_cases hY145_49bl :x.j ≤ 13
      · by_cases hY145_49bll :x.j ≤ 7
        · by_cases hY145_49blll :x.j ≤ 4
          · by_cases hY145_49bllll :x.j ≤ 3
            · by_cases hY145_49blllll :x.j ≤ 2
              · by_cases hY145_49bllllll :x.b ≤ 117
                · exact pair fY145_49blllllla gY145_49blllllla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases hY145_49bllllllb :x.b ≤ 131
                  · exact pair fY145_49bllllllba gY145_49bllllllba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                  · exact pair fY145_49bllllllbb gY145_49bllllllbb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY145_49blllllh gY145_49blllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY145_49bllllh gY145_49bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY145_49blllh gY145_49blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY145_49bllh gY145_49bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY145_49blh gY145_49blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY145_49bh :x.j ≤ 36
      · exact pair fY145_49bhl gY145_49bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY145_49bhh :x.j ≤ 42
        · exact pair fY145_49bhhl gY145_49bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY145_49bhhh :x.j ≤ 45
          · by_cases hY145_49bhhhl :x.j ≤ 44
            · exact pair fY145_49bhhhll gY145_49bhhhll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hY145_49bhhhlh :x.b ≤ 117
              · exact pair fY145_49bhhhlha gY145_49bhhhlha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY145_49bhhhlhb gY145_49bhhhlhb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY145_49bhhhh gY145_49bhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY145_49:Packing rootY145_49 vY145_49:=
  ⟨checkY145_49 (Or.inl rfl),checkY145_49 (Or.inr (Or.inl rfl)),checkY145_49 (Or.inr (Or.inr rfl))⟩
def tY145_49:Pass86.Tag:=⟨rootY145_49,vY145_49,by decide,by decide,packY145_49⟩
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
def vY138_60:Shape:= ⟨775410476692817203200,4063560222032471808000,93464049888123494400⟩
def rootY138_60:Shape:= ⟨138,60,18⟩
def tY138_60al:Shape:= ⟨12893472024686557867,129795229993571037867,188693906557805277867⟩
theorem fY138_60al:Front rootY138_60 vY138_60 tY138_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY138_60al:Back rootY138_60 tY138_60al 111 2 54:=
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
def tY138_60ah:Shape:= ⟨6446967820480750934,148835903886653644800,231305964523687526400⟩
theorem fY138_60ah:Front rootY138_60 vY138_60 tY138_60ah 90 31 58:=
  (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY138_60ah:Back rootY138_60 tY138_60ah 137 2 29:=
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
def tY138_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY138_60b:Front rootY138_60 vY138_60 tY138_60b 137 2 58:=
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
theorem gY138_60b:Back rootY138_60 tY138_60b 47 2 58:=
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
theorem checkY138_60 (ha:Ray a):PairCheck rootY138_60 vY138_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY138_60 138 60 z ≤ dot vY138_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY138_60a :x.j ≤ 30
    · exact pair fY138_60al gY138_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY138_60ah gY138_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY138_60b gY138_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY138_60:Packing rootY138_60 vY138_60:=
  ⟨checkY138_60 (Or.inl rfl),checkY138_60 (Or.inr (Or.inl rfl)),checkY138_60 (Or.inr (Or.inr rfl))⟩
def tY138_60:Pass86.Tag:=⟨rootY138_60,vY138_60,by decide,by decide,packY138_60⟩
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
def vY147_59:Shape:= ⟨748578217221759283200,4232799416266489958400,72987896596920883200⟩
def rootY147_59:Shape:= ⟨147,59,18⟩
def tY147_59al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fY147_59al:Front rootY147_59 vY147_59 tY147_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY147_59al:Back rootY147_59 tY147_59al 114 2 53:=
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
def tY147_59ah:Shape:= ⟨6446967820480750934,158542994303114803200,246348245347012224000⟩
theorem fY147_59ah:Front rootY147_59 vY147_59 tY147_59ah 90 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY147_59ah:Back rootY147_59 tY147_59ah 146 2 29:=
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
def tY147_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY147_59bl:Front rootY147_59 vY147_59 tY147_59bl 146 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY147_59bl:Back rootY147_59 tY147_59bl 56 2 57:=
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
    (back (by unfold Three; decide +kernel))))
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
def tY147_59bh:Shape:= ⟨6446967820480750934,64598340639040034134,95925437113765248000⟩
theorem fY147_59bh:Front rootY147_59 vY147_59 tY147_59bh 146 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY147_59bh:Back rootY147_59 tY147_59bh 56 2 29:=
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
theorem checkY147_59 (ha:Ray a):PairCheck rootY147_59 vY147_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY147_59 147 59 z ≤ dot vY147_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY147_59a :x.j ≤ 29
    · exact pair fY147_59al gY147_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY147_59ah gY147_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY147_59b :x.j ≤ 29
    · exact pair fY147_59bl gY147_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY147_59bh gY147_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY147_59:Packing rootY147_59 vY147_59:=
  ⟨checkY147_59 (Or.inl rfl),checkY147_59 (Or.inr (Or.inl rfl)),checkY147_59 (Or.inr (Or.inr rfl))⟩
def tY147_59:Pass86.Tag:=⟨rootY147_59,vY147_59,by decide,by decide,packY147_59⟩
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
def vY141_52:Shape:= ⟨573201118408555008000,3528973448677526630400,49597169261475225600⟩
def rootY141_52:Shape:= ⟨141,52,16⟩
def tY141_52all:Shape:= ⟨9312054722513675816,100777477810067960124,149409102263364172800⟩
theorem fY141_52all:Front rootY141_52 vY141_52 tY141_52all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52all:Back rootY141_52 tY141_52all 88 2 39:=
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
def tY141_52alh:Shape:= ⟨8595777129542272000,116470290257588992000,179493663910013568000⟩
theorem fY141_52alh:Front rootY141_52 vY141_52 tY141_52alh 90 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52alh:Back rootY141_52 tY141_52alh 106 2 37:=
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
def tY141_52ah:Shape:= ⟨5730710763630451200,152071600692140697600,236320058131462425600⟩
theorem fY141_52ah:Front rootY141_52 vY141_52 tY141_52ah 90 27 50:=
  (Front.join 38
    (Front.join 32
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY141_52ah:Back rootY141_52 tY141_52ah 140 2 25:=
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
def tY141_52bllll:Shape:= ⟨10744616949412290560,67448140640608993280,96082577480938956800⟩
theorem fY141_52bllll:Front rootY141_52 vY141_52 tY141_52bllll 140 2 5:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52bllll:Back rootY141_52 tY141_52bllll 50 2 46:=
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
def tY141_52blllh:Shape:= ⟨10744616949412290560,67448140640608993280,96082577480938956800⟩
theorem fY141_52blllh:Front rootY141_52 vY141_52 tY141_52blllh 140 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52blllh:Back rootY141_52 tY141_52blllh 50 2 46:=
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
def tY141_52bllh:Shape:= ⟨10028334830112153600,66032096212001762743,94341547687345316572⟩
theorem fY141_52bllh:Front rootY141_52 vY141_52 tY141_52bllh 140 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52bllh:Back rootY141_52 tY141_52bllh 50 2 43:=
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
def tY141_52blh:Shape:= ⟨8595777129542272000,63191813779629414400,90859642363239577600⟩
theorem fY141_52blh:Front rootY141_52 vY141_52 tY141_52blh 140 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52blh:Back rootY141_52 tY141_52blh 50 2 37:=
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
def tY141_52bhl:Shape:= ⟨5730710763630451200,57449797101200563200,85897249898215449600⟩
theorem fY141_52bhl:Front rootY141_52 vY141_52 tY141_52bhl 140 27 38:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52bhl:Back rootY141_52 tY141_52bhl 50 2 25:=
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
def tY141_52bhhl:Shape:= ⟨2865873228782361600,55000696527529113600,85897249898215449600⟩
theorem fY141_52bhhl:Front rootY141_52 vY141_52 tY141_52bhhl 140 39 44:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52bhhl:Back rootY141_52 tY141_52bhhl 50 2 13:=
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
def tY141_52bhhhl:Shape:= ⟨1433969331251712000,55000696527529113600,85897249898215449600⟩
theorem fY141_52bhhhl:Front rootY141_52 vY141_52 tY141_52bhhhl 140 45 47:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52bhhhl:Back rootY141_52 tY141_52bhhhl 50 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY141_52bhhhhlla:Shape:= ⟨979771007352268800,55000696527529113600,85897249898215449600⟩
theorem fY141_52bhhhhlla:Front rootY141_52 vY141_52 tY141_52bhhhhlla 115 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52bhhhhlla:Back rootY141_52 tY141_52bhhhhlla 50 2 4:=
  (back (by unfold Three; decide +kernel))
def tY141_52bhhhhllb:Shape:= ⟨979771007352268800,28036556481803673600,44113136500091289600⟩
theorem fY141_52bhhhhllb:Front rootY141_52 vY141_52 tY141_52bhhhhllb 140 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52bhhhhllb:Back rootY141_52 tY141_52bhhhhllb 25 2 4:=
  (back (by unfold Three; decide +kernel))
def tY141_52bhhhhlh:Shape:= ⟨979771007352268800,55000696527529113600,85897249898215449600⟩
theorem fY141_52bhhhhlh:Front rootY141_52 vY141_52 tY141_52bhhhhlh 140 49 49:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52bhhhhlh:Back rootY141_52 tY141_52bhhhhlh 50 2 3:=
  (back (by unfold Three; decide +kernel))
def tY141_52bhhhhh:Shape:= ⟨979771007352268800,55000696527529113600,85897249898215449600⟩
theorem fY141_52bhhhhh:Front rootY141_52 vY141_52 tY141_52bhhhhh 140 50 50:=
  (front (by unfold Three; decide +kernel))
theorem gY141_52bhhhhh:Back rootY141_52 tY141_52bhhhhh 50 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY141_52 (ha:Ray a):PairCheck rootY141_52 vY141_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY141_52 141 52 z ≤ dot vY141_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY141_52a :x.j ≤ 26
    · by_cases hY141_52al :x.j ≤ 14
      · exact pair fY141_52all gY141_52all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY141_52alh gY141_52alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY141_52ah gY141_52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY141_52b :x.j ≤ 26
    · by_cases hY141_52bl :x.j ≤ 14
      · by_cases hY141_52bll :x.j ≤ 8
        · by_cases hY141_52blll :x.j ≤ 5
          · exact pair fY141_52bllll gY141_52bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY141_52blllh gY141_52blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY141_52bllh gY141_52bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY141_52blh gY141_52blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY141_52bh :x.j ≤ 38
      · exact pair fY141_52bhl gY141_52bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY141_52bhh :x.j ≤ 44
        · exact pair fY141_52bhhl gY141_52bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY141_52bhhh :x.j ≤ 47
          · exact pair fY141_52bhhhl gY141_52bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY141_52bhhhh :x.j ≤ 49
            · by_cases hY141_52bhhhhl :x.j ≤ 48
              · by_cases hY141_52bhhhhll :x.b ≤ 115
                · exact pair fY141_52bhhhhlla gY141_52bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY141_52bhhhhllb gY141_52bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY141_52bhhhhlh gY141_52bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY141_52bhhhhh gY141_52bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY141_52:Packing rootY141_52 vY141_52:=
  ⟨checkY141_52 (Or.inl rfl),checkY141_52 (Or.inr (Or.inl rfl)),checkY141_52 (Or.inr (Or.inr rfl))⟩
def tY141_52:Pass86.Tag:=⟨rootY141_52,vY141_52,by decide,by decide,packY141_52⟩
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
def vY139_60:Shape:= ⟨775410476692817203200,4090614780012434841600,93958046081821900800⟩
def rootY139_60:Shape:= ⟨139,60,18⟩
def tY139_60al:Shape:= ⟨12893472024686557867,129795229993571037867,188693906557805277867⟩
theorem fY139_60al:Front rootY139_60 vY139_60 tY139_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY139_60al:Back rootY139_60 tY139_60al 111 2 54:=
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
def tY139_60ah:Shape:= ⟨6446967820480750934,149914469488482662400,232977329059612492800⟩
theorem fY139_60ah:Front rootY139_60 vY139_60 tY139_60ah 90 31 58:=
  (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY139_60ah:Back rootY139_60 tY139_60ah 138 2 29:=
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
def tY139_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY139_60b:Front rootY139_60 vY139_60 tY139_60b 138 2 58:=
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
theorem gY139_60b:Back rootY139_60 tY139_60b 48 2 58:=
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
theorem checkY139_60 (ha:Ray a):PairCheck rootY139_60 vY139_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY139_60 139 60 z ≤ dot vY139_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY139_60a :x.j ≤ 30
    · exact pair fY139_60al gY139_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY139_60ah gY139_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY139_60b gY139_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY139_60:Packing rootY139_60 vY139_60:=
  ⟨checkY139_60 (Or.inl rfl),checkY139_60 (Or.inr (Or.inl rfl)),checkY139_60 (Or.inr (Or.inr rfl))⟩
def tY139_60:Pass86.Tag:=⟨rootY139_60,vY139_60,by decide,by decide,packY139_60⟩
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
def vY125_61:Shape:= ⟨803131929706738176000,3798353899905498316800,43965616398269644800⟩
def rootY125_61:Shape:= ⟨125,61,19⟩
def tY125_61al:Shape:= ⟨12893472024686557867,123126883012618205867,178665771507250577067⟩
theorem fY125_61al:Front rootY125_61 vY125_61 tY125_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY125_61al:Back rootY125_61 tY125_61al 104 2 54:=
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
def tY125_61ahl:Shape:= ⟨7163232505033175040,134814551062876416000,209578225556662963200⟩
theorem fY125_61ahl:Front rootY125_61 vY125_61 tY125_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY125_61ahl:Back rootY125_61 tY125_61ahl 124 2 30:=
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
def tY125_61ahh:Shape:= ⟨3582031125505044480,134814551062876416000,209578225556662963200⟩
theorem fY125_61ahh:Front rootY125_61 vY125_61 tY125_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY125_61ahh:Back rootY125_61 tY125_61ahh 124 2 15:=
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
def tY125_61bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY125_61bll:Front rootY125_61 vY125_61 tY125_61bll 124 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY125_61bll:Back rootY125_61 tY125_61bll 34 2 51:=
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
def tY125_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY125_61blh:Front rootY125_61 vY125_61 tY125_61blh 124 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY125_61blh:Back rootY125_61 tY125_61blh 34 2 44:=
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
def tY125_61bhl:Shape:= ⟨7163232505033175040,45124430809466511360,64456589787111459840⟩
theorem fY125_61bhl:Front rootY125_61 vY125_61 tY125_61bhl 124 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY125_61bhl:Back rootY125_61 tY125_61bhl 34 2 30:=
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
def tY125_61bhh:Shape:= ⟨3582031125505044480,37852265041602846720,59155417323415987200⟩
theorem fY125_61bhh:Front rootY125_61 vY125_61 tY125_61bhh 124 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY125_61bhh:Back rootY125_61 tY125_61bhh 34 2 15:=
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
theorem checkY125_61 (ha:Ray a):PairCheck rootY125_61 vY125_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY125_61 125 61 z ≤ dot vY125_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY125_61a :x.j ≤ 30
    · exact pair fY125_61al gY125_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY125_61ah :x.j ≤ 45
      · exact pair fY125_61ahl gY125_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY125_61ahh gY125_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY125_61b :x.j ≤ 30
    · by_cases hY125_61bl :x.j ≤ 16
      · exact pair fY125_61bll gY125_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY125_61blh gY125_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY125_61bh :x.j ≤ 45
      · exact pair fY125_61bhl gY125_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY125_61bhh gY125_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY125_61:Packing rootY125_61 vY125_61:=
  ⟨checkY125_61 (Or.inl rfl),checkY125_61 (Or.inr (Or.inl rfl)),checkY125_61 (Or.inr (Or.inr rfl))⟩
def tY125_61:Pass86.Tag:=⟨rootY125_61,vY125_61,by decide,by decide,packY125_61⟩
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
def vY147_54:Shape:= ⟨620690678769973248000,3815079917571489945600,98898008018805964800⟩
def rootY147_54:Shape:= ⟨147,54,16⟩
def tY147_54al:Shape:= ⟨11460900703220025600,126953418127527110400,187850486589638400000⟩
theorem fY147_54al:Front rootY147_54 vY147_54 tY147_54al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY147_54al:Back rootY147_54 tY147_54al 111 2 51:=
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
def tY147_54ah:Shape:= ⟨5730710763630451200,158542994303114803200,246348245347012224000⟩
theorem fY147_54ah:Front rootY147_54 vY147_54 tY147_54ah 90 28 52:=
  (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY147_54ah:Back rootY147_54 tY147_54ah 146 2 26:=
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
def tY147_54b:Shape:= ⟨11460900703220025600,74576033211698918400,106419190417439347200⟩
theorem fY147_54b:Front rootY147_54 vY147_54 tY147_54b 146 2 52:=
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
theorem gY147_54b:Back rootY147_54 tY147_54b 56 2 52:=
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
theorem checkY147_54 (ha:Ray a):PairCheck rootY147_54 vY147_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY147_54 147 54 z ≤ dot vY147_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY147_54a :x.j ≤ 27
    · exact pair fY147_54al gY147_54al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY147_54ah gY147_54ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY147_54b gY147_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY147_54:Packing rootY147_54 vY147_54:=
  ⟨checkY147_54 (Or.inl rfl),checkY147_54 (Or.inr (Or.inl rfl)),checkY147_54 (Or.inr (Or.inr rfl))⟩
def tY147_54:Pass86.Tag:=⟨rootY147_54,vY147_54,by decide,by decide,packY147_54⟩
end
end Koala6979.Solve12.Packs
