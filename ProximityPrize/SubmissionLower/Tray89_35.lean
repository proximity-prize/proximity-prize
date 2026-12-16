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
def vY148_61:Shape:= ⟨803131929706738176000,4433106849611980032000,50782759337939558400⟩
def rootY148_61:Shape:= ⟨148,61,19⟩
def tY148_61al:Shape:= ⟨12893472024686557867,134558334979965917867,196207309269263232000⟩
theorem fY148_61al:Front rootY148_61 vY148_61 tY148_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY148_61al:Back rootY148_61 tY148_61al 116 2 54:=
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
def tY148_61ahl:Shape:= ⟨7163232505033175040,149914469488482662400,232977329059612492800⟩
theorem fY148_61ahl:Front rootY148_61 vY148_61 tY148_61ahl 90 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61ahl:Back rootY148_61 tY148_61ahl 138 2 30:=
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
def tY148_61ahh:Shape:= ⟨3582031125505044480,159621559904943820800,248019609882937190400⟩
theorem fY148_61ahh:Front rootY148_61 vY148_61 tY148_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY148_61ahh:Back rootY148_61 tY148_61ahh 147 2 15:=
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
def tY148_61blll:Shape:= ⟨12177185803092841412,76941788376169791248,109592881146473896659⟩
theorem fY148_61blll:Front rootY148_61 vY148_61 tY148_61blll 147 2 9:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61blll:Back rootY148_61 tY148_61blll 57 2 52:=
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
def tY148_61bllh:Shape:= ⟨12177185803092841412,76941788376169791248,109592881146473896659⟩
theorem fY148_61bllh:Front rootY148_61 vY148_61 tY148_61bllh 147 10 16:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61bllh:Back rootY148_61 tY148_61bllh 57 2 51:=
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
def tY148_61blh:Shape:= ⟨10028334830112153600,72695564666550089143,104369683399471959772⟩
theorem fY148_61blh:Front rootY148_61 vY148_61 tY148_61blh 147 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61blh:Back rootY148_61 tY148_61blh 57 2 44:=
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
def tY148_61bhl:Shape:= ⟨7163232505033175040,66989831303961507840,97596801649690214400⟩
theorem fY148_61bhl:Front rootY148_61 vY148_61 tY148_61bhl 147 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61bhl:Back rootY148_61 tY148_61bhl 57 2 30:=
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
def tY148_61bhhl:Shape:= ⟨3582031125505044480,62550655740332236800,97596801649690214400⟩
theorem fY148_61bhhl:Front rootY148_61 vY148_61 tY148_61bhhl 147 46 52:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61bhhl:Back rootY148_61 tY148_61bhhl 57 2 15:=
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
def tY148_61bhhhl:Shape:= ⟨1433969331251712000,62550655740332236800,97596801649690214400⟩
theorem fY148_61bhhhl:Front rootY148_61 vY148_61 tY148_61bhhhl 147 53 56:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61bhhhl:Back rootY148_61 tY148_61bhhhl 57 2 8:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
def tY148_61bhhhhlla:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fY148_61bhhhhlla:Front rootY148_61 vY148_61 tY148_61bhhhhlla 119 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61bhhhhlla:Back rootY148_61 tY148_61bhhhhlla 57 2 4:=
  (back (by unfold Three; decide +kernel))
def tY148_61bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fY148_61bhhhhllb:Front rootY148_61 vY148_61 tY148_61bhhhhllb 147 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61bhhhhllb:Back rootY148_61 tY148_61bhhhhllb 28 2 4:=
  (back (by unfold Three; decide +kernel))
def tY148_61bhhhhlh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fY148_61bhhhhlh:Front rootY148_61 vY148_61 tY148_61bhhhhlh 147 58 58:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61bhhhhlh:Back rootY148_61 tY148_61bhhhhlh 57 2 3:=
  (back (by unfold Three; decide +kernel))
def tY148_61bhhhhh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fY148_61bhhhhh:Front rootY148_61 vY148_61 tY148_61bhhhhh 147 59 59:=
  (front (by unfold Three; decide +kernel))
theorem gY148_61bhhhhh:Back rootY148_61 tY148_61bhhhhh 57 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY148_61 (ha:Ray a):PairCheck rootY148_61 vY148_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY148_61 148 61 z ≤ dot vY148_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY148_61a :x.j ≤ 30
    · exact pair fY148_61al gY148_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY148_61ah :x.j ≤ 45
      · exact pair fY148_61ahl gY148_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY148_61ahh gY148_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY148_61b :x.j ≤ 30
    · by_cases hY148_61bl :x.j ≤ 16
      · by_cases hY148_61bll :x.j ≤ 9
        · exact pair fY148_61blll gY148_61blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY148_61bllh gY148_61bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY148_61blh gY148_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY148_61bh :x.j ≤ 45
      · exact pair fY148_61bhl gY148_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY148_61bhh :x.j ≤ 52
        · exact pair fY148_61bhhl gY148_61bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY148_61bhhh :x.j ≤ 56
          · exact pair fY148_61bhhhl gY148_61bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY148_61bhhhh :x.j ≤ 58
            · by_cases hY148_61bhhhhl :x.j ≤ 57
              · by_cases hY148_61bhhhhll :x.b ≤ 119
                · exact pair fY148_61bhhhhlla gY148_61bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY148_61bhhhhllb gY148_61bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY148_61bhhhhlh gY148_61bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY148_61bhhhhh gY148_61bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY148_61:Packing rootY148_61 vY148_61:=
  ⟨checkY148_61 (Or.inl rfl),checkY148_61 (Or.inr (Or.inl rfl)),checkY148_61 (Or.inr (Or.inr rfl))⟩
def tY148_61:Pass86.Tag:=⟨rootY148_61,vY148_61,by decide,by decide,packY148_61⟩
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
def vY112_61:Shape:= ⟨803131929706738176000,3439580493549660825600,40112448649760563200⟩
def rootY112_61:Shape:= ⟨112,61,19⟩
def tY112_61al:Shape:= ⟨12893472024686557867,117411157028944349867,170070227178203690667⟩
theorem fY112_61al:Front rootY112_61 vY112_61 tY112_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY112_61al:Back rootY112_61 tY112_61al 98 2 54:=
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
def tY112_61ahl:Shape:= ⟨7163232505033175040,120793198239099187200,187850486589638400000⟩
theorem fY112_61ahl:Front rootY112_61 vY112_61 tY112_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY112_61ahl:Back rootY112_61 tY112_61ahl 111 2 30:=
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
def tY112_61ahh:Shape:= ⟨3582031125505044480,120793198239099187200,187850486589638400000⟩
theorem fY112_61ahh:Front rootY112_61 vY112_61 tY112_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY112_61ahh:Back rootY112_61 tY112_61ahh 111 2 15:=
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
def tY112_61bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY112_61bll:Front rootY112_61 vY112_61 tY112_61bll 111 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY112_61bll:Back rootY112_61 tY112_61bll 21 2 47:=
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
def tY112_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY112_61blh:Front rootY112_61 vY112_61 tY112_61blh 111 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY112_61blh:Back rootY112_61 tY112_61blh 21 2 44:=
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
def tY112_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY112_61bhl:Front rootY112_61 vY112_61 tY112_61bhl 111 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY112_61bhl:Back rootY112_61 tY112_61bhl 21 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY112_61bhh:Shape:= ⟨3582031125505044480,25550639173212303360,37427678356391424000⟩
theorem fY112_61bhh:Front rootY112_61 vY112_61 tY112_61bhh 111 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY112_61bhh:Back rootY112_61 tY112_61bhh 21 2 15:=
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
theorem checkY112_61 (ha:Ray a):PairCheck rootY112_61 vY112_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY112_61 112 61 z ≤ dot vY112_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 112 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY112_61a :x.j ≤ 30
    · exact pair fY112_61al gY112_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY112_61ah :x.j ≤ 45
      · exact pair fY112_61ahl gY112_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY112_61ahh gY112_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY112_61b :x.j ≤ 30
    · by_cases hY112_61bl :x.j ≤ 16
      · exact pair fY112_61bll gY112_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY112_61blh gY112_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY112_61bh :x.j ≤ 45
      · exact pair fY112_61bhl gY112_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY112_61bhh gY112_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY112_61:Packing rootY112_61 vY112_61:=
  ⟨checkY112_61 (Or.inl rfl),checkY112_61 (Or.inr (Or.inl rfl)),checkY112_61 (Or.inr (Or.inr rfl))⟩
def tY112_61:Pass86.Tag:=⟨rootY112_61,vY112_61,by decide,by decide,packY112_61⟩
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
def vY142_60:Shape:= ⟨775410476692817203200,4171778453952323942400,95440034662917120000⟩
def rootY142_60:Shape:= ⟨142,60,18⟩
def tY142_60al:Shape:= ⟨12893472024686557867,131700471988128989867,191559088000820906667⟩
theorem fY142_60al:Front rootY142_60 vY142_60 tY142_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY142_60al:Back rootY142_60 tY142_60al 113 2 54:=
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
def tY142_60ah:Shape:= ⟨6446967820480750934,153150166293969715200,237991422667387392000⟩
theorem fY142_60ah:Front rootY142_60 vY142_60 tY142_60ah 90 31 58:=
  (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY142_60ah:Back rootY142_60 tY142_60ah 141 2 29:=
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
def tY142_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY142_60b:Front rootY142_60 vY142_60 tY142_60b 141 2 58:=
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
theorem gY142_60b:Back rootY142_60 tY142_60b 51 2 58:=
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
theorem checkY142_60 (ha:Ray a):PairCheck rootY142_60 vY142_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY142_60 142 60 z ≤ dot vY142_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY142_60a :x.j ≤ 30
    · exact pair fY142_60al gY142_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY142_60ah gY142_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY142_60b gY142_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY142_60:Packing rootY142_60 vY142_60:=
  ⟨checkY142_60 (Or.inl rfl),checkY142_60 (Or.inr (Or.inl rfl)),checkY142_60 (Or.inr (Or.inr rfl))⟩
def tY142_60:Pass86.Tag:=⟨rootY142_60,vY142_60,by decide,by decide,packY142_60⟩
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
def vY110_61:Shape:= ⟨803131929706738176000,3384384584879531980800,39519653611528396800⟩
def rootY110_61:Shape:= ⟨110,61,19⟩
def tY110_61al:Shape:= ⟨12893472024686557867,116458536031665373867,168637636456695876267⟩
theorem fY110_61al:Front rootY110_61 vY110_61 tY110_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY110_61al:Back rootY110_61 tY110_61al 97 2 54:=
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
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY110_61ahl:Shape:= ⟨7163232505033175040,118636067035441152000,184507757517788467200⟩
theorem fY110_61ahl:Front rootY110_61 vY110_61 tY110_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY110_61ahl:Back rootY110_61 tY110_61ahl 109 2 30:=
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
def tY110_61ahh:Shape:= ⟨3582031125505044480,118636067035441152000,184507757517788467200⟩
theorem fY110_61ahh:Front rootY110_61 vY110_61 tY110_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY110_61ahh:Back rootY110_61 tY110_61ahh 109 2 15:=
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
def tY110_61bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY110_61bll:Front rootY110_61 vY110_61 tY110_61bll 109 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY110_61bll:Back rootY110_61 tY110_61bll 19 2 47:=
  (Back.join 24
    (Back.join 13
    (Back.join 7
    (back (by unfold Three; decide +kernel))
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
def tY110_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY110_61blh:Front rootY110_61 vY110_61 tY110_61blh 109 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY110_61blh:Back rootY110_61 tY110_61blh 19 2 44:=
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
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY110_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY110_61bhl:Front rootY110_61 vY110_61 tY110_61bhl 109 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY110_61bhl:Back rootY110_61 tY110_61bhl 19 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY110_61bhh:Shape:= ⟨3582031125505044480,23658081347306065920,34267493987846522880⟩
theorem fY110_61bhh:Front rootY110_61 vY110_61 tY110_61bhh 109 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY110_61bhh:Back rootY110_61 tY110_61bhh 19 2 15:=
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
theorem checkY110_61 (ha:Ray a):PairCheck rootY110_61 vY110_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY110_61 110 61 z ≤ dot vY110_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 110 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY110_61a :x.j ≤ 30
    · exact pair fY110_61al gY110_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY110_61ah :x.j ≤ 45
      · exact pair fY110_61ahl gY110_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY110_61ahh gY110_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY110_61b :x.j ≤ 30
    · by_cases hY110_61bl :x.j ≤ 16
      · exact pair fY110_61bll gY110_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY110_61blh gY110_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY110_61bh :x.j ≤ 45
      · exact pair fY110_61bhl gY110_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY110_61bhh gY110_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY110_61:Packing rootY110_61 vY110_61:=
  ⟨checkY110_61 (Or.inl rfl),checkY110_61 (Or.inr (Or.inl rfl)),checkY110_61 (Or.inr (Or.inr rfl))⟩
def tY110_61:Pass86.Tag:=⟨rootY110_61,vY110_61,by decide,by decide,packY110_61⟩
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
def vY109_61:Shape:= ⟨803131929706738176000,3356786630544467558400,39223256092412313600⟩
def rootY109_61:Shape:= ⟨109,61,19⟩
def tY109_61al:Shape:= ⟨12893472024686557867,115505915034386397867,167205045735188061867⟩
theorem fY109_61al:Front rootY109_61 vY109_61 tY109_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY109_61al:Back rootY109_61 tY109_61al 96 2 54:=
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
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY109_61ahl:Shape:= ⟨7163232505033175040,117557501433612134400,182836392981863500800⟩
theorem fY109_61ahl:Front rootY109_61 vY109_61 tY109_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY109_61ahl:Back rootY109_61 tY109_61ahl 108 2 30:=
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
def tY109_61ahh:Shape:= ⟨3582031125505044480,117557501433612134400,182836392981863500800⟩
theorem fY109_61ahh:Front rootY109_61 vY109_61 tY109_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY109_61ahh:Back rootY109_61 tY109_61ahh 108 2 15:=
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
def tY109_61bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY109_61bl:Front rootY109_61 vY109_61 tY109_61bl 108 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY109_61bl:Back rootY109_61 tY109_61bl 18 2 54:=
  (Back.join 28
    (Back.join 15
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (Back.join 48
    (Back.join 45
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY109_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY109_61bhl:Front rootY109_61 vY109_61 tY109_61bhl 108 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY109_61bhl:Back rootY109_61 tY109_61bhl 18 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY109_61bhh:Shape:= ⟨3582031125505044480,23006005967562178560,33280598782291230720⟩
theorem fY109_61bhh:Front rootY109_61 vY109_61 tY109_61bhh 108 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY109_61bhh:Back rootY109_61 tY109_61bhh 18 2 15:=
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
theorem checkY109_61 (ha:Ray a):PairCheck rootY109_61 vY109_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY109_61 109 61 z ≤ dot vY109_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 109 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY109_61a :x.j ≤ 30
    · exact pair fY109_61al gY109_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY109_61ah :x.j ≤ 45
      · exact pair fY109_61ahl gY109_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY109_61ahh gY109_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY109_61b :x.j ≤ 30
    · exact pair fY109_61bl gY109_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY109_61bh :x.j ≤ 45
      · exact pair fY109_61bhl gY109_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY109_61bhh gY109_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY109_61:Packing rootY109_61 vY109_61:=
  ⟨checkY109_61 (Or.inl rfl),checkY109_61 (Or.inr (Or.inl rfl)),checkY109_61 (Or.inr (Or.inr rfl))⟩
def tY109_61:Pass86.Tag:=⟨rootY109_61,vY109_61,by decide,by decide,packY109_61⟩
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
def vY108_61:Shape:= ⟨803131929706738176000,3329188676209403136000,38926858573296230400⟩
def rootY108_61:Shape:= ⟨108,61,19⟩
def tY108_61al:Shape:= ⟨12893472024686557867,115505915034386397867,167205045735188061867⟩
theorem fY108_61al:Front rootY108_61 vY108_61 tY108_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY108_61al:Back rootY108_61 tY108_61al 96 2 54:=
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
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY108_61ahl:Shape:= ⟨7163232505033175040,116478935831783116800,181165028445938534400⟩
theorem fY108_61ahl:Front rootY108_61 vY108_61 tY108_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY108_61ahl:Back rootY108_61 tY108_61ahl 107 2 30:=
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
def tY108_61ahh:Shape:= ⟨3582031125505044480,116478935831783116800,181165028445938534400⟩
theorem fY108_61ahh:Front rootY108_61 vY108_61 tY108_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY108_61ahh:Back rootY108_61 tY108_61ahh 107 2 15:=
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
def tY108_61bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY108_61bl:Front rootY108_61 vY108_61 tY108_61bl 107 2 30:=
  (Front.join 16
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY108_61bl:Back rootY108_61 tY108_61bl 17 2 51:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (back (by unfold Three; decide +kernel))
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
def tY108_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY108_61bhl:Front rootY108_61 vY108_61 tY108_61bhl 107 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY108_61bhl:Back rootY108_61 tY108_61bhl 17 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY108_61bhh:Shape:= ⟨3582031125505044480,23006005967562178560,33280598782291230720⟩
theorem fY108_61bhh:Front rootY108_61 vY108_61 tY108_61bhh 107 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY108_61bhh:Back rootY108_61 tY108_61bhh 17 2 15:=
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
theorem checkY108_61 (ha:Ray a):PairCheck rootY108_61 vY108_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY108_61 108 61 z ≤ dot vY108_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 108 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY108_61a :x.j ≤ 30
    · exact pair fY108_61al gY108_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY108_61ah :x.j ≤ 45
      · exact pair fY108_61ahl gY108_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY108_61ahh gY108_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY108_61b :x.j ≤ 30
    · exact pair fY108_61bl gY108_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY108_61bh :x.j ≤ 45
      · exact pair fY108_61bhl gY108_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY108_61bhh gY108_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY108_61:Packing rootY108_61 vY108_61:=
  ⟨checkY108_61 (Or.inl rfl),checkY108_61 (Or.inr (Or.inl rfl)),checkY108_61 (Or.inr (Or.inr rfl))⟩
def tY108_61:Pass86.Tag:=⟨rootY108_61,vY108_61,by decide,by decide,packY108_61⟩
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
def vY141_60:Shape:= ⟨775410476692817203200,4144723895972360908800,94946038469218713600⟩
def rootY141_60:Shape:= ⟨141,60,18⟩
def tY141_60al:Shape:= ⟨12893472024686557867,130747850990850013867,190126497279313092267⟩
theorem fY141_60al:Front rootY141_60 vY141_60 tY141_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY141_60al:Back rootY141_60 tY141_60al 112 2 54:=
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
def tY141_60ah:Shape:= ⟨6446967820480750934,152071600692140697600,236320058131462425600⟩
theorem fY141_60ah:Front rootY141_60 vY141_60 tY141_60ah 90 31 58:=
  (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY141_60ah:Back rootY141_60 tY141_60ah 140 2 29:=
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
def tY141_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY141_60b:Front rootY141_60 vY141_60 tY141_60b 140 2 58:=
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
theorem gY141_60b:Back rootY141_60 tY141_60b 50 2 58:=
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
theorem checkY141_60 (ha:Ray a):PairCheck rootY141_60 vY141_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY141_60 141 60 z ≤ dot vY141_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY141_60a :x.j ≤ 30
    · exact pair fY141_60al gY141_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY141_60ah gY141_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY141_60b gY141_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY141_60:Packing rootY141_60 vY141_60:=
  ⟨checkY141_60 (Or.inl rfl),checkY141_60 (Or.inr (Or.inl rfl)),checkY141_60 (Or.inr (Or.inr rfl))⟩
def tY141_60:Pass86.Tag:=⟨rootY141_60,vY141_60,by decide,by decide,packY141_60⟩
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
def vY146_61:Shape:= ⟨803131929706738176000,4377910940941851187200,50189964299707392000⟩
def rootY146_61:Shape:= ⟨146,61,19⟩
def tY146_61al:Shape:= ⟨12893472024686557867,133605713982686941867,194535944733338265600⟩
theorem fY146_61al:Front rootY146_61 vY146_61 tY146_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY146_61al:Back rootY146_61 tY146_61al 115 2 54:=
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
def tY146_61ahl:Shape:= ⟨7163232505033175040,148835903886653644800,231305964523687526400⟩
theorem fY146_61ahl:Front rootY146_61 vY146_61 tY146_61ahl 90 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61ahl:Back rootY146_61 tY146_61ahl 137 2 30:=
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
def tY146_61ahh:Shape:= ⟨3582031125505044480,157464428701285785600,244676880811087257600⟩
theorem fY146_61ahh:Front rootY146_61 vY146_61 tY146_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY146_61ahh:Back rootY146_61 tY146_61ahh 145 2 15:=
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
def tY146_61blll:Shape:= ⟨12177185803092841412,75036833353753280753,106727699664542271248⟩
theorem fY146_61blll:Front rootY146_61 vY146_61 tY146_61blll 145 2 9:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61blll:Back rootY146_61 tY146_61blll 55 2 51:=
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
def tY146_61bllh:Shape:= ⟨12177185803092841412,75036833353753280753,106727699664542271248⟩
theorem fY146_61bllh:Front rootY146_61 vY146_61 tY146_61bllh 145 10 16:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61bllh:Back rootY146_61 tY146_61bllh 55 2 51:=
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
def tY146_61blh:Shape:= ⟨10028334830112153600,70791716536679138743,101504501767435776000⟩
theorem fY146_61blh:Front rootY146_61 vY146_61 tY146_61blh 145 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61blh:Back rootY146_61 tY146_61blh 55 2 44:=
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
def tY146_61bhl:Shape:= ⟨7163232505033175040,65088492130527160320,94541000495979878400⟩
theorem fY146_61bhl:Front rootY146_61 vY146_61 tY146_61bhl 145 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61bhl:Back rootY146_61 tY146_61bhl 55 2 30:=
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
def tY146_61bhhl:Shape:= ⟨3582031125505044480,60393524536674201600,94254072577840281600⟩
theorem fY146_61bhhl:Front rootY146_61 vY146_61 tY146_61bhhl 145 46 52:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61bhhl:Back rootY146_61 tY146_61bhhl 55 2 15:=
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
def tY146_61bhhhl:Shape:= ⟨1433969331251712000,60393524536674201600,94254072577840281600⟩
theorem fY146_61bhhhl:Front rootY146_61 vY146_61 tY146_61bhhhl 145 53 56:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61bhhhl:Back rootY146_61 tY146_61bhhhl 55 2 8:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
def tY146_61bhhhhlla:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fY146_61bhhhhlla:Front rootY146_61 vY146_61 tY146_61bhhhhlla 118 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61bhhhhlla:Back rootY146_61 tY146_61bhhhhlla 55 2 4:=
  (back (by unfold Three; decide +kernel))
def tY146_61bhhhhllb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fY146_61bhhhhllb:Front rootY146_61 vY146_61 tY146_61bhhhhllb 145 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61bhhhhllb:Back rootY146_61 tY146_61bhhhhllb 27 2 4:=
  (back (by unfold Three; decide +kernel))
def tY146_61bhhhhlh:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fY146_61bhhhhlh:Front rootY146_61 vY146_61 tY146_61bhhhhlh 145 58 58:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61bhhhhlh:Back rootY146_61 tY146_61bhhhhlh 55 2 3:=
  (back (by unfold Three; decide +kernel))
def tY146_61bhhhhh:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fY146_61bhhhhh:Front rootY146_61 vY146_61 tY146_61bhhhhh 145 59 59:=
  (front (by unfold Three; decide +kernel))
theorem gY146_61bhhhhh:Back rootY146_61 tY146_61bhhhhh 55 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY146_61 (ha:Ray a):PairCheck rootY146_61 vY146_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY146_61 146 61 z ≤ dot vY146_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY146_61a :x.j ≤ 30
    · exact pair fY146_61al gY146_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY146_61ah :x.j ≤ 45
      · exact pair fY146_61ahl gY146_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY146_61ahh gY146_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY146_61b :x.j ≤ 30
    · by_cases hY146_61bl :x.j ≤ 16
      · by_cases hY146_61bll :x.j ≤ 9
        · exact pair fY146_61blll gY146_61blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY146_61bllh gY146_61bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY146_61blh gY146_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY146_61bh :x.j ≤ 45
      · exact pair fY146_61bhl gY146_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY146_61bhh :x.j ≤ 52
        · exact pair fY146_61bhhl gY146_61bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY146_61bhhh :x.j ≤ 56
          · exact pair fY146_61bhhhl gY146_61bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY146_61bhhhh :x.j ≤ 58
            · by_cases hY146_61bhhhhl :x.j ≤ 57
              · by_cases hY146_61bhhhhll :x.b ≤ 118
                · exact pair fY146_61bhhhhlla gY146_61bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY146_61bhhhhllb gY146_61bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY146_61bhhhhlh gY146_61bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY146_61bhhhhh gY146_61bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY146_61:Packing rootY146_61 vY146_61:=
  ⟨checkY146_61 (Or.inl rfl),checkY146_61 (Or.inr (Or.inl rfl)),checkY146_61 (Or.inr (Or.inr rfl))⟩
def tY146_61:Pass86.Tag:=⟨rootY146_61,vY146_61,by decide,by decide,packY146_61⟩
end
end Koala6979.Solve12.Packs
