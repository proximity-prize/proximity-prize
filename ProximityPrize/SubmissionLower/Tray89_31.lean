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
def vY100_60:Shape:= ⟨775410476692817203200,3035487018793876531200,74692194527584051200⟩
def rootY100_60:Shape:= ⟨100,60,18⟩
def tY100_60al:Shape:= ⟨12893472024686557867,111695431045270493867,161474682849156804267⟩
theorem fY100_60al:Front rootY100_60 vY100_60 tY100_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 13
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (Front.join 27
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY100_60al:Back rootY100_60 tY100_60al 92 2 54:=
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
def tY100_60ah:Shape:= ⟨6446967820480750934,107850411017150976000,167794112158538803200⟩
theorem fY100_60ah:Front rootY100_60 vY100_60 tY100_60ah 90 31 58:=
  (Front.join 44
    (Front.join 37
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 41
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 51
    (Front.join 48
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 55
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY100_60ah:Back rootY100_60 tY100_60ah 99 2 29:=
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
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tY100_60b:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fY100_60b:Front rootY100_60 vY100_60 tY100_60b 99 2 58:=
  (Front.join 30
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (Front.join 55
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY100_60b:Back rootY100_60 tY100_60b 9 2 27:=
  (Back.join 14
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 18
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkY100_60 (ha:Ray a):PairCheck rootY100_60 vY100_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY100_60 100 60 z ≤ dot vY100_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 100 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY100_60a :x.j ≤ 30
    · exact pair fY100_60al gY100_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY100_60ah gY100_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY100_60b gY100_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY100_60:Packing rootY100_60 vY100_60:=
  ⟨checkY100_60 (Or.inl rfl),checkY100_60 (Or.inr (Or.inl rfl)),checkY100_60 (Or.inr (Or.inr rfl))⟩
def tY100_60:Pass86.Tag:=⟨rootY100_60,vY100_60,by decide,by decide,packY100_60⟩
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
def vY144_61:Shape:= ⟨803131929706738176000,4322715032271722342400,49597169261475225600⟩
def rootY144_61:Shape:= ⟨144,61,19⟩
def tY144_61al:Shape:= ⟨12893472024686557867,132653092985407965867,192991678722328721067⟩
theorem fY144_61al:Front rootY144_61 vY144_61 tY144_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY144_61al:Back rootY144_61 tY144_61al 114 2 54:=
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
def tY144_61ahl:Shape:= ⟨7163232505033175040,147757338284824627200,229634599987762560000⟩
theorem fY144_61ahl:Front rootY144_61 vY144_61 tY144_61ahl 90 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61ahl:Back rootY144_61 tY144_61ahl 136 2 30:=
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
def tY144_61ahh:Shape:= ⟨3582031125505044480,155307297497627750400,241334151739237324800⟩
theorem fY144_61ahh:Front rootY144_61 vY144_61 tY144_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY144_61ahh:Back rootY144_61 tY144_61ahh 143 2 15:=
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
def tY144_61blll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY144_61blll:Front rootY144_61 vY144_61 tY144_61blll 143 2 9:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61blll:Back rootY144_61 tY144_61blll 53 2 51:=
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY144_61bllh:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY144_61bllh:Front rootY144_61 vY144_61 tY144_61bllh 143 10 16:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61bllh:Back rootY144_61 tY144_61bllh 53 2 51:=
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY144_61blh:Shape:= ⟨10028334830112153600,68887868406808188343,98639320135399592229⟩
theorem fY144_61blh:Front rootY144_61 vY144_61 tY144_61blh 143 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61blh:Back rootY144_61 tY144_61blh 53 2 44:=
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
def tY144_61bhl:Shape:= ⟨7163232505033175040,63187152957092812800,91675818523706695680⟩
theorem fY144_61bhl:Front rootY144_61 vY144_61 tY144_61bhl 143 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61bhl:Back rootY144_61 tY144_61bhl 53 2 30:=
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
def tY144_61bhhl:Shape:= ⟨3582031125505044480,58236393333016166400,90911343505990348800⟩
theorem fY144_61bhhl:Front rootY144_61 vY144_61 tY144_61bhhl 143 46 52:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61bhhl:Back rootY144_61 tY144_61bhhl 53 2 15:=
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
def tY144_61bhhhl:Shape:= ⟨1433969331251712000,58236393333016166400,90911343505990348800⟩
theorem fY144_61bhhhl:Front rootY144_61 vY144_61 tY144_61bhhhl 143 53 56:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61bhhhl:Back rootY144_61 tY144_61bhhhl 53 2 8:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
def tY144_61bhhhhlla:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fY144_61bhhhhlla:Front rootY144_61 vY144_61 tY144_61bhhhhlla 117 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61bhhhhlla:Back rootY144_61 tY144_61bhhhhlla 53 2 4:=
  (back (by unfold Three; decide +kernel))
def tY144_61bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fY144_61bhhhhllb:Front rootY144_61 vY144_61 tY144_61bhhhhllb 143 57 57:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61bhhhhllb:Back rootY144_61 tY144_61bhhhhllb 26 2 4:=
  (back (by unfold Three; decide +kernel))
def tY144_61bhhhhlh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fY144_61bhhhhlh:Front rootY144_61 vY144_61 tY144_61bhhhhlh 143 58 58:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61bhhhhlh:Back rootY144_61 tY144_61bhhhhlh 53 2 3:=
  (back (by unfold Three; decide +kernel))
def tY144_61bhhhhh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fY144_61bhhhhh:Front rootY144_61 vY144_61 tY144_61bhhhhh 143 59 59:=
  (front (by unfold Three; decide +kernel))
theorem gY144_61bhhhhh:Back rootY144_61 tY144_61bhhhhh 53 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY144_61 (ha:Ray a):PairCheck rootY144_61 vY144_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY144_61 144 61 z ≤ dot vY144_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY144_61a :x.j ≤ 30
    · exact pair fY144_61al gY144_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY144_61ah :x.j ≤ 45
      · exact pair fY144_61ahl gY144_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY144_61ahh gY144_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY144_61b :x.j ≤ 30
    · by_cases hY144_61bl :x.j ≤ 16
      · by_cases hY144_61bll :x.j ≤ 9
        · exact pair fY144_61blll gY144_61blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY144_61bllh gY144_61bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY144_61blh gY144_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY144_61bh :x.j ≤ 45
      · exact pair fY144_61bhl gY144_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY144_61bhh :x.j ≤ 52
        · exact pair fY144_61bhhl gY144_61bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY144_61bhhh :x.j ≤ 56
          · exact pair fY144_61bhhhl gY144_61bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY144_61bhhhh :x.j ≤ 58
            · by_cases hY144_61bhhhhl :x.j ≤ 57
              · by_cases hY144_61bhhhhll :x.b ≤ 117
                · exact pair fY144_61bhhhhlla gY144_61bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY144_61bhhhhllb gY144_61bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY144_61bhhhhlh gY144_61bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY144_61bhhhhh gY144_61bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY144_61:Packing rootY144_61 vY144_61:=
  ⟨checkY144_61 (Or.inl rfl),checkY144_61 (Or.inr (Or.inl rfl)),checkY144_61 (Or.inr (Or.inr rfl))⟩
def tY144_61:Pass86.Tag:=⟨rootY144_61,vY144_61,by decide,by decide,packY144_61⟩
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
def vY151_59:Shape:= ⟨748578217221759283200,4339239260115101184000,74568684022549862400⟩
def rootY151_59:Shape:= ⟨151,59,18⟩
def tY151_59al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fY151_59al:Front rootY151_59 vY151_59 tY151_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY151_59al:Back rootY151_59 tY151_59al 116 2 53:=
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
def tY151_59ah:Shape:= ⟨6446967820480750934,162857256710430873600,253033703490712089600⟩
theorem fY151_59ah:Front rootY151_59 vY151_59 tY151_59ah 90 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY151_59ah:Back rootY151_59 tY151_59ah 150 2 29:=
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
def tY151_59bl:Shape:= ⟨12893472024686557867,81211559132343261867,115631779760906743467⟩
theorem fY151_59bl:Front rootY151_59 vY151_59 tY151_59bl 150 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY151_59bl:Back rootY151_59 tY151_59bl 60 2 57:=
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
def tY151_59bh:Shape:= ⟨6446967820480750934,68399067575346926934,102610895257465113600⟩
theorem fY151_59bh:Front rootY151_59 vY151_59 tY151_59bh 150 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY151_59bh:Back rootY151_59 tY151_59bh 60 2 29:=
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
theorem checkY151_59 (ha:Ray a):PairCheck rootY151_59 vY151_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY151_59 151 59 z ≤ dot vY151_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY151_59a :x.j ≤ 29
    · exact pair fY151_59al gY151_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY151_59ah gY151_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY151_59b :x.j ≤ 29
    · exact pair fY151_59bl gY151_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY151_59bh gY151_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY151_59:Packing rootY151_59 vY151_59:=
  ⟨checkY151_59 (Or.inl rfl),checkY151_59 (Or.inr (Or.inl rfl)),checkY151_59 (Or.inr (Or.inr rfl))⟩
def tY151_59:Pass86.Tag:=⟨rootY151_59,vY151_59,by decide,by decide,packY151_59⟩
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
def vY156_50:Shape:= ⟨527242948267907174400,3700876149914671872000,77730258873807820800⟩
def rootY156_50:Shape:= ⟨156,50,15⟩
def tY156_50al:Shape:= ⟨10744616949412290560,126480395608197570560,189521851125563366400⟩
theorem fY156_50al:Front rootY156_50 vY156_50 tY156_50al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY156_50al:Back rootY156_50 tY156_50al 112 2 48:=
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
def tY156_50ah:Shape:= ⟨5730710763630451200,159621559904943820800,248019609882937190400⟩
theorem fY156_50ah:Front rootY156_50 vY156_50 tY156_50ah 90 26 48:=
  (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY156_50ah:Back rootY156_50 tY156_50ah 147 2 24:=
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
def tY156_50bl:Shape:= ⟨10744616949412290560,81730137810186874880,117571439295914086400⟩
theorem fY156_50bl:Front rootY156_50 vY156_50 tY156_50bl 155 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY156_50bl:Back rootY156_50 tY156_50bl 65 2 48:=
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
def tY156_50bh:Shape:= ⟨5730710763630451200,71693375875342963200,110967717937089945600⟩
theorem fY156_50bh:Front rootY156_50 vY156_50 tY156_50bh 155 26 48:=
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
theorem gY156_50bh:Back rootY156_50 tY156_50bh 65 2 24:=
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
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkY156_50 (ha:Ray a):PairCheck rootY156_50 vY156_50 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY156_50 156 50 z ≤ dot vY156_50 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 156 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY156_50a :x.j ≤ 25
    · exact pair fY156_50al gY156_50al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY156_50ah gY156_50ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY156_50b :x.j ≤ 25
    · exact pair fY156_50bl gY156_50bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY156_50bh gY156_50bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY156_50:Packing rootY156_50 vY156_50:=
  ⟨checkY156_50 (Or.inl rfl),checkY156_50 (Or.inr (Or.inl rfl)),checkY156_50 (Or.inr (Or.inr rfl))⟩
def tY156_50:Pass86.Tag:=⟨rootY156_50,vY156_50,by decide,by decide,packY156_50⟩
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
def vY137_51:Shape:= ⟨549777436566799564800,3344601515726377728000,94452042275520307200⟩
def rootY137_51:Shape:= ⟨137,51,15⟩
def tY137_51al:Shape:= ⟨10744616949412290560,117911197306450841600,174479570302238668800⟩
theorem fY137_51al:Front rootY137_51 vY137_51 tY137_51al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY137_51al:Back rootY137_51 tY137_51al 103 2 49:=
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
def tY137_51ah:Shape:= ⟨5730710763630451200,147757338284824627200,229634599987762560000⟩
theorem fY137_51ah:Front rootY137_51 vY137_51 tY137_51ah 90 26 49:=
  (Front.join 37
    (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY137_51ah:Back rootY137_51 tY137_51ah 136 2 25:=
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
def tY137_51b:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY137_51b:Front rootY137_51 vY137_51 tY137_51b 136 2 49:=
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
theorem gY137_51b:Back rootY137_51 tY137_51b 46 2 49:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY137_51 (ha:Ray a):PairCheck rootY137_51 vY137_51 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY137_51 137 51 z ≤ dot vY137_51 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY137_51a :x.j ≤ 25
    · exact pair fY137_51al gY137_51al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY137_51ah gY137_51ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY137_51b gY137_51b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY137_51:Packing rootY137_51 vY137_51:=
  ⟨checkY137_51 (Or.inl rfl),checkY137_51 (Or.inr (Or.inl rfl)),checkY137_51 (Or.inr (Or.inr rfl))⟩
def tY137_51:Pass86.Tag:=⟨rootY137_51,vY137_51,by decide,by decide,packY137_51⟩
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
def vY150_52:Shape:= ⟨573201118408555008000,3738675097143616665600,52264746933519974400⟩
def rootY150_52:Shape:= ⟨150,52,16⟩
def tY150_52all:Shape:= ⟨9312054722513675816,105535891905689277047,157765924942989004800⟩
theorem fY150_52all:Front rootY150_52 vY150_52 tY150_52all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52all:Back rootY150_52 tY150_52all 93 2 39:=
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
def tY150_52alh:Shape:= ⟨8595777129542272000,121227297085978240000,187850486589638400000⟩
theorem fY150_52alh:Front rootY150_52 vY150_52 tY150_52alh 90 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52alh:Back rootY150_52 tY150_52alh 111 2 37:=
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
def tY150_52ah:Shape:= ⟨5730710763630451200,159621559904943820800,248019609882937190400⟩
theorem fY150_52ah:Front rootY150_52 vY150_52 tY150_52ah 90 27 50:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY150_52ah:Back rootY150_52 tY150_52ah 147 2 25:=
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
def tY150_52blllll:Shape:= ⟨10744616949412290560,76017338942355722240,108975894569924034560⟩
theorem fY150_52blllll:Front rootY150_52 vY150_52 tY150_52blllll 149 2 3:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52blllll:Back rootY150_52 tY150_52blllll 59 2 47:=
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
def tY150_52bllllh:Shape:= ⟨11460900703220025600,77432981479835001600,110716962706007529600⟩
theorem fY150_52bllllh:Front rootY150_52 vY150_52 tY150_52bllllh 149 4 5:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52bllllh:Back rootY150_52 tY150_52bllllh 59 2 48:=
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
def tY150_52blllh:Shape:= ⟨10744616949412290560,76017338942355722240,108975894569924034560⟩
theorem fY150_52blllh:Front rootY150_52 vY150_52 tY150_52blllh 149 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52blllh:Back rootY150_52 tY150_52blllh 59 2 46:=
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
def tY150_52bllh:Shape:= ⟨10028334830112153600,74599412796421039543,107234865031508143543⟩
theorem fY150_52bllh:Front rootY150_52 vY150_52 tY150_52bllh 149 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52bllh:Back rootY150_52 tY150_52bllh 59 2 43:=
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
def tY150_52blh:Shape:= ⟨8595777129542272000,71754426070730060800,103752960345346777600⟩
theorem fY150_52blh:Front rootY150_52 vY150_52 tY150_52blh 149 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52blh:Back rootY150_52 tY150_52blh 59 2 37:=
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
    (Back.join 33
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY150_52bhl:Shape:= ⟨5730710763630451200,65995944365686003200,100939530721540147200⟩
theorem fY150_52bhl:Front rootY150_52 vY150_52 tY150_52bhl 149 27 38:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52bhl:Back rootY150_52 tY150_52bhl 59 2 25:=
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
def tY150_52bhhl:Shape:= ⟨2865873228782361600,64707786943990272000,100939530721540147200⟩
theorem fY150_52bhhl:Front rootY150_52 vY150_52 tY150_52bhhl 149 39 44:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52bhhl:Back rootY150_52 tY150_52bhhl 59 2 13:=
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
def tY150_52bhhhl:Shape:= ⟨1433969331251712000,64707786943990272000,100939530721540147200⟩
theorem fY150_52bhhhl:Front rootY150_52 vY150_52 tY150_52bhhhl 149 45 47:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52bhhhl:Back rootY150_52 tY150_52bhhhl 59 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY150_52bhhhhlla:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fY150_52bhhhhlla:Front rootY150_52 vY150_52 tY150_52bhhhhlla 120 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52bhhhhlla:Back rootY150_52 tY150_52bhhhhlla 59 2 4:=
  (back (by unfold Three; decide +kernel))
def tY150_52bhhhhllb:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fY150_52bhhhhllb:Front rootY150_52 vY150_52 tY150_52bhhhhllb 149 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52bhhhhllb:Back rootY150_52 tY150_52bhhhhllb 29 2 4:=
  (back (by unfold Three; decide +kernel))
def tY150_52bhhhhlh:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fY150_52bhhhhlh:Front rootY150_52 vY150_52 tY150_52bhhhhlh 149 49 49:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52bhhhhlh:Back rootY150_52 tY150_52bhhhhlh 59 2 3:=
  (back (by unfold Three; decide +kernel))
def tY150_52bhhhhh:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fY150_52bhhhhh:Front rootY150_52 vY150_52 tY150_52bhhhhh 149 50 50:=
  (front (by unfold Three; decide +kernel))
theorem gY150_52bhhhhh:Back rootY150_52 tY150_52bhhhhh 59 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY150_52 (ha:Ray a):PairCheck rootY150_52 vY150_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY150_52 150 52 z ≤ dot vY150_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY150_52a :x.j ≤ 26
    · by_cases hY150_52al :x.j ≤ 14
      · exact pair fY150_52all gY150_52all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY150_52alh gY150_52alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY150_52ah gY150_52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY150_52b :x.j ≤ 26
    · by_cases hY150_52bl :x.j ≤ 14
      · by_cases hY150_52bll :x.j ≤ 8
        · by_cases hY150_52blll :x.j ≤ 5
          · by_cases hY150_52bllll :x.j ≤ 3
            · exact pair fY150_52blllll gY150_52blllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY150_52bllllh gY150_52bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY150_52blllh gY150_52blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY150_52bllh gY150_52bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY150_52blh gY150_52blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY150_52bh :x.j ≤ 38
      · exact pair fY150_52bhl gY150_52bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY150_52bhh :x.j ≤ 44
        · exact pair fY150_52bhhl gY150_52bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY150_52bhhh :x.j ≤ 47
          · exact pair fY150_52bhhhl gY150_52bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY150_52bhhhh :x.j ≤ 49
            · by_cases hY150_52bhhhhl :x.j ≤ 48
              · by_cases hY150_52bhhhhll :x.b ≤ 120
                · exact pair fY150_52bhhhhlla gY150_52bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY150_52bhhhhllb gY150_52bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY150_52bhhhhlh gY150_52bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY150_52bhhhhh gY150_52bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY150_52:Packing rootY150_52 vY150_52:=
  ⟨checkY150_52 (Or.inl rfl),checkY150_52 (Or.inr (Or.inl rfl)),checkY150_52 (Or.inr (Or.inr rfl))⟩
def tY150_52:Pass86.Tag:=⟨rootY150_52,vY150_52,by decide,by decide,packY150_52⟩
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
def vY130_52:Shape:= ⟨573201118408555008000,3272671433885638809600,46336796551198310400⟩
def rootY130_52:Shape:= ⟨130,52,16⟩
def tY130_52all:Shape:= ⟨9312054722513675816,96019063714446643200,141052279583739340800⟩
theorem fY130_52all:Front rootY130_52 vY130_52 tY130_52all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY130_52all:Back rootY130_52 tY130_52all 83 2 39:=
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
def tY130_52alh:Shape:= ⟨8595777129542272000,111713283429199744000,171136841230388736000⟩
theorem fY130_52alh:Front rootY130_52 vY130_52 tY130_52alh 90 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY130_52alh:Back rootY130_52 tY130_52alh 101 2 37:=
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
def tY130_52ah:Shape:= ⟨5730710763630451200,140207379072021504000,217935048236287795200⟩
theorem fY130_52ah:Front rootY130_52 vY130_52 tY130_52ah 90 27 50:=
  (Front.join 38
    (Front.join 32
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY130_52ah:Back rootY130_52 tY130_52ah 129 2 25:=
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
def tY130_52blll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY130_52blll:Front rootY130_52 vY130_52 tY130_52blll 129 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY130_52blll:Back rootY130_52 tY130_52blll 39 2 45:=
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
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY130_52bllh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY130_52bllh:Front rootY130_52 vY130_52 tY130_52bllh 129 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY130_52bllh:Back rootY130_52 tY130_52bllh 39 2 43:=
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
    (Back.join 33
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY130_52blh:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fY130_52blh:Front rootY130_52 vY130_52 tY130_52blh 129 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY130_52blh:Back rootY130_52 tY130_52blh 39 2 37:=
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 33
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY130_52bh:Shape:= ⟨5730710763630451200,47004506000162803200,68138486203246598400⟩
theorem fY130_52bh:Front rootY130_52 vY130_52 tY130_52bh 129 27 50:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY130_52bh:Back rootY130_52 tY130_52bh 39 2 25:=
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
theorem checkY130_52 (ha:Ray a):PairCheck rootY130_52 vY130_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY130_52 130 52 z ≤ dot vY130_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY130_52a :x.j ≤ 26
    · by_cases hY130_52al :x.j ≤ 14
      · exact pair fY130_52all gY130_52all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_52alh gY130_52alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY130_52ah gY130_52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY130_52b :x.j ≤ 26
    · by_cases hY130_52bl :x.j ≤ 14
      · by_cases hY130_52bll :x.j ≤ 8
        · exact pair fY130_52blll gY130_52blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY130_52bllh gY130_52bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_52blh gY130_52blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY130_52bh gY130_52bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY130_52:Packing rootY130_52 vY130_52:=
  ⟨checkY130_52 (Or.inl rfl),checkY130_52 (Or.inr (Or.inl rfl)),checkY130_52 (Or.inr (Or.inr rfl))⟩
def tY130_52:Pass86.Tag:=⟨rootY130_52,vY130_52,by decide,by decide,packY130_52⟩
end
end Koala6979.Solve12.Packs
