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
def vY146_59:Shape:= ⟨748578217221759283200,4206189455304337152000,72592699740513638400⟩
def rootY146_59:Shape:= ⟨146,59,18⟩
def tY146_59al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fY146_59al:Front rootY146_59 vY146_59 tY146_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY146_59al:Back rootY146_59 tY146_59al 113 2 53:=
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
def tY146_59ah:Shape:= ⟨6446967820480750934,157464428701285785600,244676880811087257600⟩
theorem fY146_59ah:Front rootY146_59 vY146_59 tY146_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY146_59ah:Back rootY146_59 tY146_59ah 145 2 29:=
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
def tY146_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY146_59bl:Front rootY146_59 vY146_59 tY146_59bl 145 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY146_59bl:Back rootY146_59 tY146_59bl 55 2 57:=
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
def tY146_59bh:Shape:= ⟨6446967820480750934,63648158904963310934,94254072577840281600⟩
theorem fY146_59bh:Front rootY146_59 vY146_59 tY146_59bh 145 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY146_59bh:Back rootY146_59 tY146_59bh 55 2 29:=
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
theorem checkY146_59 (ha:Ray a):PairCheck rootY146_59 vY146_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY146_59 146 59 z ≤ dot vY146_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY146_59a :x.j ≤ 29
    · exact pair fY146_59al gY146_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY146_59ah gY146_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY146_59b :x.j ≤ 29
    · exact pair fY146_59bl gY146_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY146_59bh gY146_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY146_59:Packing rootY146_59 vY146_59:=
  ⟨checkY146_59 (Or.inl rfl),checkY146_59 (Or.inr (Or.inl rfl)),checkY146_59 (Or.inr (Or.inr rfl))⟩
def tY146_59:Pass86.Tag:=⟨rootY146_59,vY146_59,by decide,by decide,packY146_59⟩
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
def vY143_58:Shape:= ⟨722190554768511590400,4053219237376755148800,49597169261475225600⟩
def rootY143_58:Shape:= ⟨143,58,18⟩
def tY143_58al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fY143_58al:Front rootY143_58 vY143_58 tY143_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY143_58al:Back rootY143_58 tY143_58al 112 2 53:=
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
def tY143_58ah:Shape:= ⟨6446967820480750934,154228731895798732800,239662787203312358400⟩
theorem fY143_58ah:Front rootY143_58 vY143_58 tY143_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY143_58ah:Back rootY143_58 tY143_58ah 142 2 28:=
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
def tY143_58blll:Shape:= ⟨11460900703220025600,70766768854184140800,100688827366015104000⟩
theorem fY143_58blll:Front rootY143_58 vY143_58 tY143_58blll 142 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58blll:Back rootY143_58 tY143_58blll 52 2 49:=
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
def tY143_58bllh:Shape:= ⟨11460900703220025600,70766768854184140800,100688827366015104000⟩
theorem fY143_58bllh:Front rootY143_58 vY143_58 tY143_58bllh 142 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58bllh:Back rootY143_58 tY143_58bllh 52 2 49:=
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
def tY143_58blh:Shape:= ⟨10028334830112153600,67935944341872713143,97206729319381500343⟩
theorem fY143_58blh:Front rootY143_58 vY143_58 tY143_58blh 142 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58blh:Back rootY143_58 tY143_58blh 52 2 42:=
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
def tY143_58bhl:Shape:= ⟨6446967820480750934,60797613702733141334,89239978970065382400⟩
theorem fY143_58bhl:Front rootY143_58 vY143_58 tY143_58bhl 142 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58bhl:Back rootY143_58 tY143_58bhl 52 2 28:=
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
def tY143_58bhhl:Shape:= ⟨2865873228782361600,57157827731187148800,89239978970065382400⟩
theorem fY143_58bhhl:Front rootY143_58 vY143_58 tY143_58bhhl 142 44 50:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58bhhl:Back rootY143_58 tY143_58bhhl 52 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY143_58bhhhl:Shape:= ⟨1433969331251712000,57157827731187148800,89239978970065382400⟩
theorem fY143_58bhhhl:Front rootY143_58 vY143_58 tY143_58bhhhl 142 51 53:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58bhhhl:Back rootY143_58 tY143_58bhhhl 52 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY143_58bhhhhlla:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_58bhhhhlla:Front rootY143_58 vY143_58 tY143_58bhhhhlla 116 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58bhhhhlla:Back rootY143_58 tY143_58bhhhhlla 52 2 4:=
  (back (by unfold Three; decide +kernel))
def tY143_58bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fY143_58bhhhhllb:Front rootY143_58 vY143_58 tY143_58bhhhhllb 142 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58bhhhhllb:Back rootY143_58 tY143_58bhhhhllb 26 2 4:=
  (back (by unfold Three; decide +kernel))
def tY143_58bhhhhlh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_58bhhhhlh:Front rootY143_58 vY143_58 tY143_58bhhhhlh 142 55 55:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58bhhhhlh:Back rootY143_58 tY143_58bhhhhlh 52 2 3:=
  (back (by unfold Three; decide +kernel))
def tY143_58bhhhhh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_58bhhhhh:Front rootY143_58 vY143_58 tY143_58bhhhhh 142 56 56:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58bhhhhh:Back rootY143_58 tY143_58bhhhhh 52 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY143_58 (ha:Ray a):PairCheck rootY143_58 vY143_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY143_58 143 58 z ≤ dot vY143_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY143_58a :x.j ≤ 29
    · exact pair fY143_58al gY143_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY143_58ah gY143_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY143_58b :x.j ≤ 29
    · by_cases hY143_58bl :x.j ≤ 15
      · by_cases hY143_58bll :x.j ≤ 8
        · exact pair fY143_58blll gY143_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY143_58bllh gY143_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_58blh gY143_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY143_58bh :x.j ≤ 43
      · exact pair fY143_58bhl gY143_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY143_58bhh :x.j ≤ 50
        · exact pair fY143_58bhhl gY143_58bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY143_58bhhh :x.j ≤ 53
          · exact pair fY143_58bhhhl gY143_58bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY143_58bhhhh :x.j ≤ 55
            · by_cases hY143_58bhhhhl :x.j ≤ 54
              · by_cases hY143_58bhhhhll :x.b ≤ 116
                · exact pair fY143_58bhhhhlla gY143_58bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY143_58bhhhhllb gY143_58bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY143_58bhhhhlh gY143_58bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY143_58bhhhhh gY143_58bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY143_58:Packing rootY143_58 vY143_58:=
  ⟨checkY143_58 (Or.inl rfl),checkY143_58 (Or.inr (Or.inl rfl)),checkY143_58 (Or.inr (Or.inr rfl))⟩
def tY143_58:Pass86.Tag:=⟨rootY143_58,vY143_58,by decide,by decide,packY143_58⟩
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
def vY149_56:Shape:= ⟨670502023064976384000,4036859746339992422400,74173487166142617600⟩
def rootY149_56:Shape:= ⟨149,56,17⟩
def tY149_56al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fY149_56al:Front rootY149_56 vY149_56 tY149_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY149_56al:Back rootY149_56 tY149_56al 113 2 52:=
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
def tY149_56ah:Shape:= ⟨6446967820480750934,160700125506772838400,249690974418862156800⟩
theorem fY149_56ah:Front rootY149_56 vY149_56 tY149_56ah 90 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY149_56ah:Back rootY149_56 tY149_56ah 148 2 27:=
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
def tY149_56bl:Shape:= ⟨12177185803092841412,77894265887378046495,111025471887439709365⟩
theorem fY149_56bl:Front rootY149_56 vY149_56 tY149_56bl 148 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY149_56bl:Back rootY149_56 tY149_56bl 58 2 54:=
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
def tY149_56bh:Shape:= ⟨6446967820480750934,66498704107193480534,99268166185615180800⟩
theorem fY149_56bh:Front rootY149_56 vY149_56 tY149_56bh 148 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY149_56bh:Back rootY149_56 tY149_56bh 58 2 27:=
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
theorem checkY149_56 (ha:Ray a):PairCheck rootY149_56 vY149_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY149_56 149 56 z ≤ dot vY149_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY149_56a :x.j ≤ 28
    · exact pair fY149_56al gY149_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY149_56ah gY149_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY149_56b :x.j ≤ 28
    · exact pair fY149_56bl gY149_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY149_56bh gY149_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY149_56:Packing rootY149_56 vY149_56:=
  ⟨checkY149_56 (Or.inl rfl),checkY149_56 (Or.inr (Or.inl rfl)),checkY149_56 (Or.inr (Or.inr rfl))⟩
def tY149_56:Pass86.Tag:=⟨rootY149_56,vY149_56,by decide,by decide,packY149_56⟩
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
def vY146_56:Shape:= ⟨670502023064976384000,3961327634625699532800,72987896596920883200⟩
def rootY146_56:Shape:= ⟨146,56,17⟩
def tY146_56al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fY146_56al:Front rootY146_56 vY146_56 tY146_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY146_56al:Back rootY146_56 tY146_56al 112 2 52:=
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
def tY146_56ah:Shape:= ⟨6446967820480750934,157464428701285785600,244676880811087257600⟩
theorem fY146_56ah:Front rootY146_56 vY146_56 tY146_56ah 90 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY146_56ah:Back rootY146_56 tY146_56ah 145 2 27:=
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
def tY146_56bl:Shape:= ⟨12177185803092841412,75036833353753280753,106727699664542271248⟩
theorem fY146_56bl:Front rootY146_56 vY146_56 tY146_56bl 145 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY146_56bl:Back rootY146_56 tY146_56bl 55 2 54:=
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
def tY146_56bh:Shape:= ⟨6446967820480750934,63648158904963310934,94254072577840281600⟩
theorem fY146_56bh:Front rootY146_56 vY146_56 tY146_56bh 145 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY146_56bh:Back rootY146_56 tY146_56bh 55 2 27:=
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
theorem checkY146_56 (ha:Ray a):PairCheck rootY146_56 vY146_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY146_56 146 56 z ≤ dot vY146_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY146_56a :x.j ≤ 28
    · exact pair fY146_56al gY146_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY146_56ah gY146_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY146_56b :x.j ≤ 28
    · exact pair fY146_56bl gY146_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY146_56bh gY146_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY146_56:Packing rootY146_56 vY146_56:=
  ⟨checkY146_56 (Or.inl rfl),checkY146_56 (Or.inr (Or.inl rfl)),checkY146_56 (Or.inr (Or.inr rfl))⟩
def tY146_56:Pass86.Tag:=⟨rootY146_56,vY146_56,by decide,by decide,packY146_56⟩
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
def vY142_57:Shape:= ⟨695901692145312460800,3931930699641212774400,95934030856615526400⟩
def rootY142_57:Shape:= ⟨142,57,17⟩
def tY142_57al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fY142_57al:Front rootY142_57 vY142_57 tY142_57al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY142_57al:Back rootY142_57 tY142_57al 110 2 52:=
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
def tY142_57ah:Shape:= ⟨6446967820480750934,153150166293969715200,237991422667387392000⟩
theorem fY142_57ah:Front rootY142_57 vY142_57 tY142_57ah 90 29 55:=
  (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY142_57ah:Back rootY142_57 tY142_57ah 141 2 28:=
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
def tY142_57b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY142_57b:Front rootY142_57 vY142_57 tY142_57b 141 2 55:=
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
theorem gY142_57b:Back rootY142_57 tY142_57b 51 2 55:=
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
theorem checkY142_57 (ha:Ray a):PairCheck rootY142_57 vY142_57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY142_57 142 57 z ≤ dot vY142_57 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY142_57a :x.j ≤ 28
    · exact pair fY142_57al gY142_57al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY142_57ah gY142_57ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY142_57b gY142_57b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY142_57:Packing rootY142_57 vY142_57:=
  ⟨checkY142_57 (Or.inl rfl),checkY142_57 (Or.inr (Or.inl rfl)),checkY142_57 (Or.inr (Or.inr rfl))⟩
def tY142_57:Pass86.Tag:=⟨rootY142_57,vY142_57,by decide,by decide,packY142_57⟩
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
def vY133_56:Shape:= ⟨670502023064976384000,3634021817197097011200,67850337463626700800⟩
def rootY133_56:Shape:= ⟨133,56,17⟩
def tY133_56al:Shape:= ⟨12177185803092841412,122660708914166043106,178357236712832906542⟩
theorem fY133_56al:Front rootY133_56 vY133_56 tY133_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY133_56al:Back rootY133_56 tY133_56al 105 2 52:=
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
def tY133_56ah:Shape:= ⟨6446967820480750934,143443075877508556800,222949141844062694400⟩
theorem fY133_56ah:Front rootY133_56 vY133_56 tY133_56ah 90 29 54:=
  (Front.join 41
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY133_56ah:Back rootY133_56 tY133_56ah 132 2 27:=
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
def tY133_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY133_56bl:Front rootY133_56 vY133_56 tY133_56bl 132 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY133_56bl:Back rootY133_56 tY133_56bl 42 2 54:=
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
def tY133_56bh:Shape:= ⟨6446967820480750934,51295796361965909334,74176698721570440534⟩
theorem fY133_56bh:Front rootY133_56 vY133_56 tY133_56bh 132 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY133_56bh:Back rootY133_56 tY133_56bh 42 2 27:=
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
theorem checkY133_56 (ha:Ray a):PairCheck rootY133_56 vY133_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY133_56 133 56 z ≤ dot vY133_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY133_56a :x.j ≤ 28
    · exact pair fY133_56al gY133_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY133_56ah gY133_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY133_56b :x.j ≤ 28
    · exact pair fY133_56bl gY133_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY133_56bh gY133_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY133_56:Packing rootY133_56 vY133_56:=
  ⟨checkY133_56 (Or.inl rfl),checkY133_56 (Or.inr (Or.inl rfl)),checkY133_56 (Or.inr (Or.inr rfl))⟩
def tY133_56:Pass86.Tag:=⟨rootY133_56,vY133_56,by decide,by decide,packY133_56⟩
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
def vY132_54:Shape:= ⟨620690678769973248000,3452239259593699737600,91488065113329868800⟩
def rootY132_54:Shape:= ⟨132,54,16⟩
def tY132_54al:Shape:= ⟨11460900703220025600,119334889412497555200,174479570302238668800⟩
theorem fY132_54al:Front rootY132_54 vY132_54 tY132_54al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY132_54al:Back rootY132_54 tY132_54al 103 2 51:=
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
def tY132_54ah:Shape:= ⟨5730710763630451200,142364510275679539200,221277777308137728000⟩
theorem fY132_54ah:Front rootY132_54 vY132_54 tY132_54ah 90 28 52:=
  (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY132_54ah:Back rootY132_54 tY132_54ah 131 2 26:=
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
def tY132_54b:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY132_54b:Front rootY132_54 vY132_54 tY132_54b 131 2 52:=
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
theorem gY132_54b:Back rootY132_54 tY132_54b 41 2 52:=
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
theorem checkY132_54 (ha:Ray a):PairCheck rootY132_54 vY132_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY132_54 132 54 z ≤ dot vY132_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY132_54a :x.j ≤ 27
    · exact pair fY132_54al gY132_54al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY132_54ah gY132_54ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY132_54b gY132_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY132_54:Packing rootY132_54 vY132_54:=
  ⟨checkY132_54 (Or.inl rfl),checkY132_54 (Or.inr (Or.inl rfl)),checkY132_54 (Or.inr (Or.inr rfl))⟩
def tY132_54:Pass86.Tag:=⟨rootY132_54,vY132_54,by decide,by decide,packY132_54⟩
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
def vY145_57:Shape:= ⟨695901692145312460800,4008796602408936345600,97416019437710745600⟩
def rootY145_57:Shape:= ⟨145,57,17⟩
def tY145_57al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fY145_57al:Front rootY145_57 vY145_57 tY145_57al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY145_57al:Back rootY145_57 tY145_57al 111 2 52:=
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
def tY145_57ah:Shape:= ⟨6446967820480750934,156385863099456768000,243005516275162291200⟩
theorem fY145_57ah:Front rootY145_57 vY145_57 tY145_57ah 90 29 55:=
  (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY145_57ah:Back rootY145_57 tY145_57ah 144 2 28:=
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
def tY145_57b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY145_57b:Front rootY145_57 vY145_57 tY145_57b 144 2 55:=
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
theorem gY145_57b:Back rootY145_57 tY145_57b 54 2 55:=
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
theorem checkY145_57 (ha:Ray a):PairCheck rootY145_57 vY145_57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY145_57 145 57 z ≤ dot vY145_57 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY145_57a :x.j ≤ 28
    · exact pair fY145_57al gY145_57al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY145_57ah gY145_57ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY145_57b gY145_57b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY145_57:Packing rootY145_57 vY145_57:=
  ⟨checkY145_57 (Or.inl rfl),checkY145_57 (Or.inr (Or.inl rfl)),checkY145_57 (Or.inr (Or.inr rfl))⟩
def tY145_57:Pass86.Tag:=⟨rootY145_57,vY145_57,by decide,by decide,packY145_57⟩
end
end Koala6979.Solve12.Packs
