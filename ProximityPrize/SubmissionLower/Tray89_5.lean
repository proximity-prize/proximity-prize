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
def vY128_59:Shape:= ⟨748578217221759283200,3727210157985586636800,65479156325183232000⟩
def rootY128_59:Shape:= ⟨128,59,18⟩
def tY128_59al:Shape:= ⟨12177185803092841412,121708231402957787859,176924645971867093836⟩
theorem fY128_59al:Front rootY128_59 vY128_59 tY128_59al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY128_59al:Back rootY128_59 tY128_59al 104 2 53:=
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
def tY128_59ah:Shape:= ⟨6446967820480750934,138050247868363468800,214592319164437862400⟩
theorem fY128_59ah:Front rootY128_59 vY128_59 tY128_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY128_59ah:Back rootY128_59 tY128_59ah 127 2 29:=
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
def tY128_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY128_59bl:Front rootY128_59 vY128_59 tY128_59bl 127 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY128_59bl:Back rootY128_59 tY128_59bl 37 2 57:=
  (Back.join 29
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 43
    (Back.join 36
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY128_59bh:Shape:= ⟨6446967820480750934,46544887691582293334,67013743460101512534⟩
theorem fY128_59bh:Front rootY128_59 vY128_59 tY128_59bh 127 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY128_59bh:Back rootY128_59 tY128_59bh 37 2 29:=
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
theorem checkY128_59 (ha:Ray a):PairCheck rootY128_59 vY128_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY128_59 128 59 z ≤ dot vY128_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY128_59a :x.j ≤ 29
    · exact pair fY128_59al gY128_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY128_59ah gY128_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY128_59b :x.j ≤ 29
    · exact pair fY128_59bl gY128_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY128_59bh gY128_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY128_59:Packing rootY128_59 vY128_59:=
  ⟨checkY128_59 (Or.inl rfl),checkY128_59 (Or.inr (Or.inl rfl)),checkY128_59 (Or.inr (Or.inr rfl))⟩
def tY128_59:Pass86.Tag:=⟨rootY128_59,vY128_59,by decide,by decide,packY128_59⟩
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
def vY143_59:Shape:= ⟨748578217221759283200,4126359572417878732800,71407109171291904000⟩
def rootY143_59:Shape:= ⟨143,59,18⟩
def tY143_59al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fY143_59al:Front rootY143_59 vY143_59 tY143_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY143_59al:Back rootY143_59 tY143_59al 112 2 53:=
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
def tY143_59ah:Shape:= ⟨6446967820480750934,154228731895798732800,239662787203312358400⟩
theorem fY143_59ah:Front rootY143_59 vY143_59 tY143_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY143_59ah:Back rootY143_59 tY143_59ah 142 2 29:=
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
def tY143_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY143_59bl:Front rootY143_59 vY143_59 tY143_59bl 142 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY143_59bl:Back rootY143_59 tY143_59bl 52 2 57:=
  (Back.join 29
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
    (Back.join 43
    (Back.join 36
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY143_59bh:Shape:= ⟨6446967820480750934,60797613702733141334,89239978970065382400⟩
theorem fY143_59bh:Front rootY143_59 vY143_59 tY143_59bh 142 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY143_59bh:Back rootY143_59 tY143_59bh 52 2 29:=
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
theorem checkY143_59 (ha:Ray a):PairCheck rootY143_59 vY143_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY143_59 143 59 z ≤ dot vY143_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY143_59a :x.j ≤ 29
    · exact pair fY143_59al gY143_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY143_59ah gY143_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY143_59b :x.j ≤ 29
    · exact pair fY143_59bl gY143_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY143_59bh gY143_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY143_59:Packing rootY143_59 vY143_59:=
  ⟨checkY143_59 (Or.inl rfl),checkY143_59 (Or.inr (Or.inl rfl)),checkY143_59 (Or.inr (Or.inr rfl))⟩
def tY143_59:Pass86.Tag:=⟨rootY143_59,vY143_59,by decide,by decide,packY143_59⟩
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
def vY137_58:Shape:= ⟨722190554768511590400,3896227053710699673600,47818784146778726400⟩
def rootY137_58:Shape:= ⟨137,58,18⟩
def tY137_58al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fY137_58al:Front rootY137_58 vY137_58 tY137_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY137_58al:Back rootY137_58 tY137_58al 109 2 53:=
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
def tY137_58ah:Shape:= ⟨6446967820480750934,147757338284824627200,229634599987762560000⟩
theorem fY137_58ah:Front rootY137_58 vY137_58 tY137_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY137_58ah:Back rootY137_58 tY137_58ah 136 2 28:=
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
def tY137_58blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY137_58blll:Front rootY137_58 vY137_58 tY137_58blll 136 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY137_58blll:Back rootY137_58 tY137_58blll 46 2 48:=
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
def tY137_58bllh:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY137_58bllh:Front rootY137_58 vY137_58 tY137_58bllh 136 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY137_58bllh:Back rootY137_58 tY137_58bllh 46 2 49:=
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
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY137_58blh:Shape:= ⟨10028334830112153600,62224399952259861943,88611184423272949029⟩
theorem fY137_58blh:Front rootY137_58 vY137_58 tY137_58blh 136 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY137_58blh:Back rootY137_58 tY137_58blh 46 2 42:=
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
def tY137_58bhl:Shape:= ⟨6446967820480750934,55096523298272802134,79907062930745582934⟩
theorem fY137_58bhl:Front rootY137_58 vY137_58 tY137_58bhl 136 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY137_58bhl:Back rootY137_58 tY137_58bhl 46 2 28:=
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
def tY137_58bhh:Shape:= ⟨2865873228782361600,50686434120213043200,79211791754515584000⟩
theorem fY137_58bhh:Front rootY137_58 vY137_58 tY137_58bhh 136 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY137_58bhh:Back rootY137_58 tY137_58bhh 46 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY137_58 (ha:Ray a):PairCheck rootY137_58 vY137_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY137_58 137 58 z ≤ dot vY137_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY137_58a :x.j ≤ 29
    · exact pair fY137_58al gY137_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY137_58ah gY137_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY137_58b :x.j ≤ 29
    · by_cases hY137_58bl :x.j ≤ 15
      · by_cases hY137_58bll :x.j ≤ 8
        · exact pair fY137_58blll gY137_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY137_58bllh gY137_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY137_58blh gY137_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY137_58bh :x.j ≤ 43
      · exact pair fY137_58bhl gY137_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY137_58bhh gY137_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY137_58:Packing rootY137_58 vY137_58:=
  ⟨checkY137_58 (Or.inl rfl),checkY137_58 (Or.inr (Or.inl rfl)),checkY137_58 (Or.inr (Or.inr rfl))⟩
def tY137_58:Pass86.Tag:=⟨rootY137_58,vY137_58,by decide,by decide,packY137_58⟩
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
def vY145_58:Shape:= ⟨722190554768511590400,4105549965265440307200,50189964299707392000⟩
def rootY145_58:Shape:= ⟨145,58,18⟩
def tY145_58al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fY145_58al:Front rootY145_58 vY145_58 tY145_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY145_58al:Back rootY145_58 tY145_58al 113 2 53:=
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
def tY145_58ah:Shape:= ⟨6446967820480750934,156385863099456768000,243005516275162291200⟩
theorem fY145_58ah:Front rootY145_58 vY145_58 tY145_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY145_58ah:Back rootY145_58 tY145_58ah 144 2 28:=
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
def tY145_58blll:Shape:= ⟨11460900703220025600,72671401032941529600,103554008891727225600⟩
theorem fY145_58blll:Front rootY145_58 vY145_58 tY145_58blll 144 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58blll:Back rootY145_58 tY145_58blll 54 2 50:=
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
def tY145_58bllh:Shape:= ⟨11460900703220025600,72671401032941529600,103554008891727225600⟩
theorem fY145_58bllh:Front rootY145_58 vY145_58 tY145_58bllh 144 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58bllh:Back rootY145_58 tY145_58bllh 54 2 49:=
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
def tY145_58blh:Shape:= ⟨10028334830112153600,69839792471743663543,100071910951417684115⟩
theorem fY145_58blh:Front rootY145_58 vY145_58 tY145_58blh 144 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58blh:Back rootY145_58 tY145_58blh 54 2 42:=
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
def tY145_58bhl:Shape:= ⟨6446967820480750934,62697977170886587734,92582708041915315200⟩
theorem fY145_58bhl:Front rootY145_58 vY145_58 tY145_58bhl 144 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58bhl:Back rootY145_58 tY145_58bhl 54 2 28:=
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
def tY145_58bhhl:Shape:= ⟨2865873228782361600,59314958934845184000,92582708041915315200⟩
theorem fY145_58bhhl:Front rootY145_58 vY145_58 tY145_58bhhl 144 44 50:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58bhhl:Back rootY145_58 tY145_58bhhl 54 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY145_58bhhhl:Shape:= ⟨1433969331251712000,59314958934845184000,92582708041915315200⟩
theorem fY145_58bhhhl:Front rootY145_58 vY145_58 tY145_58bhhhl 144 51 53:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58bhhhl:Back rootY145_58 tY145_58bhhhl 54 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY145_58bhhhhlla:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fY145_58bhhhhlla:Front rootY145_58 vY145_58 tY145_58bhhhhlla 117 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58bhhhhlla:Back rootY145_58 tY145_58bhhhhlla 54 2 4:=
  (back (by unfold Three; decide +kernel))
def tY145_58bhhhhllb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fY145_58bhhhhllb:Front rootY145_58 vY145_58 tY145_58bhhhhllb 144 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58bhhhhllb:Back rootY145_58 tY145_58bhhhhllb 27 2 4:=
  (back (by unfold Three; decide +kernel))
def tY145_58bhhhhlh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fY145_58bhhhhlh:Front rootY145_58 vY145_58 tY145_58bhhhhlh 144 55 55:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58bhhhhlh:Back rootY145_58 tY145_58bhhhhlh 54 2 3:=
  (back (by unfold Three; decide +kernel))
def tY145_58bhhhhh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fY145_58bhhhhh:Front rootY145_58 vY145_58 tY145_58bhhhhh 144 56 56:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58bhhhhh:Back rootY145_58 tY145_58bhhhhh 54 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY145_58 (ha:Ray a):PairCheck rootY145_58 vY145_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY145_58 145 58 z ≤ dot vY145_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY145_58a :x.j ≤ 29
    · exact pair fY145_58al gY145_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY145_58ah gY145_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY145_58b :x.j ≤ 29
    · by_cases hY145_58bl :x.j ≤ 15
      · by_cases hY145_58bll :x.j ≤ 8
        · exact pair fY145_58blll gY145_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY145_58bllh gY145_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY145_58blh gY145_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY145_58bh :x.j ≤ 43
      · exact pair fY145_58bhl gY145_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY145_58bhh :x.j ≤ 50
        · exact pair fY145_58bhhl gY145_58bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY145_58bhhh :x.j ≤ 53
          · exact pair fY145_58bhhhl gY145_58bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY145_58bhhhh :x.j ≤ 55
            · by_cases hY145_58bhhhhl :x.j ≤ 54
              · by_cases hY145_58bhhhhll :x.b ≤ 117
                · exact pair fY145_58bhhhhlla gY145_58bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY145_58bhhhhllb gY145_58bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY145_58bhhhhlh gY145_58bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY145_58bhhhhh gY145_58bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY145_58:Packing rootY145_58 vY145_58:=
  ⟨checkY145_58 (Or.inl rfl),checkY145_58 (Or.inr (Or.inl rfl)),checkY145_58 (Or.inr (Or.inr rfl))⟩
def tY145_58:Pass86.Tag:=⟨rootY145_58,vY145_58,by decide,by decide,packY145_58⟩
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
def vY128_60:Shape:= ⟨775410476692817203200,3793014642232841472000,88524087951139430400⟩
def rootY128_60:Shape:= ⟨128,60,18⟩
def tY128_60al:Shape:= ⟨12893472024686557867,125032125007176157867,181530952950266205867⟩
theorem fY128_60al:Front rootY128_60 vY128_60 tY128_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY128_60al:Back rootY128_60 tY128_60al 106 2 54:=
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
def tY128_60ah:Shape:= ⟨6446967820480750934,138050247868363468800,214592319164437862400⟩
theorem fY128_60ah:Front rootY128_60 vY128_60 tY128_60ah 90 31 58:=
  (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY128_60ah:Back rootY128_60 tY128_60ah 127 2 29:=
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
def tY128_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY128_60b:Front rootY128_60 vY128_60 tY128_60b 127 2 58:=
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
theorem gY128_60b:Back rootY128_60 tY128_60b 37 2 58:=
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
theorem checkY128_60 (ha:Ray a):PairCheck rootY128_60 vY128_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY128_60 128 60 z ≤ dot vY128_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY128_60a :x.j ≤ 30
    · exact pair fY128_60al gY128_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY128_60ah gY128_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY128_60b gY128_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY128_60:Packing rootY128_60 vY128_60:=
  ⟨checkY128_60 (Or.inl rfl),checkY128_60 (Or.inr (Or.inl rfl)),checkY128_60 (Or.inr (Or.inr rfl))⟩
def tY128_60:Pass86.Tag:=⟨rootY128_60,vY128_60,by decide,by decide,packY128_60⟩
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
def vY142_59:Shape:= ⟨748578217221759283200,4099749611455725926400,71011912314884659200⟩
def rootY142_59:Shape:= ⟨142,59,18⟩
def tY142_59al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fY142_59al:Front rootY142_59 vY142_59 tY142_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY142_59al:Back rootY142_59 tY142_59al 111 2 53:=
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
def tY142_59ah:Shape:= ⟨6446967820480750934,153150166293969715200,237991422667387392000⟩
theorem fY142_59ah:Front rootY142_59 vY142_59 tY142_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY142_59ah:Back rootY142_59 tY142_59ah 141 2 29:=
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
def tY142_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY142_59bl:Front rootY142_59 vY142_59 tY142_59bl 141 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY142_59bl:Back rootY142_59 tY142_59bl 51 2 57:=
  (Back.join 29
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
    (Back.join 43
    (Back.join 36
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY142_59bh:Shape:= ⟨6446967820480750934,59847431968656418134,87568614434140416000⟩
theorem fY142_59bh:Front rootY142_59 vY142_59 tY142_59bh 141 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY142_59bh:Back rootY142_59 tY142_59bh 51 2 29:=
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
theorem checkY142_59 (ha:Ray a):PairCheck rootY142_59 vY142_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY142_59 142 59 z ≤ dot vY142_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY142_59a :x.j ≤ 29
    · exact pair fY142_59al gY142_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY142_59ah gY142_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY142_59b :x.j ≤ 29
    · exact pair fY142_59bl gY142_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY142_59bh gY142_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY142_59:Packing rootY142_59 vY142_59:=
  ⟨checkY142_59 (Or.inl rfl),checkY142_59 (Or.inr (Or.inl rfl)),checkY142_59 (Or.inr (Or.inr rfl))⟩
def tY142_59:Pass86.Tag:=⟨rootY142_59,vY142_59,by decide,by decide,packY142_59⟩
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
def vY146_55:Shape:= ⟨645546951002450534400,3887569803726506188800,50782759337939558400⟩
def rootY146_55:Shape:= ⟨146,55,17⟩
def tY146_55all:Shape:= ⟨9312054722513675816,103632526267440750277,154423195871139072000⟩
theorem fY146_55all:Front rootY146_55 vY146_55 tY146_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55all:Back rootY146_55 tY146_55all 91 2 39:=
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
def tY146_55alh:Shape:= ⟨9312054722513675816,121714499830801754585,186179122053713433600⟩
theorem fY146_55alh:Front rootY146_55 vY146_55 tY146_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55alh:Back rootY146_55 tY146_55alh 110 2 40:=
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
def tY146_55ahl:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fY146_55ahl:Front rootY146_55 vY146_55 tY146_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55ahl:Back rootY146_55 tY146_55ahl 130 2 27:=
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
def tY146_55ahh:Shape:= ⟨2865873228782361600,157464428701285785600,244676880811087257600⟩
theorem fY146_55ahh:Front rootY146_55 vY146_55 tY146_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY146_55ahh:Back rootY146_55 tY146_55ahh 145 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY146_55blll:Shape:= ⟨11460900703220025600,73623717122320224000,104986599654583286400⟩
theorem fY146_55blll:Front rootY146_55 vY146_55 tY146_55blll 145 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55blll:Back rootY146_55 tY146_55blll 55 2 50:=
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
    (back (by unfold Three; decide +kernel))))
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
def tY146_55bllh:Shape:= ⟨10744616949412290560,72208806363801620480,103245531419264000000⟩
theorem fY146_55bllh:Front rootY146_55 vY146_55 tY146_55bllh 145 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55bllh:Back rootY146_55 tY146_55bllh 55 2 46:=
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
def tY146_55blh:Shape:= ⟨9312054722513675816,69371944778967268431,99763519602981167262⟩
theorem fY146_55blh:Front rootY146_55 vY146_55 tY146_55blh 145 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55blh:Back rootY146_55 tY146_55blh 55 2 40:=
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
def tY146_55bhl:Shape:= ⟨6446967820480750934,63648158904963310934,94254072577840281600⟩
theorem fY146_55bhl:Front rootY146_55 vY146_55 tY146_55bhl 145 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55bhl:Back rootY146_55 tY146_55bhl 55 2 27:=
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
def tY146_55bhhl:Shape:= ⟨2865873228782361600,60393524536674201600,94254072577840281600⟩
theorem fY146_55bhhl:Front rootY146_55 vY146_55 tY146_55bhhl 145 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55bhhl:Back rootY146_55 tY146_55bhhl 55 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY146_55bhhhl:Shape:= ⟨1433969331251712000,60393524536674201600,94254072577840281600⟩
theorem fY146_55bhhhl:Front rootY146_55 vY146_55 tY146_55bhhhl 145 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55bhhhl:Back rootY146_55 tY146_55bhhhl 55 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY146_55bhhhhlla:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fY146_55bhhhhlla:Front rootY146_55 vY146_55 tY146_55bhhhhlla 118 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55bhhhhlla:Back rootY146_55 tY146_55bhhhhlla 55 2 4:=
  (back (by unfold Three; decide +kernel))
def tY146_55bhhhhllb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fY146_55bhhhhllb:Front rootY146_55 vY146_55 tY146_55bhhhhllb 145 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55bhhhhllb:Back rootY146_55 tY146_55bhhhhllb 27 2 4:=
  (back (by unfold Three; decide +kernel))
def tY146_55bhhhhlh:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fY146_55bhhhhlh:Front rootY146_55 vY146_55 tY146_55bhhhhlh 145 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55bhhhhlh:Back rootY146_55 tY146_55bhhhhlh 55 2 3:=
  (back (by unfold Three; decide +kernel))
def tY146_55bhhhhh:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fY146_55bhhhhh:Front rootY146_55 vY146_55 tY146_55bhhhhh 145 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55bhhhhh:Back rootY146_55 tY146_55bhhhhh 55 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY146_55 (ha:Ray a):PairCheck rootY146_55 vY146_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY146_55 146 55 z ≤ dot vY146_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY146_55a :x.j ≤ 27
    · by_cases hY146_55al :x.j ≤ 14
      · exact pair fY146_55all gY146_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY146_55alh gY146_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY146_55ah :x.j ≤ 40
      · exact pair fY146_55ahl gY146_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY146_55ahh gY146_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY146_55b :x.j ≤ 27
    · by_cases hY146_55bl :x.j ≤ 14
      · by_cases hY146_55bll :x.j ≤ 8
        · exact pair fY146_55blll gY146_55blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY146_55bllh gY146_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY146_55blh gY146_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY146_55bh :x.j ≤ 40
      · exact pair fY146_55bhl gY146_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY146_55bhh :x.j ≤ 47
        · exact pair fY146_55bhhl gY146_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY146_55bhhh :x.j ≤ 50
          · exact pair fY146_55bhhhl gY146_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY146_55bhhhh :x.j ≤ 52
            · by_cases hY146_55bhhhhl :x.j ≤ 51
              · by_cases hY146_55bhhhhll :x.b ≤ 118
                · exact pair fY146_55bhhhhlla gY146_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY146_55bhhhhllb gY146_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY146_55bhhhhlh gY146_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY146_55bhhhhh gY146_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY146_55:Packing rootY146_55 vY146_55:=
  ⟨checkY146_55 (Or.inl rfl),checkY146_55 (Or.inr (Or.inl rfl)),checkY146_55 (Or.inr (Or.inr rfl))⟩
def tY146_55:Pass86.Tag:=⟨rootY146_55,vY146_55,by decide,by decide,packY146_55⟩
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
def vY136_59:Shape:= ⟨748578217221759283200,3940089845682809088000,68640731176441190400⟩
def rootY136_59:Shape:= ⟨136,59,18⟩
def tY136_59al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fY136_59al:Front rootY136_59 vY136_59 tY136_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY136_59al:Back rootY136_59 tY136_59al 108 2 53:=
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
def tY136_59ah:Shape:= ⟨6446967820480750934,146678772682995609600,227963235451837593600⟩
theorem fY136_59ah:Front rootY136_59 vY136_59 tY136_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY136_59ah:Back rootY136_59 tY136_59ah 135 2 29:=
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
def tY136_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY136_59bl:Front rootY136_59 vY136_59 tY136_59bl 135 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY136_59bl:Back rootY136_59 tY136_59bl 45 2 57:=
  (Back.join 29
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
    (Back.join 43
    (Back.join 36
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY136_59bh:Shape:= ⟨6446967820480750934,54146341564196078934,78474471878451797334⟩
theorem fY136_59bh:Front rootY136_59 vY136_59 tY136_59bh 135 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY136_59bh:Back rootY136_59 tY136_59bh 45 2 29:=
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
theorem checkY136_59 (ha:Ray a):PairCheck rootY136_59 vY136_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY136_59 136 59 z ≤ dot vY136_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY136_59a :x.j ≤ 29
    · exact pair fY136_59al gY136_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY136_59ah gY136_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY136_59b :x.j ≤ 29
    · exact pair fY136_59bl gY136_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY136_59bh gY136_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY136_59:Packing rootY136_59 vY136_59:=
  ⟨checkY136_59 (Or.inl rfl),checkY136_59 (Or.inr (Or.inl rfl)),checkY136_59 (Or.inr (Or.inr rfl))⟩
def tY136_59:Pass86.Tag:=⟨rootY136_59,vY136_59,by decide,by decide,packY136_59⟩
end
end Koala6979.Solve12.Packs
