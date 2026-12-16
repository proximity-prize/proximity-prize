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
def vY133_59:Shape:= ⟨748578217221759283200,3860259962796350668800,67455140607219456000⟩
def rootY133_59:Shape:= ⟨133,59,18⟩
def tY133_59al:Shape:= ⟨12177185803092841412,124565663936582553600,181222418194764531953⟩
theorem fY133_59al:Front rootY133_59 vY133_59 tY133_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY133_59al:Back rootY133_59 tY133_59al 107 2 53:=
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
def tY133_59ah:Shape:= ⟨6446967820480750934,143443075877508556800,222949141844062694400⟩
theorem fY133_59ah:Front rootY133_59 vY133_59 tY133_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY133_59ah:Back rootY133_59 tY133_59ah 132 2 29:=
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
def tY133_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY133_59bl:Front rootY133_59 vY133_59 tY133_59bl 132 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY133_59bl:Back rootY133_59 tY133_59bl 42 2 57:=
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
def tY133_59bh:Shape:= ⟨6446967820480750934,51295796361965909334,74176698721570440534⟩
theorem fY133_59bh:Front rootY133_59 vY133_59 tY133_59bh 132 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY133_59bh:Back rootY133_59 tY133_59bh 42 2 29:=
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
theorem checkY133_59 (ha:Ray a):PairCheck rootY133_59 vY133_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY133_59 133 59 z ≤ dot vY133_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY133_59a :x.j ≤ 29
    · exact pair fY133_59al gY133_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY133_59ah gY133_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY133_59b :x.j ≤ 29
    · exact pair fY133_59bl gY133_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY133_59bh gY133_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY133_59:Packing rootY133_59 vY133_59:=
  ⟨checkY133_59 (Or.inl rfl),checkY133_59 (Or.inr (Or.inl rfl)),checkY133_59 (Or.inr (Or.inr rfl))⟩
def tY133_59:Pass86.Tag:=⟨rootY133_59,vY133_59,by decide,by decide,packY133_59⟩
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
def vY133_58:Shape:= ⟨722190554768511590400,3791565597933329356800,46633194070314393600⟩
def rootY133_58:Shape:= ⟨133,58,18⟩
def tY133_58al:Shape:= ⟨12177185803092841412,124565663936582553600,181222418194764531953⟩
theorem fY133_58al:Front rootY133_58 vY133_58 tY133_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY133_58al:Back rootY133_58 tY133_58al 107 2 53:=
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
def tY133_58ah:Shape:= ⟨6446967820480750934,143443075877508556800,222949141844062694400⟩
theorem fY133_58ah:Front rootY133_58 vY133_58 tY133_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY133_58ah:Back rootY133_58 tY133_58ah 132 2 28:=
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
def tY133_58bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY133_58bll:Front rootY133_58 vY133_58 tY133_58bll 132 2 15:=
  (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY133_58bll:Back rootY133_58 tY133_58bll 42 2 53:=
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
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY133_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY133_58blh:Front rootY133_58 vY133_58 tY133_58blh 132 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY133_58blh:Back rootY133_58 tY133_58blh 42 2 42:=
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
    (Back.join 32
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY133_58bh:Shape:= ⟨6446967820480750934,51295796361965909334,74176698721570440534⟩
theorem fY133_58bh:Front rootY133_58 vY133_58 tY133_58bh 132 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY133_58bh:Back rootY133_58 tY133_58bh 42 2 28:=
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
theorem checkY133_58 (ha:Ray a):PairCheck rootY133_58 vY133_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY133_58 133 58 z ≤ dot vY133_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY133_58a :x.j ≤ 29
    · exact pair fY133_58al gY133_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY133_58ah gY133_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY133_58b :x.j ≤ 29
    · by_cases hY133_58bl :x.j ≤ 15
      · exact pair fY133_58bll gY133_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY133_58blh gY133_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY133_58bh gY133_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY133_58:Packing rootY133_58 vY133_58:=
  ⟨checkY133_58 (Or.inl rfl),checkY133_58 (Or.inr (Or.inl rfl)),checkY133_58 (Or.inr (Or.inr rfl))⟩
def tY133_58:Pass86.Tag:=⟨rootY133_58,vY133_58,by decide,by decide,packY133_58⟩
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
def vY131_59:Shape:= ⟨748578217221759283200,3807040040872045056000,66664746894404966400⟩
def rootY131_59:Shape:= ⟨131,59,18⟩
def tY131_59al:Shape:= ⟨12177185803092841412,123613186425374298353,179789827453798719248⟩
theorem fY131_59al:Front rootY131_59 vY131_59 tY131_59al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY131_59al:Back rootY131_59 tY131_59al 106 2 53:=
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
def tY131_59ah:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fY131_59ah:Front rootY131_59 vY131_59 tY131_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY131_59ah:Back rootY131_59 tY131_59ah 130 2 29:=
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
def tY131_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY131_59bl:Front rootY131_59 vY131_59 tY131_59bl 130 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY131_59bl:Back rootY131_59 tY131_59bl 40 2 57:=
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
def tY131_59bh:Shape:= ⟨6446967820480750934,49395432893812462934,71311516616982869334⟩
theorem fY131_59bh:Front rootY131_59 vY131_59 tY131_59bh 130 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY131_59bh:Back rootY131_59 tY131_59bh 40 2 29:=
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
theorem checkY131_59 (ha:Ray a):PairCheck rootY131_59 vY131_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY131_59 131 59 z ≤ dot vY131_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY131_59a :x.j ≤ 29
    · exact pair fY131_59al gY131_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY131_59ah gY131_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY131_59b :x.j ≤ 29
    · exact pair fY131_59bl gY131_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY131_59bh gY131_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY131_59:Packing rootY131_59 vY131_59:=
  ⟨checkY131_59 (Or.inl rfl),checkY131_59 (Or.inr (Or.inl rfl)),checkY131_59 (Or.inr (Or.inr rfl))⟩
def tY131_59:Pass86.Tag:=⟨rootY131_59,vY131_59,by decide,by decide,packY131_59⟩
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
def vY148_51:Shape:= ⟨549777436566799564800,3594926170612150272000,99886000406202777600⟩
def rootY148_51:Shape:= ⟨148,51,15⟩
def tY148_51al:Shape:= ⟨10744616949412290560,122671863029643468800,182836392981863500800⟩
theorem fY148_51al:Front rootY148_51 vY148_51 tY148_51al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY148_51al:Back rootY148_51 tY148_51al 108 2 49:=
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
def tY148_51ah:Shape:= ⟨5730710763630451200,156385863099456768000,243005516275162291200⟩
theorem fY148_51ah:Front rootY148_51 vY148_51 tY148_51ah 90 26 49:=
  (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY148_51ah:Back rootY148_51 tY148_51ah 144 2 25:=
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
def tY148_51b:Shape:= ⟨10744616949412290560,74113072653078671360,106110712994594017280⟩
theorem fY148_51b:Front rootY148_51 vY148_51 tY148_51b 147 2 49:=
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
theorem gY148_51b:Back rootY148_51 tY148_51b 57 2 49:=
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
theorem checkY148_51 (ha:Ray a):PairCheck rootY148_51 vY148_51 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY148_51 148 51 z ≤ dot vY148_51 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY148_51a :x.j ≤ 25
    · exact pair fY148_51al gY148_51al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY148_51ah gY148_51ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY148_51b gY148_51b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY148_51:Packing rootY148_51 vY148_51:=
  ⟨checkY148_51 (Or.inl rfl),checkY148_51 (Or.inr (Or.inl rfl)),checkY148_51 (Or.inr (Or.inr rfl))⟩
def tY148_51:Pass86.Tag:=⟨rootY148_51,vY148_51,by decide,by decide,packY148_51⟩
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
def vY127_59:Shape:= ⟨748578217221759283200,3700600197023433830400,65083959468775987200⟩
def rootY127_59:Shape:= ⟨127,59,18⟩
def tY127_59al:Shape:= ⟨12177185803092841412,121708231402957787859,176924645971867093836⟩
theorem fY127_59al:Front rootY127_59 vY127_59 tY127_59al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY127_59al:Back rootY127_59 tY127_59al 104 2 53:=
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
def tY127_59ah:Shape:= ⟨6446967820480750934,136971682266534451200,212920954628512896000⟩
theorem fY127_59ah:Front rootY127_59 vY127_59 tY127_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY127_59ah:Back rootY127_59 tY127_59ah 126 2 29:=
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
def tY127_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY127_59bl:Front rootY127_59 vY127_59 tY127_59bl 126 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY127_59bl:Back rootY127_59 tY127_59bl 36 2 57:=
  (Back.join 29
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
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
def tY127_59bh:Shape:= ⟨6446967820480750934,45594705957505570134,65581152407807726934⟩
theorem fY127_59bh:Front rootY127_59 vY127_59 tY127_59bh 126 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY127_59bh:Back rootY127_59 tY127_59bh 36 2 29:=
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
theorem checkY127_59 (ha:Ray a):PairCheck rootY127_59 vY127_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY127_59 127 59 z ≤ dot vY127_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 127 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY127_59a :x.j ≤ 29
    · exact pair fY127_59al gY127_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY127_59ah gY127_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY127_59b :x.j ≤ 29
    · exact pair fY127_59bl gY127_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY127_59bh gY127_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY127_59:Packing rootY127_59 vY127_59:=
  ⟨checkY127_59 (Or.inl rfl),checkY127_59 (Or.inr (Or.inl rfl)),checkY127_59 (Or.inr (Or.inr rfl))⟩
def tY127_59:Pass86.Tag:=⟨rootY127_59,vY127_59,by decide,by decide,packY127_59⟩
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
def vY143_55:Shape:= ⟨645546951002450534400,3813371483065643980800,49893566780591308800⟩
def rootY143_55:Shape:= ⟨143,55,17⟩
def tY143_55all:Shape:= ⟨9312054722513675816,101729160629192223508,151080466799289139200⟩
theorem fY143_55all:Front rootY143_55 vY143_55 tY143_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55all:Back rootY143_55 tY143_55all 89 2 39:=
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
def tY143_55alh:Shape:= ⟨9312054722513675816,120762817011677491200,184507757517788467200⟩
theorem fY143_55alh:Front rootY143_55 vY143_55 tY143_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55alh:Back rootY143_55 tY143_55alh 109 2 40:=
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
def tY143_55ahl:Shape:= ⟨6446967820480750934,139128813470192486400,216263683700362828800⟩
theorem fY143_55ahl:Front rootY143_55 vY143_55 tY143_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55ahl:Back rootY143_55 tY143_55ahl 128 2 27:=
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
def tY143_55ahh:Shape:= ⟨2865873228782361600,154228731895798732800,239662787203312358400⟩
theorem fY143_55ahh:Front rootY143_55 vY143_55 tY143_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY143_55ahh:Back rootY143_55 tY143_55ahh 142 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY143_55blll:Shape:= ⟨11460900703220025600,70766768854184140800,100688827366015104000⟩
theorem fY143_55blll:Front rootY143_55 vY143_55 tY143_55blll 142 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55blll:Back rootY143_55 tY143_55blll 52 2 49:=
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
def tY143_55bllh:Shape:= ⟨10744616949412290560,69352406929886044160,98947759056268974080⟩
theorem fY143_55bllh:Front rootY143_55 vY143_55 tY143_55bllh 142 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55bllh:Back rootY143_55 tY143_55bllh 52 2 46:=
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
def tY143_55blh:Shape:= ⟨9312054722513675816,66516896321594478277,95465747056781603447⟩
theorem fY143_55blh:Front rootY143_55 vY143_55 tY143_55blh 142 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55blh:Back rootY143_55 tY143_55blh 52 2 40:=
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
def tY143_55bhl:Shape:= ⟨6446967820480750934,60797613702733141334,89239978970065382400⟩
theorem fY143_55bhl:Front rootY143_55 vY143_55 tY143_55bhl 142 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55bhl:Back rootY143_55 tY143_55bhl 52 2 27:=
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
def tY143_55bhhl:Shape:= ⟨2865873228782361600,57157827731187148800,89239978970065382400⟩
theorem fY143_55bhhl:Front rootY143_55 vY143_55 tY143_55bhhl 142 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55bhhl:Back rootY143_55 tY143_55bhhl 52 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY143_55bhhhl:Shape:= ⟨1433969331251712000,57157827731187148800,89239978970065382400⟩
theorem fY143_55bhhhl:Front rootY143_55 vY143_55 tY143_55bhhhl 142 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55bhhhl:Back rootY143_55 tY143_55bhhhl 52 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY143_55bhhhhlla:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_55bhhhhlla:Front rootY143_55 vY143_55 tY143_55bhhhhlla 116 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55bhhhhlla:Back rootY143_55 tY143_55bhhhhlla 52 2 4:=
  (back (by unfold Three; decide +kernel))
def tY143_55bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fY143_55bhhhhllb:Front rootY143_55 vY143_55 tY143_55bhhhhllb 142 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55bhhhhllb:Back rootY143_55 tY143_55bhhhhllb 26 2 4:=
  (back (by unfold Three; decide +kernel))
def tY143_55bhhhhlh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_55bhhhhlh:Front rootY143_55 vY143_55 tY143_55bhhhhlh 142 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55bhhhhlh:Back rootY143_55 tY143_55bhhhhlh 52 2 3:=
  (back (by unfold Three; decide +kernel))
def tY143_55bhhhhh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fY143_55bhhhhh:Front rootY143_55 vY143_55 tY143_55bhhhhh 142 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55bhhhhh:Back rootY143_55 tY143_55bhhhhh 52 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY143_55 (ha:Ray a):PairCheck rootY143_55 vY143_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY143_55 143 55 z ≤ dot vY143_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY143_55a :x.j ≤ 27
    · by_cases hY143_55al :x.j ≤ 14
      · exact pair fY143_55all gY143_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_55alh gY143_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY143_55ah :x.j ≤ 40
      · exact pair fY143_55ahl gY143_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_55ahh gY143_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY143_55b :x.j ≤ 27
    · by_cases hY143_55bl :x.j ≤ 14
      · by_cases hY143_55bll :x.j ≤ 8
        · exact pair fY143_55blll gY143_55blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY143_55bllh gY143_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_55blh gY143_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY143_55bh :x.j ≤ 40
      · exact pair fY143_55bhl gY143_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY143_55bhh :x.j ≤ 47
        · exact pair fY143_55bhhl gY143_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY143_55bhhh :x.j ≤ 50
          · exact pair fY143_55bhhhl gY143_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY143_55bhhhh :x.j ≤ 52
            · by_cases hY143_55bhhhhl :x.j ≤ 51
              · by_cases hY143_55bhhhhll :x.b ≤ 116
                · exact pair fY143_55bhhhhlla gY143_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY143_55bhhhhllb gY143_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY143_55bhhhhlh gY143_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY143_55bhhhhh gY143_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY143_55:Packing rootY143_55 vY143_55:=
  ⟨checkY143_55 (Or.inl rfl),checkY143_55 (Or.inr (Or.inl rfl)),checkY143_55 (Or.inr (Or.inr rfl))⟩
def tY143_55:Pass86.Tag:=⟨rootY143_55,vY143_55,by decide,by decide,packY143_55⟩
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
def vY126_55:Shape:= ⟨645546951002450534400,3392914332654091468800,44854808955617894400⟩
def rootY126_55:Shape:= ⟨126,55,17⟩
def tY126_55all:Shape:= ⟨9312054722513675816,94115698076198116431,137709550511889408000⟩
theorem fY126_55all:Front rootY126_55 vY126_55 tY126_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY126_55all:Back rootY126_55 tY126_55all 81 2 39:=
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
def tY126_55alh:Shape:= ⟨9312054722513675816,112197671639559120739,169465476694463769600⟩
theorem fY126_55alh:Front rootY126_55 vY126_55 tY126_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY126_55alh:Back rootY126_55 tY126_55alh 100 2 40:=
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
def tY126_55ahl:Shape:= ⟨6446967820480750934,130500288655560345600,202892767412963097600⟩
theorem fY126_55ahl:Front rootY126_55 vY126_55 tY126_55ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY126_55ahl:Back rootY126_55 tY126_55ahl 120 2 27:=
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
def tY126_55ahh:Shape:= ⟨2865873228782361600,135893116664705433600,211249590092587929600⟩
theorem fY126_55ahh:Front rootY126_55 vY126_55 tY126_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY126_55ahh:Back rootY126_55 tY126_55ahh 125 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY126_55bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY126_55bll:Front rootY126_55 vY126_55 tY126_55bll 125 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY126_55bll:Back rootY126_55 tY126_55bll 35 2 50:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY126_55blh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fY126_55blh:Front rootY126_55 vY126_55 tY126_55blh 125 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY126_55blh:Back rootY126_55 tY126_55blh 35 2 40:=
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
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY126_55bhl:Shape:= ⟨6446967820480750934,44644524223428846934,64148561355513941334⟩
theorem fY126_55bhl:Front rootY126_55 vY126_55 tY126_55bhl 125 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY126_55bhl:Back rootY126_55 tY126_55bhl 35 2 27:=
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
def tY126_55bhh:Shape:= ⟨2865873228782361600,38822212500093849600,60826781859340953600⟩
theorem fY126_55bhh:Front rootY126_55 vY126_55 tY126_55bhh 125 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY126_55bhh:Back rootY126_55 tY126_55bhh 35 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY126_55 (ha:Ray a):PairCheck rootY126_55 vY126_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY126_55 126 55 z ≤ dot vY126_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY126_55a :x.j ≤ 27
    · by_cases hY126_55al :x.j ≤ 14
      · exact pair fY126_55all gY126_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY126_55alh gY126_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY126_55ah :x.j ≤ 40
      · exact pair fY126_55ahl gY126_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY126_55ahh gY126_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY126_55b :x.j ≤ 27
    · by_cases hY126_55bl :x.j ≤ 14
      · exact pair fY126_55bll gY126_55bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY126_55blh gY126_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY126_55bh :x.j ≤ 40
      · exact pair fY126_55bhl gY126_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY126_55bhh gY126_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY126_55:Packing rootY126_55 vY126_55:=
  ⟨checkY126_55 (Or.inl rfl),checkY126_55 (Or.inr (Or.inl rfl)),checkY126_55 (Or.inr (Or.inr rfl))⟩
def tY126_55:Pass86.Tag:=⟨rootY126_55,vY126_55,by decide,by decide,packY126_55⟩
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
def vY139_59:Shape:= ⟨748578217221759283200,4019919728569267507200,69826321745662924800⟩
def rootY139_59:Shape:= ⟨139,59,18⟩
def tY139_59al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fY139_59al:Front rootY139_59 vY139_59 tY139_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY139_59al:Back rootY139_59 tY139_59al 110 2 53:=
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
def tY139_59ah:Shape:= ⟨6446967820480750934,149914469488482662400,232977329059612492800⟩
theorem fY139_59ah:Front rootY139_59 vY139_59 tY139_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY139_59ah:Back rootY139_59 tY139_59ah 138 2 29:=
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
def tY139_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY139_59bl:Front rootY139_59 vY139_59 tY139_59bl 138 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY139_59bl:Back rootY139_59 tY139_59bl 48 2 57:=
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
def tY139_59bh:Shape:= ⟨6446967820480750934,56996886766426248534,82772245035333154134⟩
theorem fY139_59bh:Front rootY139_59 vY139_59 tY139_59bh 138 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY139_59bh:Back rootY139_59 tY139_59bh 48 2 29:=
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
theorem checkY139_59 (ha:Ray a):PairCheck rootY139_59 vY139_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY139_59 139 59 z ≤ dot vY139_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY139_59a :x.j ≤ 29
    · exact pair fY139_59al gY139_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY139_59ah gY139_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY139_59b :x.j ≤ 29
    · exact pair fY139_59bl gY139_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY139_59bh gY139_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY139_59:Packing rootY139_59 vY139_59:=
  ⟨checkY139_59 (Or.inl rfl),checkY139_59 (Or.inr (Or.inl rfl)),checkY139_59 (Or.inr (Or.inr rfl))⟩
def tY139_59:Pass86.Tag:=⟨rootY139_59,vY139_59,by decide,by decide,packY139_59⟩
end
end Koala6979.Solve12.Packs
