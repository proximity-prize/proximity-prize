import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vA05:Shape:= ⟨505153056986825011200,3143017898240203008000,47818784146778726400⟩
def rootA05:Shape:= ⟨134,49,15⟩
def tA05al:Shape:= ⟨5730710763630451200,72750706243344921600,226580048394692198400⟩
theorem fA05al:Front rootA05 vA05 tA05al 90 2 24:=
  (Front.join 13
    (Front.join 7
    (Front.join 4
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gA05al:Back rootA05 tA05al 133 2 24:=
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
def tA05ahl:Shape:= ⟨5730710763630451200,72750706243344921600,226580048394692198400⟩
theorem fA05ahl:Front rootA05 vA05 tA05ahl 90 25 36:=
  (Front.join 30
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gA05ahl:Back rootA05 tA05ahl 133 2 24:=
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
def tA05ahh:Shape:= ⟨2865873228782361600,72750706243344921600,226580048394692198400⟩
theorem fA05ahh:Front rootA05 vA05 tA05ahh 90 37 47:=
  (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gA05ahh:Back rootA05 tA05ahh 133 2 12:=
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
def tA05bl:Shape:= ⟨5730710763630451200,28266752218448947200,85330272270468614400⟩
theorem fA05bl:Front rootA05 vA05 tA05bl 133 2 24:=
  (front (by unfold Three; decide +kernel))
theorem gA05bl:Back rootA05 tA05bl 43 2 24:=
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
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tA05bhl:Shape:= ⟨5730710763630451200,28266752218448947200,85330272270468614400⟩
theorem fA05bhl:Front rootA05 vA05 tA05bhl 133 25 36:=
  (front (by unfold Three; decide +kernel))
theorem gA05bhl:Back rootA05 tA05bhl 43 2 24:=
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
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tA05bhh:Shape:= ⟨2865873228782361600,24215254161039129600,76157240161445222400⟩
theorem fA05bhh:Front rootA05 vA05 tA05bhh 133 37 47:=
  (Front.join 42
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))
theorem gA05bhh:Back rootA05 tA05bhh 43 2 12:=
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
theorem checkA05 (ha:Ray a):PairCheck rootA05 vA05 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootA05 134 49 z ≤ dot vA05 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hA05a :x.j ≤ 24
    · exact pair fA05al gA05al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hA05ah :x.j ≤ 36
      · exact pair fA05ahl gA05ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fA05ahh gA05ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hA05b :x.j ≤ 24
    · exact pair fA05bl gA05bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hA05bh :x.j ≤ 36
      · exact pair fA05bhl gA05bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fA05bhh gA05bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packA05:Packing rootA05 vA05:=
  ⟨checkA05 (Or.inl rfl),checkA05 (Or.inr (Or.inl rfl)),checkA05 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
