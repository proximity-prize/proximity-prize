import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (Eligible dot Packing PairCheck)
variable {a:Shape}
def vU348:Shape:= ⟨722190554768511590400,3922392417655042252800,48115181665894809600⟩
def rootU348:Shape:= ⟨138,58,18⟩
def tU348a:Shape:= ⟨6446967820480750934,74907837447002956800,233265506538392064000⟩
theorem fU348a:Front rootU348 vU348 tU348a 90 2 56:=
  (Front.join 29
    (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gU348a:Back rootU348 tU348a 137 2 29:=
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
def tU348bl:Shape:= ⟨6446967820480750934,31246836426415138134,94233589624000870400⟩
theorem fU348bl:Front rootU348 vU348 tU348bl 137 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gU348bl:Back rootU348 tU348bl 47 2 29:=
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
def tU348bhl:Shape:= ⟨6446967820480750934,31246836426415138134,94233589624000870400⟩
theorem fU348bhl:Front rootU348 vU348 tU348bhl 137 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gU348bhl:Back rootU348 tU348bhl 47 2 28:=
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
def tU348bhh:Shape:= ⟨2865873228782361600,26372385364697164800,82842698305145088000⟩
theorem fU348bhh:Front rootU348 vU348 tU348bhh 137 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gU348bhh:Back rootU348 tU348bhh 47 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))

theorem checkU348 (ha:Ray a):PairCheck rootU348 vU348 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootU348 138 58 z ≤ dot vU348 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fU348a gU348a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hU348b :x.j ≤ 29
    · exact pair fU348bl gU348bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hU348bh :x.j ≤ 43
      · exact pair fU348bhl gU348bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fU348bhh gU348bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packU348:Packing rootU348 vU348:=
  ⟨checkU348 (Or.inl rfl),checkU348 (Or.inr (Or.inl rfl)),checkU348 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
