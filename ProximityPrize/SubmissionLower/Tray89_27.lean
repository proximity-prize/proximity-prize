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
def vY155_49:Shape:= ⟨505153056986825011200,3602237346455921049600,54043132048216473600⟩
def rootY155_49:Shape:= ⟨155,49,15⟩
def tY155_49all:Shape:= ⟨8595777129542272000,105053473869454796800,159437289478913971200⟩
theorem fY155_49all:Front rootY155_49 vY155_49 tY155_49all 90 2 13:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49all:Back rootY155_49 tY155_49all 94 2 38:=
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
def tY155_49alh:Shape:= ⟨7879502737005325964,119714632637270169600,186179122053713433600⟩
theorem fY155_49alh:Front rootY155_49 vY155_49 tY155_49alh 90 14 24:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49alh:Back rootY155_49 tY155_49alh 110 2 35:=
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
def tY155_49ahl:Shape:= ⟨5730710763630451200,139128813470192486400,216263683700362828800⟩
theorem fY155_49ahl:Front rootY155_49 vY155_49 tY155_49ahl 90 25 36:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49ahl:Back rootY155_49 tY155_49ahl 128 2 24:=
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
def tY155_49ahh:Shape:= ⟨2865873228782361600,157464428701285785600,244676880811087257600⟩
theorem fY155_49ahh:Front rootY155_49 vY155_49 tY155_49ahh 90 37 47:=
  (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY155_49ahh:Back rootY155_49 tY155_49ahh 145 2 12:=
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
def tY155_49blllllla:Shape:= ⟨8595777129542272000,76511432899119308800,110915914779850777600⟩
theorem fY155_49blllllla:Front rootY155_49 vY155_49 tY155_49blllllla 122 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49blllllla:Back rootY155_49 tY155_49blllllla 64 2 38:=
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
def tY155_49bllllllba:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY155_49bllllllba:Front rootY155_49 vY155_49 tY155_49bllllllba 138 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bllllllba:Back rootY155_49 tY155_49bllllllba 32 2 43:=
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
def tY155_49bllllllbbaa:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY155_49bllllllbbaa:Front rootY155_49 vY155_49 tY155_49bllllllbbaa 142 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bllllllbbaa:Back rootY155_49 tY155_49bllllllbbaa 16 2 44:=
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
def tY155_49bllllllbbab:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fY155_49bllllllbbab:Front rootY155_49 vY155_49 tY155_49bllllllbbab 146 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bllllllbbab:Back rootY155_49 tY155_49bllllllbbab 12 2 36:=
  (Back.join 19
    (Back.join 10
    (Back.join 6
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 28
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY155_49bllllllbbb:Shape:= ⟨5730710763630451200,35912903019371289600,51405027063760742400⟩
theorem fY155_49bllllllbbb:Front rootY155_49 vY155_49 tY155_49bllllllbbb 154 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bllllllbbb:Back rootY155_49 tY155_49bllllllbbb 8 2 24:=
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
def tY155_49blllllh:Shape:= ⟨10744616949412290560,80778004665548349440,116138848508249077760⟩
theorem fY155_49blllllh:Front rootY155_49 vY155_49 tY155_49blllllh 154 3 3:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49blllllh:Back rootY155_49 tY155_49blllllh 64 2 46:=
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
def tY155_49bllllh:Shape:= ⟨10744616949412290560,80778004665548349440,116138848508249077760⟩
theorem fY155_49bllllh:Front rootY155_49 vY155_49 tY155_49bllllh 154 4 4:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bllllh:Back rootY155_49 tY155_49bllllh 64 2 45:=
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
def tY155_49blllh:Shape:= ⟨10028334830112153600,79359033121098415543,114397819111598602972⟩
theorem fY155_49blllh:Front rootY155_49 vY155_49 tY155_49blllh 154 5 7:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49blllh:Back rootY155_49 tY155_49blllh 64 2 44:=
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
def tY155_49bllh:Shape:= ⟨9312054722513675816,77937090151085638893,112656837241579858708⟩
theorem fY155_49bllh:Front rootY155_49 vY155_49 tY155_49bllh 154 8 13:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bllh:Back rootY155_49 tY155_49bllh 64 2 41:=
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
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY155_49blh:Shape:= ⟨7879502737005325964,75081048379212092510,109296353401164979200⟩
theorem fY155_49blh:Front rootY155_49 vY155_49 tY155_49blh 154 14 24:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49blh:Back rootY155_49 tY155_49blh 64 2 35:=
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
def tY155_49bhl:Shape:= ⟨5730710763630451200,70743803957066803200,109296353401164979200⟩
theorem fY155_49bhl:Front rootY155_49 vY155_49 tY155_49bhl 154 25 36:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bhl:Back rootY155_49 tY155_49bhl 64 2 24:=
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
def tY155_49bhhl:Shape:= ⟨2865873228782361600,70100614953135360000,109296353401164979200⟩
theorem fY155_49bhhl:Front rootY155_49 vY155_49 tY155_49bhhl 154 37 42:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY155_49bhhl:Back rootY155_49 tY155_49bhhl 64 2 12:=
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
def tY155_49bhhhll:Shape:= ⟨1433969331251712000,70100614953135360000,109296353401164979200⟩
theorem fY155_49bhhhll:Front rootY155_49 vY155_49 tY155_49bhhhll 154 43 44:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bhhhll:Back rootY155_49 tY155_49bhhhll 64 2 6:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY155_49bhhhlha:Shape:= ⟨979771007352268800,70100614953135360000,109296353401164979200⟩
theorem fY155_49bhhhlha:Front rootY155_49 vY155_49 tY155_49bhhhlha 122 45 45:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bhhhlha:Back rootY155_49 tY155_49bhhhlha 64 2 4:=
  (back (by unfold Three; decide +kernel))
def tY155_49bhhhlhb:Shape:= ⟨979771007352268800,35586515694606796800,55812688251566054400⟩
theorem fY155_49bhhhlhb:Front rootY155_49 vY155_49 tY155_49bhhhlhb 154 45 45:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bhhhlhb:Back rootY155_49 tY155_49bhhhlhb 32 2 4:=
  (back (by unfold Three; decide +kernel))
def tY155_49bhhhh:Shape:= ⟨979771007352268800,70100614953135360000,109296353401164979200⟩
theorem fY155_49bhhhh:Front rootY155_49 vY155_49 tY155_49bhhhh 154 46 47:=
  (front (by unfold Three; decide +kernel))
theorem gY155_49bhhhh:Back rootY155_49 tY155_49bhhhh 64 2 3:=
  (back (by unfold Three; decide +kernel))
theorem checkY155_49 (ha:Ray a):PairCheck rootY155_49 vY155_49 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY155_49 155 49 z ≤ dot vY155_49 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 155 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY155_49a :x.j ≤ 24
    · by_cases hY155_49al :x.j ≤ 13
      · exact pair fY155_49all gY155_49all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY155_49alh gY155_49alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY155_49ah :x.j ≤ 36
      · exact pair fY155_49ahl gY155_49ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY155_49ahh gY155_49ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY155_49b :x.j ≤ 24
    · by_cases hY155_49bl :x.j ≤ 13
      · by_cases hY155_49bll :x.j ≤ 7
        · by_cases hY155_49blll :x.j ≤ 4
          · by_cases hY155_49bllll :x.j ≤ 3
            · by_cases hY155_49blllll :x.j ≤ 2
              · by_cases hY155_49bllllll :x.b ≤ 122
                · exact pair fY155_49blllllla gY155_49blllllla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases hY155_49bllllllb :x.b ≤ 138
                  · exact pair fY155_49bllllllba gY155_49bllllllba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                  · by_cases hY155_49bllllllbb :x.b ≤ 146
                    · by_cases hY155_49bllllllbba :x.b ≤ 142
                      · exact pair fY155_49bllllllbbaa gY155_49bllllllbbaa hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                      · exact pair fY155_49bllllllbbab gY155_49bllllllbbab hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                    · exact pair fY155_49bllllllbbb gY155_49bllllllbbb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY155_49blllllh gY155_49blllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY155_49bllllh gY155_49bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY155_49blllh gY155_49blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY155_49bllh gY155_49bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY155_49blh gY155_49blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY155_49bh :x.j ≤ 36
      · exact pair fY155_49bhl gY155_49bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY155_49bhh :x.j ≤ 42
        · exact pair fY155_49bhhl gY155_49bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY155_49bhhh :x.j ≤ 45
          · by_cases hY155_49bhhhl :x.j ≤ 44
            · exact pair fY155_49bhhhll gY155_49bhhhll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hY155_49bhhhlh :x.b ≤ 122
              · exact pair fY155_49bhhhlha gY155_49bhhhlha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY155_49bhhhlhb gY155_49bhhhlhb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY155_49bhhhh gY155_49bhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY155_49:Packing rootY155_49 vY155_49:=
  ⟨checkY155_49 (Or.inl rfl),checkY155_49 (Or.inr (Or.inl rfl)),checkY155_49 (Or.inr (Or.inr rfl))⟩
def tY155_49:Pass86.Tag:=⟨rootY155_49,vY155_49,by decide,by decide,packY155_49⟩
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
def vY151_60:Shape:= ⟨775410476692817203200,4415269475771991244800,99886000406202777600⟩
def rootY151_60:Shape:= ⟨151,60,18⟩
def tY151_60al:Shape:= ⟨12893472024686557867,135510955977244893867,197878673805188198400⟩
theorem fY151_60al:Front rootY151_60 vY151_60 tY151_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY151_60al:Back rootY151_60 tY151_60al 117 2 54:=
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
def tY151_60ah:Shape:= ⟨6446967820480750934,162857256710430873600,253033703490712089600⟩
theorem fY151_60ah:Front rootY151_60 vY151_60 tY151_60ah 90 31 58:=
  (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY151_60ah:Back rootY151_60 tY151_60ah 150 2 29:=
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
def tY151_60b:Shape:= ⟨12893472024686557867,81211559132343261867,115631779760906743467⟩
theorem fY151_60b:Front rootY151_60 vY151_60 tY151_60b 150 2 58:=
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
theorem gY151_60b:Back rootY151_60 tY151_60b 60 2 58:=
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
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 44
    (Back.join 37
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 51
    (Back.join 48
    (Back.join 46
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 55
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 57
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY151_60 (ha:Ray a):PairCheck rootY151_60 vY151_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY151_60 151 60 z ≤ dot vY151_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY151_60a :x.j ≤ 30
    · exact pair fY151_60al gY151_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY151_60ah gY151_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY151_60b gY151_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY151_60:Packing rootY151_60 vY151_60:=
  ⟨checkY151_60 (Or.inl rfl),checkY151_60 (Or.inr (Or.inl rfl)),checkY151_60 (Or.inr (Or.inr rfl))⟩
def tY151_60:Pass86.Tag:=⟨rootY151_60,vY151_60,by decide,by decide,packY151_60⟩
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
def vY159_48:Shape:= ⟨483161965535791411200,3587199293290915123200,105813954730583654400⟩
def rootY159_48:Shape:= ⟨159,48,14⟩
def tY159_48al:Shape:= ⟨10028334830112153600,125051388238001225143,189521851125563366400⟩
theorem fY159_48al:Front rootY159_48 vY159_48 tY159_48al 90 2 24:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY159_48al:Back rootY159_48 tY159_48al 112 2 46:=
  (Back.join 24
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
    (Back.join 35
    (Back.join 30
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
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
def tY159_48ah:Shape:= ⟨5014464603497472000,157464428701285785600,244676880811087257600⟩
theorem fY159_48ah:Front rootY159_48 vY159_48 tY159_48ah 90 25 46:=
  (Front.join 35
    (front (by unfold Three; decide +kernel))
    (Front.join 41
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY159_48ah:Back rootY159_48 tY159_48ah 145 2 23:=
  (Back.join 12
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
    (Back.join 18
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tY159_48b:Shape:= ⟨10028334830112153600,83166729380840316343,120128182375670970515⟩
theorem fY159_48b:Front rootY159_48 vY159_48 tY159_48b 158 2 46:=
  (Front.join 24
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 35
    (Front.join 30
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 41
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY159_48b:Back rootY159_48 tY159_48b 68 2 46:=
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
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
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
theorem checkY159_48 (ha:Ray a):PairCheck rootY159_48 vY159_48 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY159_48 159 48 z ≤ dot vY159_48 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 159 at hb
  change x.j + y.j ≤ 48 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY159_48a :x.j ≤ 24
    · exact pair fY159_48al gY159_48al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY159_48ah gY159_48ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY159_48b gY159_48b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY159_48:Packing rootY159_48 vY159_48:=
  ⟨checkY159_48 (Or.inl rfl),checkY159_48 (Or.inr (Or.inl rfl)),checkY159_48 (Or.inr (Or.inr rfl))⟩
def tY159_48:Pass86.Tag:=⟨rootY159_48,vY159_48,by decide,by decide,packY159_48⟩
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
def vY122_60:Shape:= ⟨775410476692817203200,3630687294353063270400,85560110788948992000⟩
def rootY122_60:Shape:= ⟨122,60,18⟩
def tY122_60al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fY122_60al:Front rootY122_60 vY122_60 tY122_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY122_60al:Back rootY122_60 tY122_60al 103 2 54:=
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
def tY122_60ah:Shape:= ⟨6446967820480750934,131578854257389363200,204564131948888064000⟩
theorem fY122_60ah:Front rootY122_60 vY122_60 tY122_60ah 90 31 58:=
  (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY122_60ah:Back rootY122_60 tY122_60ah 121 2 29:=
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
def tY122_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY122_60b:Front rootY122_60 vY122_60 tY122_60b 121 2 58:=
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
theorem gY122_60b:Back rootY122_60 tY122_60b 31 2 58:=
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
theorem checkY122_60 (ha:Ray a):PairCheck rootY122_60 vY122_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY122_60 122 60 z ≤ dot vY122_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY122_60a :x.j ≤ 30
    · exact pair fY122_60al gY122_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY122_60ah gY122_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY122_60b gY122_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY122_60:Packing rootY122_60 vY122_60:=
  ⟨checkY122_60 (Or.inl rfl),checkY122_60 (Or.inr (Or.inl rfl)),checkY122_60 (Or.inr (Or.inr rfl))⟩
def tY122_60:Pass86.Tag:=⟨rootY122_60,vY122_60,by decide,by decide,packY122_60⟩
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
def vY126_61:Shape:= ⟨803131929706738176000,3825951854240562739200,44262013917385728000⟩
def rootY126_61:Shape:= ⟨126,61,19⟩
def tY126_61al:Shape:= ⟨12893472024686557867,124079504009897181867,180098362228758391467⟩
theorem fY126_61al:Front rootY126_61 vY126_61 tY126_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY126_61al:Back rootY126_61 tY126_61al 105 2 54:=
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
def tY126_61ahl:Shape:= ⟨7163232505033175040,135893116664705433600,211249590092587929600⟩
theorem fY126_61ahl:Front rootY126_61 vY126_61 tY126_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY126_61ahl:Back rootY126_61 tY126_61ahl 125 2 30:=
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
def tY126_61ahh:Shape:= ⟨3582031125505044480,135893116664705433600,211249590092587929600⟩
theorem fY126_61ahh:Front rootY126_61 vY126_61 tY126_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY126_61ahh:Back rootY126_61 tY126_61ahh 125 2 15:=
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
def tY126_61bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY126_61bll:Front rootY126_61 vY126_61 tY126_61bll 125 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY126_61bll:Back rootY126_61 tY126_61bll 35 2 51:=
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
def tY126_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY126_61blh:Front rootY126_61 vY126_61 tY126_61blh 125 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY126_61blh:Back rootY126_61 tY126_61blh 35 2 44:=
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
def tY126_61bhl:Shape:= ⟨7163232505033175040,46075100396183685120,65889180773248051200⟩
theorem fY126_61bhl:Front rootY126_61 vY126_61 tY126_61bhl 125 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY126_61bhl:Back rootY126_61 tY126_61bhl 35 2 30:=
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
def tY126_61bhh:Shape:= ⟨3582031125505044480,38822212500093849600,60826781859340953600⟩
theorem fY126_61bhh:Front rootY126_61 vY126_61 tY126_61bhh 125 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY126_61bhh:Back rootY126_61 tY126_61bhh 35 2 15:=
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
theorem checkY126_61 (ha:Ray a):PairCheck rootY126_61 vY126_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY126_61 126 61 z ≤ dot vY126_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY126_61a :x.j ≤ 30
    · exact pair fY126_61al gY126_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY126_61ah :x.j ≤ 45
      · exact pair fY126_61ahl gY126_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY126_61ahh gY126_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY126_61b :x.j ≤ 30
    · by_cases hY126_61bl :x.j ≤ 16
      · exact pair fY126_61bll gY126_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY126_61blh gY126_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY126_61bh :x.j ≤ 45
      · exact pair fY126_61bhl gY126_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY126_61bhh gY126_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY126_61:Packing rootY126_61 vY126_61:=
  ⟨checkY126_61 (Or.inl rfl),checkY126_61 (Or.inr (Or.inl rfl)),checkY126_61 (Or.inr (Or.inr rfl))⟩
def tY126_61:Pass86.Tag:=⟨rootY126_61,vY126_61,by decide,by decide,packY126_61⟩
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
def vY150_58:Shape:= ⟨722190554768511590400,4236376784987153203200,51671951895287808000⟩
def rootY150_58:Shape:= ⟨150,58,18⟩
def tY150_58al:Shape:= ⟨12177185803092841412,132185484026248595577,194535944733338265600⟩
theorem fY150_58al:Front rootY150_58 vY150_58 tY150_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY150_58al:Back rootY150_58 tY150_58al 115 2 53:=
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
def tY150_58ah:Shape:= ⟨6446967820480750934,161778691108601856000,251362338954787123200⟩
theorem fY150_58ah:Front rootY150_58 vY150_58 tY150_58ah 90 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY150_58ah:Back rootY150_58 tY150_58ah 149 2 28:=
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
def tY150_58blll:Shape:= ⟨12177185803092841412,78846743398586301742,112458062628405522071⟩
theorem fY150_58blll:Front rootY150_58 vY150_58 tY150_58blll 149 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY150_58blll:Back rootY150_58 tY150_58blll 59 2 51:=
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
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY150_58bllh:Shape:= ⟨11460900703220025600,77432981479835001600,110716962706007529600⟩
theorem fY150_58bllh:Front rootY150_58 vY150_58 tY150_58bllh 149 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY150_58bllh:Back rootY150_58 tY150_58bllh 59 2 49:=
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
def tY150_58blh:Shape:= ⟨10028334830112153600,74599412796421039543,107234865031508143543⟩
theorem fY150_58blh:Front rootY150_58 vY150_58 tY150_58blh 149 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY150_58blh:Back rootY150_58 tY150_58blh 59 2 42:=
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
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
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
def tY150_58bhl:Shape:= ⟨6446967820480750934,67448885841270203734,100939530721540147200⟩
theorem fY150_58bhl:Front rootY150_58 vY150_58 tY150_58bhl 149 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY150_58bhl:Back rootY150_58 tY150_58bhl 59 2 28:=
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
def tY150_58bhhl:Shape:= ⟨2865873228782361600,64707786943990272000,100939530721540147200⟩
theorem fY150_58bhhl:Front rootY150_58 vY150_58 tY150_58bhhl 149 44 50:=
  (front (by unfold Three; decide +kernel))
theorem gY150_58bhhl:Back rootY150_58 tY150_58bhhl 59 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY150_58bhhhl:Shape:= ⟨1433969331251712000,64707786943990272000,100939530721540147200⟩
theorem fY150_58bhhhl:Front rootY150_58 vY150_58 tY150_58bhhhl 149 51 53:=
  (front (by unfold Three; decide +kernel))
theorem gY150_58bhhhl:Back rootY150_58 tY150_58bhhhl 59 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY150_58bhhhhlla:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fY150_58bhhhhlla:Front rootY150_58 vY150_58 tY150_58bhhhhlla 120 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY150_58bhhhhlla:Back rootY150_58 tY150_58bhhhhlla 59 2 4:=
  (back (by unfold Three; decide +kernel))
def tY150_58bhhhhllb:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fY150_58bhhhhllb:Front rootY150_58 vY150_58 tY150_58bhhhhllb 149 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY150_58bhhhhllb:Back rootY150_58 tY150_58bhhhhllb 29 2 4:=
  (back (by unfold Three; decide +kernel))
def tY150_58bhhhhlh:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fY150_58bhhhhlh:Front rootY150_58 vY150_58 tY150_58bhhhhlh 149 55 55:=
  (front (by unfold Three; decide +kernel))
theorem gY150_58bhhhhlh:Back rootY150_58 tY150_58bhhhhlh 59 2 3:=
  (back (by unfold Three; decide +kernel))
def tY150_58bhhhhh:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fY150_58bhhhhh:Front rootY150_58 vY150_58 tY150_58bhhhhh 149 56 56:=
  (front (by unfold Three; decide +kernel))
theorem gY150_58bhhhhh:Back rootY150_58 tY150_58bhhhhh 59 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY150_58 (ha:Ray a):PairCheck rootY150_58 vY150_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY150_58 150 58 z ≤ dot vY150_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY150_58a :x.j ≤ 29
    · exact pair fY150_58al gY150_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY150_58ah gY150_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY150_58b :x.j ≤ 29
    · by_cases hY150_58bl :x.j ≤ 15
      · by_cases hY150_58bll :x.j ≤ 8
        · exact pair fY150_58blll gY150_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY150_58bllh gY150_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY150_58blh gY150_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY150_58bh :x.j ≤ 43
      · exact pair fY150_58bhl gY150_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY150_58bhh :x.j ≤ 50
        · exact pair fY150_58bhhl gY150_58bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY150_58bhhh :x.j ≤ 53
          · exact pair fY150_58bhhhl gY150_58bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY150_58bhhhh :x.j ≤ 55
            · by_cases hY150_58bhhhhl :x.j ≤ 54
              · by_cases hY150_58bhhhhll :x.b ≤ 120
                · exact pair fY150_58bhhhhlla gY150_58bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY150_58bhhhhllb gY150_58bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY150_58bhhhhlh gY150_58bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY150_58bhhhhh gY150_58bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY150_58:Packing rootY150_58 vY150_58:=
  ⟨checkY150_58 (Or.inl rfl),checkY150_58 (Or.inr (Or.inl rfl)),checkY150_58 (Or.inr (Or.inr rfl))⟩
def tY150_58:Pass86.Tag:=⟨rootY150_58,vY150_58,by decide,by decide,packY150_58⟩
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
def vY150_59:Shape:= ⟨748578217221759283200,4312629299152948377600,74173487166142617600⟩
def rootY150_59:Shape:= ⟨150,59,18⟩
def tY150_59al:Shape:= ⟨12177185803092841412,132185484026248595577,194535944733338265600⟩
theorem fY150_59al:Front rootY150_59 vY150_59 tY150_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY150_59al:Back rootY150_59 tY150_59al 115 2 53:=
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
def tY150_59ah:Shape:= ⟨6446967820480750934,161778691108601856000,251362338954787123200⟩
theorem fY150_59ah:Front rootY150_59 vY150_59 tY150_59ah 90 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY150_59ah:Back rootY150_59 tY150_59ah 149 2 29:=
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
def tY150_59bl:Shape:= ⟨12893472024686557867,80258938135064285867,114199189039398929067⟩
theorem fY150_59bl:Front rootY150_59 vY150_59 tY150_59bl 149 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY150_59bl:Back rootY150_59 tY150_59bl 59 2 57:=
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
def tY150_59bh:Shape:= ⟨6446967820480750934,67448885841270203734,100939530721540147200⟩
theorem fY150_59bh:Front rootY150_59 vY150_59 tY150_59bh 149 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY150_59bh:Back rootY150_59 tY150_59bh 59 2 29:=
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
theorem checkY150_59 (ha:Ray a):PairCheck rootY150_59 vY150_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY150_59 150 59 z ≤ dot vY150_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY150_59a :x.j ≤ 29
    · exact pair fY150_59al gY150_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY150_59ah gY150_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY150_59b :x.j ≤ 29
    · exact pair fY150_59bl gY150_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY150_59bh gY150_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY150_59:Packing rootY150_59 vY150_59:=
  ⟨checkY150_59 (Or.inl rfl),checkY150_59 (Or.inr (Or.inl rfl)),checkY150_59 (Or.inr (Or.inr rfl))⟩
def tY150_59:Pass86.Tag:=⟨rootY150_59,vY150_59,by decide,by decide,packY150_59⟩
end
end Koala6979.Solve12.Packs
