import ProximityPrize.SubmissionLower.TailGuard
import ProximityPrize.SubmissionLower.UpperSingleAffine
import ProximityPrize.SubmissionLower.SimpleGuard107
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical
def Sheet.upperSingleQuadPage(s:Sheet)(k:Info)(σ:Affine.Scheme)(n:Nodes):=
 UpperSingleAffine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest

def Sheet.upperSingleQuadBase(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let z:=s.z
 let p:=s.p
 let R:=s.R
 decide (FourthMotion.zone a w z p R∧FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
 s.quadVisit k g s.fast 6 6 &&
 (if k.u=7∧k.r=3 then s.quadVisit k g s.fast 6 7 else true) &&
 (if k.quick then
  s.upperSingleQuadPage k (k.prefix g true false) s.fast && s.upperSingleQuadPage k (k.prefix g true true) s.fast &&
  s.upperSingleQuadPage k (k.prefix g false false) s.slow && s.quadVisit k g s.slow 5 6
  else s.upperSingleQuadPage k (Affine.lane k.lane) s.fast)

def Sheet.upperSingleQuadSeven(s:Sheet)(k:Info):=
 decide (k.u=7∧k.r=3∧9≤k.b∧k.b≤17) &&
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.upperSingleQuadPage k (Affine.lane k.lane) s.fast &&
 s.upperSingleQuadPage k (k.seven true) s.slow &&
 s.upperSingleQuadPage k (k.seven false) s.fast &&
 s.quadPrice k s.fast 6 6 &&
 s.quadPrice k s.fast 5 7 &&
 s.quadPrice k s.slow 6 7

def Sheet.upperSingleQuad(s:Sheet)(k:Info)(g:ℕ):=
 if k.u=7∧0<s.slow.origin then s.upperSingleQuadSeven k else s.upperSingleQuadBase k g

def Sheet.upperSingleLinearPage(s:Sheet)(k:Info):=
 UpperSingleAffine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.upperSingleLine(s:Sheet)(k:Info)(g:ℕ):=
 decide (k.u=6∧k.b≤s.a∧6≤s.w∧g≤6) && s.upperSingleLinearPage k &&
  if s.cut=0 then s.bare k else s.paired k g

def Sheet.upperSingleSimple(s:Sheet)(k:Info)(g:ℕ):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 UpperSingleAffine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
 if k.u=5∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-5≤ s.a-k.b-(s.w-5) ∧
   2*(s.cut+g-5)≤ s.w-5∧5≤ s.cut+g) &&
  s.fast.test (SlopeTrim.FiveOrder.plan s.a s.w k.b s.cut g) s.w
   (simpleIndex k.lane k.b k.u) 5 s.c
 else if k.u=7∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-7≤ s.a-k.b-(s.w-7) ∧
   2*(s.cut+g-7)≤ s.w-7∧7≤ s.cut+g) &&
  s.fast.test (SlopeTrim.TailOrder.plan s.a s.w k.b s.cut g) s.w
   (simpleIndex k.lane k.b k.u) 6 s.c
 else
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 3) s.w (simpleIndex k.lane k.b k.u) 3 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 4) s.w (simpleIndex k.lane k.b k.u) 4 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w (simpleIndex k.lane k.b k.u) 5 s.c &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w (simpleIndex k.lane k.b k.u) 6 s.c else true)

def Sheet.upperSingleTest(s:Sheet)(k:Info)(g:ℕ):=
 if k.family=2 then s.upperSingleQuad k g else if k.family=1 then s.upperSingleLine k g else s.upperSingleSimple k g

end Aster71.Step14
end
