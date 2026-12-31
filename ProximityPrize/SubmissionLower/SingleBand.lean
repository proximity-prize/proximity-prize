import ProximityPrize.SubmissionLower.TailGuard
import ProximityPrize.SubmissionLower.SingleAffine
import ProximityPrize.SubmissionLower.SimpleGuard107
import ProximityPrize.SubmissionLower.SevenVault
import ProximityPrize.SubmissionLower.SevenPermit
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical
set_option maxHeartbeats 3200000
def Sheet.singleQuadPage(s:Sheet)(k:Info)(σ:Affine.Scheme)(n:Nodes):=
 SingleAffine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest

def Sheet.singleQuadBase(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let z:=s.z
 let p:=s.p
 let R:=s.R
 decide (FourthMotion.zone a w z p R∧FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
 s.quadVisit k g s.fast 6 6 &&
 (if k.u=7∧k.r=3 then s.quadVisit k g s.fast 6 7 else true) &&
 (if k.quick then
  s.singleQuadPage k (k.prefix g true false) s.fast && s.singleQuadPage k (k.prefix g true true) s.fast &&
  s.singleQuadPage k (k.prefix g false false) s.slow && s.quadVisit k g s.slow 5 6
  else s.singleQuadPage k (Affine.lane k.lane) s.fast)

def Sheet.singleQuadSeven(s:Sheet)(k:Info):=
 decide (k.u=7∧k.r=3∧9≤k.b∧k.b≤17) &&
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.singleQuadPage k (Affine.lane k.lane) s.fast &&
 s.singleQuadPage k (k.seven true) s.slow &&
 s.singleQuadPage k (k.seven false) s.fast &&
 s.quadPrice k s.fast 6 6 &&
 s.quadPrice k s.fast 5 7 &&
 s.quadPrice k s.slow 6 7

def Sheet.singleQuad(s:Sheet)(k:Info)(g:ℕ):=
 if k.u=7∧0<s.slow.origin then s.singleQuadSeven k else s.singleQuadBase k g

def Sheet.singleLinearPage(s:Sheet)(k:Info):=
 SingleAffine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.singleLine(s:Sheet)(k:Info)(g:ℕ):=
 decide (k.u=6∧k.b≤s.a∧6≤s.w∧g≤6) && s.singleLinearPage k &&
  if s.cut=0 then s.bare k else s.paired k g

def Sheet.singleSimple(s:Sheet)(k:Info)(g:ℕ):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 SingleAffine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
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

def Sheet.singleTest(s:Sheet)(k:Info)(g:ℕ):=
 if k.family=2 then s.singleQuad k g else if k.family=1 then s.singleLine k g else s.singleSimple k g

end Aster71.Step14
end
set_option maxHeartbeats 2600000

namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def Sheet.singleCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.singleTest k g && decide (s.cut≤x.trim∧(s.z=s.w→s.p=s.w)) &&
  (x.sevenBasic Aster71.Contact.Triple.Seven.allowed (k.jetFund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def SingleCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.singleCheck k g x=true

def singleScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.singleCheck k g x && singleScan k g (x.upper+1) j rest

theorem singleScanned{xs:List (Sheet×Window)}(hx:singleScan k g i j xs=true):
  SingleCovered k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[singleScan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[singleScan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)

theorem SingleCovered.join(ha:SingleCovered k g i j)(hb:SingleCovered k g j l):SingleCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

theorem Sheet.singleTerms(hc:s.singleCheck k g x=true):
  s.singleTest k g=true∧s.cut≤x.trim∧(s.z=s.w→s.p=s.w) ∧
  (x.sevenBasic Aster71.Contact.Triple.Seven.allowed (k.jetFund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true:=by
 rw[singleCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end Aster71.Step14
