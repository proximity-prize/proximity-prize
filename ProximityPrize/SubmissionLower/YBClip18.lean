import ProximityPrize.SubmissionLower.QuickTier18
import ProximityPrize.SubmissionLower.YJoint18
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Swell.YClip18
open Biv Banner Contact 
def passesRush18(b u g y a w l c i:ℕ)(x:Swell.Block):Bool:=
 if y=0 then x.shortBill18 b u a w l c i else
 let r:=a+w-y
 let t:=b+g
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤r∧a-b≤r-t∧(i=132024*b∨132145*b≤ i)∧132145*b≤j ∧
  e*(j+178295-131071-953)+j+131071*(a-b)≤m*178295) &&
 Bevel.ready a w w w r && Bevel.ready (a-b) (w-u) (w-u) (w-u) (r-t) &&
 Bevel.cornerB b u a w w w r u u t l m e δ c i 953 &&
 Bevel.cornerB b u a w w w r u u t l m e δ c (max i (132145*b)) 1074 &&
 Bevel.cornerB b u a w w w r u u t l m e δ c j 953 &&
 Bevel.cornerB b u a w w w r u u t l m e δ c j 1074 &&
 Bevel.speedMeter b u a w r t m e δ
theorem passesRush18_eq : passesRush18=passes:=by
 funext b u g y a w l c i x
 simp only[passesRush18,passes,shortBill18_eq,Bevel.speedMeter_eq] <;> try rfl
end Aster71.Swell.YClip18
namespace Aster71.Swell.YClip18
open Biv Banner Contact 
def Window.passesRush18(b u g p loss i:ℕ)(row:Lane18)(z:Window):Bool:=
 decide (z.a≤z.l) && YClip18.passesRush18 b u g z.trim z.a z.w z.l z.tier.cap i z.block &&
  z.tier.fastTier18 row b u z.a z.w z.l z.block.scale p loss
theorem Window.passesRush18_eq : Window.passesRush18=Window.passes:=by
 funext b u g p loss i row z
 simp only[Window.passesRush18,Window.passes,YClip18.passesRush18_eq,Tiers.fastTier18_eq] <;> try rfl
end Aster71.Swell.YClip18
namespace Aster71.Swell.YClip18
def readyRush18(b u g p loss j:ℕ)(row:Lane18):ℕ→ List Window→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>z.passesRush18 b u g p loss i row && readyRush18 b u g p loss j row (z.block.top+1) zs
theorem readyRush18_eq : readyRush18=ready:=by
 funext b u g p loss j row i zs
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=> rw[readyRush18,ready,ih,Window.passesRush18_eq]
end Aster71.Swell.YClip18
end
