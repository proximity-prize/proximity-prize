import ProximityPrize.SubmissionLower.EightJoin18
import ProximityPrize.SubmissionLower.YBClip18
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Swell.BMSmall18
open Biv Banner Contact 
def passesRush18(b u g p i:ℕ)(row:Lane18)(z:YClip18.Window):Bool:=
 decide (z.a≤z.l∧z.w≤z.a∧z.w-u≤z.a-b) &&
 YClip18.passesRush18 b u g z.trim z.a z.w z.l z.tier.cap i z.block &&
 test z.tier row b u z.a z.w z.l z.block.scale p
theorem passesRush18_eq : passesRush18=passes:=by
 funext b u g p i row z
 simp only[passesRush18,passes,YClip18.passesRush18_eq] <;> try rfl
end Aster71.Swell.BMSmall18
namespace Aster71.Swell.BMSmall18
def readyRush18(b u g p j:ℕ)(row:Lane18):ℕ→ List YClip18.Window→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>passesRush18 b u g p i row z && readyRush18 b u g p j row (z.block.top+1) zs
theorem readyRush18_eq : readyRush18=ready:=by
 funext b u g p j row i zs
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=> rw[readyRush18,ready,ih,passesRush18_eq]
end Aster71.Swell.BMSmall18
end
