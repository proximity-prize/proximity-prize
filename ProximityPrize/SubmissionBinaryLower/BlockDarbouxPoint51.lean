import ProximityPrize.SubmissionBinaryLower.BlockDarbouxEven51
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixResultantScale6407
import Mathlib.Algebra.Squarefree.Basic
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD B6407Prefix
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
namespace Jet51
section
omit [CharP K 2]
variable {p q : BiPoly K} {w m n : ℕ}
end
variable {h f W : BiPoly K} {w t : ℕ}
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD B6407Prefix
open scoped Classical
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 260000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
namespace Jet51
open B6401KerDOrders
variable {p q : BiPoly K} {m n i j : ℕ}
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD B6407Prefix
open scoped Classical
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 700000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
namespace Jet51
open B6401KerDOrders
section
omit [CharP K 2]
variable (x y : K)
end
variable {h f B g W : BiPoly K} (x y : K)
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD B6407Prefix
open scoped Classical
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 700000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
namespace Jet51
open B6401KerDOrders
section
variable {L P Q A B h f W : BiPoly K}
end
structure Ratio51 (P Q : K[X]) where
 H : K[X]
 d : K[X]
 hn : H≠0
 dn : d≠0
 hp : P=d*H
 hq : Q=d*H.derivative
 rel : IsCoprime H H.derivative
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD B6407Prefix
open scoped Classical
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 700000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
namespace Jet51
open B6401KerDOrders
section
end
section
end
section
variable {L : Type} [Field L] [CharP L 2] (i : K →+* L)
omit [CharP L 2] [CharP K 2]
end
section
variable {L : Type} [Field L] [CharP L 2] (i : K →+* L)
def GoodJet (B g : BiPoly K) (m : ℕ) (x y : K) :=
 ∃ r : ℕ, r%2=0 ∧ OrdinaryOrder (shiftBi x y g) r ∧ ¬OrdinaryOrder (shiftBi x y g) (r+1) ∧
  OrdinaryOrder (shiftBi x y B) (3*m+2*r)
def GoodFactor (B g : BiPoly K) (a b c δ R J : K[X]) :=
 ∀ x : L, (J.map i).eval x=0 →
  ((heval a b c δ R).map i).derivative.eval x≠0 ∧
  (δ.map i).eval x≠0 ∧
  GoodJet (B.map (mapRingHom i)) (g.map (mapRingHom i)) 1 x
   ((R.map i).eval x/(δ.map i).eval x)
end
section
end
section
end
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
