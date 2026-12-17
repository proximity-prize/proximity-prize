import ProximityPrize.SubmissionLower.Jet91Volume
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCore
set_option autoImplicit false
set_option Elab.async false
namespace Jet91
noncomputable section
open Finset
open K1_13 (Shape)
open K1_13_6_2_4_1 (Grade)
open Koala6978.Jet4.Subcase2bCore (ambientMixZ)

def sum91 (c:Fin 5 → Wide) (t:Grade) : Wide :=
  ⟨⟨∑i,t i*(c i).L.b,∑i,t i*(c i).L.j,∑i,t i*(c i).L.t⟩,∑i,t i*(c i).u,∑i,t i*(c i).v⟩

def geom91 (A:Shape) (W:Wide) : ℚ :=
  60 * coeff5 W.L.b W.L.j W.L.t W.u W.v A.b A.j A.t

def cap (W:Wide) : Contact83Low48Price.BentCap := (W.L,W.H)
def graphDown (W:Wide) : Shape := ⟨W.L.b-1,W.L.j-4,W.L.t-2⟩
def priceZ (A:Shape) (c:Fin 5 → Wide) : ℤ :=
  ambientMixZ (cap (c 0)) (cap (c 1)) (cap (c 2)) (cap (c 3)) (cap (c 4))
  - 2 * (c 3).v * (c 4).v *
    ambientMixZ (cap (c 0)) (cap (c 1)) (⟨0,0,0⟩,1) (A,0) (graphDown (c 2),0)
end
end Jet91

