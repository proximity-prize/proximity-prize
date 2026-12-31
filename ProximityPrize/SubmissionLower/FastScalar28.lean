import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Lie
import ProximityPrize.SubmissionLower.FastScalar27
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
section
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
end Aster71.Deck
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {J:Type} {I₀ I₁ I₂ I₃:Finset J}
  {j₀:J→Coord→E} {v₀:J→Scale Φ} {ζ:J→E}
  {A₀ C₀:ℚ} {b₀ u₀ l₀:ℕ}
open Layers
structure Setting (B₀:Box Coord) (H:MvPolynomial Coord E)
    (φ:MvPolynomial Coord E →ₐ[E] Φ) (b₀ u₀ l₀:ℕ)
    (I₀:Finset J) (j₀:J→Coord→E) (v₀:J→Scale Φ) (A₀ C₀:ℚ):Prop where
  size:0< l₀
  model:Census.Model B₀ H b₀ u₀
  scene:Box.Scene B₀ H I₀ j₀ (fun _=> 1) (A₀/(l₀:ℚ)^2) C₀
  ker:RingHom.ker φ.toRingHom=Ideal.span {H}
  points: ∀ z∈I₀,Local (v₀ z) φ.toRingHom (j₀ z)
end Aster71.Deck
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
end Aster71.Deck
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {J:Type} {I₀ I₁ I₂ I₃:Finset J}
  {j₀:J→Coord→E} {v₀:J→Scale Φ} {ζ:J→E}
  {A₀ C₀:ℚ} {b₀ u₀ l₀:ℕ}
open Layers
end Aster71.Deck
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {J:Type} {I₀ I₁ I₂ I₃:Finset J}
  {j₀:J→Coord→E} {v₀:J→Scale Φ} {ζ:J→E}
  {A₀ C₀:ℚ} {b₀ u₀ l₀:ℕ}
open Layers
variable {d₀:Derivation ℤ E E}
open Koala73.Loom
end Aster71.Deck
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {J:Type} {I₀ I₁ I₂ I₃:Finset J}
  {j₀:J→Coord→E} {v₀:J→Scale Φ} {ζ:J→E}
  {A₀ C₀:ℚ} {b₀ u₀ l₀:ℕ}
open Layers
variable {d₀:Derivation ℤ E E}
open Koala73.Loom
end Aster71.Deck
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
def Prior (a b i j c d:ℕ):=
  i*a+j*b<c*a+d*b∨i*a+j*b=c*a+d*b∧i<c
def Lower (K:Type) [Field K] [Algebra K Φ] (x y:Φ) (a b c d:ℕ):=
  Submodule.span K {z | ∃ i j,Prior a b i j c d∧z=x^i*y^j}
structure Lead (K:Type) [Field K] [Algebra K Φ] (x y:Φ) (a b q c d:ℕ):Prop where
  fits:c*a+d*b≤q
  lower:x^c*y^d∈Lower K x y a b c d
end Aster71.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
abbrev Strips (a b c d r:ℕ):=(Fin c × Fin (r/b+1)) ⊕ (Fin (r/a+1) × Fin d)
def value (x y:Φ) (a b c d r:ℕ):Strips a b c d r→Φ:=
  Sum.elim (fun ij=> x^ij.1.val*y^ij.2.val) (fun ij=> x^ij.1.val*y^ij.2.val)
def rows (K:Type) [Field K] [Algebra K Φ] (x y:Φ) (a b c d r:ℕ):=
  Submodule.span K (Set.range (value x y a b c d r))
instance:Module.Finite K (rows K x y a b c d r):=
  Module.Finite.span_of_finite _ (Set.finite_range _)
end Aster71.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
def axis (φ:MvPolynomial Coord E →ₐ[E] Φ) (ι:Coord):=φ (MvPolynomial.X ι)
def outside (ι:Coord):={i:Coord | i≠ι∧i≠3}
def base (φ:MvPolynomial Coord E →ₐ[E] Φ) (ι:Coord):=
  IntermediateField.adjoin E (axis φ '' outside ι)
end Aster71.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
open AlgebraicIndependent in
theorem intersect {I:Type} [Nonempty I] {u:I→Φ} (hu:AlgebraicIndependent E u)
    (hz: ∀ i,IsAlgebraic (IntermediateField.adjoin E (u '' ({i}ᶜ:Set I))) z) :
    IsAlgebraic E z:=by
  let B (i:I):=u '' ({i}ᶜ:Set I)
  have hb:(matroid E Φ).Indep (⋃ i,B i):=
    (matroid_indep_iff.mpr hu.to_subtype_range).subset
      (Set.iUnion_subset fun _=> Set.image_subset_range _ _)
  have he:(⋂ i,B i)=∅:=by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨j,_,rfl⟩:=Set.mem_iInter.mp hx (Classical.arbitrary I)
    obtain ⟨k,hk,he⟩:=Set.mem_iInter.mp hx j
    exact hk (hu.injective he)
  have hc:z∈(matroid E Φ).closure (⋂ i,B i):=by
    rw [Matroid.closure_iInter_eq_iInter_closure_of_iUnion_indep B hb]
    refine Set.mem_iInter.mpr fun i=> ?_
    rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (hz i)
  rw [he,matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty] at hc
  exact Subalgebra.isAlgebraic_of_isAlgebraic_bot hc
end Aster71.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
structure Cut (φ:MvPolynomial Coord E →ₐ[E] Φ) (ι:Coord) (w₁:Coord→ℕ) (q:ℕ):Prop where
  diff:ι≠3
  pos₁:0<w₁ ι
  pos₂:0<w₁ 3
  leads: ∃ c d,Lead (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) q c d
end Aster71.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
end Aster71.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
end Aster71.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
end Aster71.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
def Quiet (K:Type) [Field K] [Algebra K Φ] (δ:Derivation ℤ Φ Φ):=
  ∀ k,δ (algebraMap K Φ k)=0
end Aster71.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
end Aster71.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
structure Partial (φ:MvPolynomial Coord E →ₐ[E] Φ) (ι:Coord) (δ:Derivation ℤ Φ Φ):Prop where
  quiet:Quiet E δ
  own:δ (axis φ ι)=1
  rest: ∀ i∈outside ι,δ (axis φ i)=0
structure Flow (φ:MvPolynomial Coord E →ₐ[E] Φ) (d₀:Derivation ℤ E E)
    (D₀:Derivation ℤ Φ Φ):Prop where
  start: ∀ c,D₀ (algebraMap E Φ c)=algebraMap E Φ (d₀ c)
  next: ∀ i:Coord,∀ h:i<3,D₀ (axis φ i)=axis φ ⟨i.val+1,by omega⟩
end Aster71.Plane
end
end
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
theorem q1239 (hf:f≠0) {x:Φ} (hs:score v 0 f< v.val x) :
    score v 0 f+1≤v.val x:=by
  obtain ⟨j,_,he,_⟩:=v.first 0 hf
  rw [zero_mul,add_zero] at he
  rw [←he] at hs ⊢
  exact v.jump hs
theorem q1238 (hz:Holds v z 0) (hμ:0< μ) (hf:f≠0)
    (he:0≤η) (ht:η*lift v μ z f≤1) :
    Prices v η (taylor z f) f.natDegree (score v 0 f) (lift v μ z f):=by
  have hp:=q132 hz hμ hf
  refine ⟨hp.low,hp.high,hp.plain,fun i hi=> ?_⟩
  rcases le_or_gt (lift v μ z f) (i:ℚ) with h|h
  · linarith only [hp.plain i hi,mul_le_mul_of_nonneg_left h he]
  have hj:=q1239 hf (show score v 0 f< v.val ((taylor z f).coeff i) by
    linarith only [hp.tilt i hi,mul_lt_mul_of_pos_left h hμ])
  linarith only [hj,ht,mul_nonneg he (Nat.cast_nonneg (α:=ℚ) i)]
theorem paired_lift (hv:Steady v δ) (hz:Holds v z 0) (hc:δ z=0) (hμ:0<μ)
    (hf:f≠0) (ha:0<lift v μ z f) :
    Holds v (resultant f (coeffDer δ f) f.natDegree f.natDegree)
      (2*f.natDegree*score v 0 f+lift v μ z f):=by
  rw [←q252 f (show (coeffDer δ f).natDegree≤f.natDegree from q134 δ 1 _) z,
    q615 hc]
  have aux {r:ℚ} (hp:Prices v r (taylor z f) f.natDegree (score v 0 f) (lift v μ z f))
      (hr:0≤r) (h:1≤r*lift v μ z f) :
      Holds v (resultant (taylor z f) (coeffDer δ (taylor z f)) f.natDegree f.natDegree)
        (2*f.natDegree*score v 0 f+lift v μ z f):=by
    refine (q133 hp (hp.steady hv) hr).mono ?_
    linarith only [mul_le_mul_of_nonneg_right h ha.le]
  rcases le_total 1 (μ*lift v μ z f) with he|_
  · exact aux (q132 hz hμ hf) hμ.le he
  have hi:=inv_mul_cancel₀ ha.ne'
  exact aux (q1238 hz hμ hf (inv_nonneg.mpr ha.le) hi.le) (inv_nonneg.mpr ha.le) hi.ge
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
end Aster71.Gauge
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {J:Type} {I₀ I₁ I₂ I₃:Finset J}
  {j₀:J→Coord→E} {v₀:J→Scale Φ} {ζ:J→E}
  {A₀ C₀:ℚ} {b₀ u₀ l₀:ℕ}
open Layers
variable {d₀:Derivation ℤ E E}
end Aster71.Deck
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Aster71
section
noncomputable section
namespace Scalar7109.Biv
open Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem q1242 (hd:0<d) (a w n:ℕ) :
    Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n:=by
  unfold Contact.columns
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩:=Contact.entry.mp hx
    exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
  intro x hx he
  obtain ⟨h₁,h₂⟩:=Contact.entry.mp hx
  apply Nat.sub_eq_zero_of_le
  by_contra! h
  apply he
  exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm];exact h.le)),h₂⟩
def columnsFast (a w d n:ℕ):=
  let k:=min a (n/d)
  n*massFast k w-d*degFast k w
theorem q1240 (hd:0<d) (ha:w≤a) (hw:d*w≤n) :
    Contact.columns a w w d n=columnsFast a w d n:=by
  have hh:=(Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw [mul_comm];exact hw)
  rw [q1242 hd,linear_fast (le_min ha hh)
    (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
      (Nat.mul_div_le n d))]
  rfl
theorem sources:Contact.TwoSurpluses:=by
  constructor
  · rewrite [primary_cost,linear_fast (by decide) (by decide)]
    decide +kernel
  rewrite [cost_fast (by decide:63000≤148213) 110060,
    linear_fast (a:=148213) (w:=20813) (by decide) (by decide),
    linear_fast (a:=146311) (w:=18851) (by decide) (by decide),
    linear_fast (a:=144293) (w:=16757) (by decide) (by decide),
    linear_fast (a:=142131) (w:=14495) (by decide) (by decide),
    linear_fast (a:=139780) (w:=12003) (by decide) (by decide),
    linear_fast (a:=137166) (w:=9164) (by decide) (by decide),
    linear_fast (a:=134148) (w:=5673) (by decide) (by decide),
    linear_fast (a:=146311) (w:=20813) (by decide) (by decide),
    linear_fast (a:=144293) (w:=18851) (by decide) (by decide),
    linear_fast (a:=142131) (w:=16757) (by decide) (by decide),
    linear_fast (a:=139780) (w:=14495) (by decide) (by decide),
    linear_fast (a:=137166) (w:=12003) (by decide) (by decide),
    linear_fast (a:=134148) (w:=9164) (by decide) (by decide),
    linear_fast (a:=130356) (w:=5673) (by decide) (by decide),
    linear_fast (a:=148213) (w:=63000) (by decide) (by decide)]
  decide +kernel
end Scalar7109.Biv
end
end
section
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {Y₀:ℕ}
structure Plain (a w z p Y₀ m:ℕ):Prop extends Fit a w z p Y₀ where
  third_full:w≤z
  pair_full:w≤p
  bound:3*m+5*Y₀≤3*a+w
theorem edge_plain {A B C D T P W Z₀ J:ℕ}
    (hJ:J=C+2*D) (hS:B+2*C+3*D+s=W)
    (hA:T=min A s)
    (hw:0< m→3*(m+s)+8*J≤4*W)
    (hp:W≤P) (hz:W≤Z₀) :
    m-Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))=m-edge T (Z₀-D):=by
  rcases Nat.eq_zero_or_pos m with he|he
  · simp [he]
  let U:=min m (edge T (Z₀-D))
  have h₁:U≤m:=min_le_left ..
  have h₂:U≤3*T:=(min_le_right ..).trans (min_le_left ..)
  have h₃:=hw he
  have h₄:U≤Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)):=by
    have h₀:U+2*J≤W:=by omega
    unfold Tickets.pairedGain Tickets.gain Tickets.limit
    dsimp only
    repeat' first | apply le_min | rw [Nat.le_div_iff_mul_le (by decide)]
    all_goals omega
  have h₅:Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))≤edge T (Z₀-D):=by
    let e:=min (Z₀-D) (P-(C+D))
    have he:Tickets.pairedGain A B C s (Z₀-D) (P-(C+D))≤Tickets.gain A B C s e:=min_le_left ..
    have ht:Tickets.gain A B C s e≤edge T e:=by
      rw [hA]
      rcases le_total A s with h|h
      · rw [min_eq_left h]
        exact min_le_left ..
      rw [min_eq_right h]
      exact (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
    refine (he.trans ht).trans ?_
    exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
  unfold U at h₄
  omega
theorem wide_split (hn:h+3*q≤3*n) (e:ℕ) :
    (∑ s∈range n,(h-level e s)) =
      (∑ s∈range n,spent e q h s)+rowGain e h q:=by
  have ha:=row_split (show h≤n+h by omega) (show q≤n+h by omega) e
  rw [sum_range_add,sum_range_add] at ha
  have hl:(∑ s∈range h,(h-level e (n+s)))=0:=by
    refine sum_eq_zero fun s _=> ?_
    unfold level;omega
  have hr:(∑ s∈range h,spent e q h (n+s))=0:=by
    refine sum_eq_zero fun s _=> ?_
    unfold spent level
    split <;> omega
  rwa [hl,hr,add_zero,add_zero] at ha
theorem on_row (h:Plain a w z p Y₀ m) (hi:i< Y₀) (hj:j< Y₀-i)
    (hd:d< j/2+1) (hs:s< w+d-2*j+1)
    (ht:t≤a-w-i+s+j)
    (ht':min (a-w-i+s+j-t) s=q) :
    Tickets.Joint.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
      height a w i j m - (s+edge q (z-d)):=by
  have ha:=h.tall
  have hw:=h.narrow
  have h₀:=h.bound
  have h₁:=h.pair_full
  have h₂:=h.third_full
  have hm:w+d-2*j-s+2*(j-2*d)+3*d+s=w:=by omega
  have hs':w-(w+d-2*j-s+2*(j-2*d)+3*d)=s:=by omega
  rw [Tickets.Joint.fee,Tickets.Joint.saved,hs',←Nat.sub_sub]
  rw [edge_plain (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
    (by omega) h₁ h₂]
  unfold height
  omega
theorem release_eq (h:Plain a w z p Y₀ m) (hi:i< Y₀) (hj:j< Y₀-i)
    (hd:d< j/2+1) (hs:s< w+d-2*j+1) :
    Hinge.charge w z p m (point a w i j d s)=height a w i j m - ridge (z-d) s:=by
  have hh:=on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
  simp only [Nat.sub_zero] at hh
  exact hh
theorem take_eq (h:Plain a w z p Y₀ m) (hi:i< Y₀) (hj:j< Y₀-i)
    (hd:d< j/2+1) (hs:s< w+d-2*j+1) :
    paid a w z p Y₀ m (point a w i j d s) =
      if Y₀-i-j≤s then height a w i j m - ((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0:=by
  have ha:=h.tall
  have hw:=h.narrow
  simp only [paid,kept_iff h.toFit hi hj hd hs]
  split
  next hv =>
    have hdg:=(info h.toFit hi hj hd hs).1
    let r:=offset (a+w-Y₀) (a-i)
    have hr:a-w-i+s+j-r=s-(Y₀-i-j):=by unfold r offset;omega
    rw [charge,hdg]
    have hh:=on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
      (by omega)
    unfold ridge
    rw [←add_assoc,Nat.add_sub_of_le hv]
    exact hh
  rfl
theorem point_sum (h:Plain a w z p Y₀ m) (hi:i< Y₀) (hj:j< Y₀-i)
    (hd:d< j/2+1) :
    (∑ s∈range (w+d-2*j+1),Hinge.charge w z p m (point a w i j d s)) =
      (∑ s∈range (w+d-2*j+1),paid a w z p Y₀ m (point a w i j d s)) +
        rowGain (z-d) (height a w i j m) (Y₀-i-j):=by
  have hh:=h.bound
  have hw:=h.narrow
  have he:=wide_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
    (by unfold height;omega) (z-d)
  refine (sum_congr rfl fun s hs=> release_eq h hi hj hd (mem_range.mp hs)).trans
    (he.trans (congrArg (fun n=> n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
  exact sum_congr rfl fun s hs=> (take_eq h hi hj hd (mem_range.mp hs)).symm
theorem displayed (h:Plain a w z p Y₀ m) :
    (∑ x∈(board w Y₀).image (display a w),Hinge.charge w z p m x) =
      (∑ x∈(board w Y₀).image (display a w),paid a w z p Y₀ m x) +
      savings a w z Y₀ m:=by
  rw [sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
  unfold board savings
  simp only [sum_sigma,display]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi=> ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j hj=> ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun d hd=> point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)
theorem charge_sum (h:Plain a w z p Y₀ m) :
    (∑ x∈Hinge.pool a w z p,Hinge.charge w z p m x) =
      bill a w z p (a+w-Y₀) m+savings a w z Y₀ m:=by
  have hs:tiles a w z p (a+w-Y₀)⊆Hinge.pool a w z p:=by
    rw [tiles];exact filter_subset _ _
  have hp: ∑ x∈Hinge.pool a w z p,paid a w z p Y₀ m x=bill a w z p (a+w-Y₀) m:=by
    rw [←sum_subset hs (f:=paid a w z p Y₀ m) (fun x _ hx=> by rw [paid,if_neg hx])]
    exact sum_congr rfl fun x hx=> by rw [paid,if_pos hx]
  have hv:=board_inside h.toFit
  rw [←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p Y₀ m),displayed h,add_assoc]
  exact congrArg (fun n=> n+_) (sum_congr rfl fun x hx=> off_board h.toFit
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
end Aster71.Bevel.Flat
end
end
open Aster71
section
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {Y₀:ℕ}
open Aster71.Biv
variable {Y₁ δ:ℕ}
theorem Plain.exact (h:Plain a w z p Y₀ m) :
    bulk a w z p m=bill a w z p (a+w-Y₀) m+fastLine a w Y₀ m:=by
  have hz:surplus a w z Y₀ m=0:=by
    refine sum_eq_zero ?_
    rintro ⟨i,j,d,r⟩ hv
    have ht:=h.third_full
    have hr:=h.bound
    have hw:=h.narrow
    obtain ⟨hi,hj,hd,hh⟩:=mem_pocket.mp hv
    have hl:corner a w z m ⟨i,j,d,r⟩=0:=by
      change height a w i j m-r-4*(z-d)=0
      unfold height; omega
    rw [hl];rfl
  unfold bulk
  rw [Flat.charge_sum h,split_gain,hz,add_zero,fastLine_eq]
def easy (a w y m:ℕ):=2*w≤a∧2*y≤w∧3*m+5*y≤3*a+w
instance:Decidable (easy a w Y₀ m):=by unfold easy;infer_instance
theorem plain_of (h:easy a w Y₀ m):Plain a w w w Y₀ m:=by
  obtain ⟨ha,hy,hm⟩:=h
  exact ⟨⟨ha,hy,by omega,by omega⟩,le_rfl,le_rfl,hm⟩
def check (p:ℕ→Bool):ℕ→Bool
  | 0=> true
  | n+1=> p n && check p n
theorem checked {p:ℕ→Bool} (h:check p n=true) (hi:i< n):p i=true:=by
  induction n with
  | zero=> omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
    · exact h.1
    exact ih h.2 he
def hotTest (a w m:ℕ):=
  let n:=max m (a+2*w)
  decide (w≤a∧costFast a w n≤n*massFast a w-degFast a w)
theorem hotTest_sound (h:hotTest a w m=true) :
    ∃ n,m≤n∧DoubleCut.BalancedC a w w w n:=by
  simp only [hotTest,decide_eq_true_eq] at h
  refine ⟨max m (a+2*w),le_max_left ..,full_balance (by omega) le_rfl (z:=w) ?_⟩
  refine ⟨le_max_right ..,?_⟩
  rw [cost_fast h.1,linear_fast h.1 (show 1*a≤max m (a+2*w) by omega),one_mul]
  exact h.2
def bulkTest (b u a w m j δ:ℕ):=
  decide (w≤a∧w-u≤a-b∧costFast a w m≤δ+costFast (a-b) (w-u) (m-j))
theorem bulkTest_sound (h:bulkTest b u a w m j δ=true) :
    bulk a w w w m≤δ+bulk (a-b) (w-u) (w-u) (w-u) (m-j):=by
  simp only [bulkTest,decide_eq_true_eq] at h
  rw [full_bulk (by omega) le_rfl,full_bulk (by omega) le_rfl,cost_fast h.1,cost_fast h.2.1]
  exact h.2.2
def step (b u a w Y₀ Y₁ m j δ:ℕ):=
  let out:=fastLine (a-b) (w-u) Y₁ (m-j)
  let income:=fastLine a w Y₀ m+δ
  decide (out≤ income) && bulkTest b u a w m j (income-out)
theorem step_sound (h:Plain a w w w Y₀ m)
    (h':Plain (a-b) (w-u) (w-u) (w-u) Y₁ (m-j))
    (he:step b u a w Y₀ Y₁ m j δ=true) :
    bill a w w w (a+w-Y₀) m ≤
    δ+bill (a-b) (w-u) (w-u) (w-u) (a-b+(w-u)-Y₁) (m-j):=by
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at he
  have hb:=bulkTest_sound he.2
  rw [h.exact,h'.exact] at hb
  omega
def localTrim (b u a w y t:ℕ):=min y ((3*(a-b)+(w-u)-3*t)/5)
def localCap (b u a w y t:ℕ):=a+w-localTrim b u a w y t
def testOrder (b u a w y l t j δ:ℕ):=
  let z:=localTrim b u a w y t
  let v:=z+l-(b+u)
  decide (b+u≤l+z∧easy a w z t∧easy (a-b) (w-u) v (t-j)) &&
    step b u a w z v t j δ
def meter (b u a w y l m e δ:ℕ):=
  decide (b≤a∧u≤w∧l≤a+w-y) && hotTest (a-b) (w-u) m &&
  check (fun j=> testOrder b u a w y l (m-e*j) j δ) (b+u+1)
theorem local_fee [CharP k 2130706433] (hH:H∈frame k b u u u l)
    (h:meter b u a w Y₀ l m e δ=true)
    (hp:Precision α β H j) (hj:j≤b+u) (d n:ℕ) :
    finrank k ((stock k a w w w (a+w-Y₀) d n).map
      (modTestC H α β (a-b) (w-u) (w-u) (w-u)
        (localCap b u a w Y₀ (m-e*j)-l) (m-e*j)))≤δ:=by
  simp only [meter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hl⟩,ht⟩,hs⟩:=h
  obtain ⟨t,ht,hB⟩:=hotTest_sound ht
  have he:=checked hs (Nat.lt_succ_of_le hj)
  simp only [testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hz,hi,hv⟩,hs⟩:=he
  let z:=localTrim b u a w Y₀ (m-e*j)
  have hc:a+w-Y₀≤localCap b u a w Y₀ (m-e*j):=
    Nat.sub_le_sub_left (min_le_left ..) _
  have hl':stock k a w w w (a+w-Y₀) d n ≤
      frame k a w w w (localCap b u a w Y₀ (m-e*j)):=by
    intro P hP
    obtain ⟨h0,h1,h2,h3,h4⟩:=joint_box.mp (stock_le hP)
    exact joint_box.mpr ⟨h0,h1,h2,h3,h4.trans hc⟩
  have hx:=modTest_boundC hH hb hu hu hu (hl.trans hc) hp hB
    (show m-e*j-j≤t by omega) _ hl'
  apply Nat.le_of_add_le_add_right
  refine hx.trans ?_
  have ea:=plain_of hi
  have ev:=plain_of hv
  unfold localCap
  rw [show a+w-z-l=a-b+(w-u)-(z+l-(b+u)) by omega]
  exact step_sound ea ev hs
end Aster71.Bevel.Flat
end
end
section
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {Y₀:ℕ}
variable {Y₁ δ:ℕ}
theorem column_identity (ha:d*a≤n) (hb:easy a w (a+w-L) m) :
    volume a w w w L d n+d*valueDegree a w w w L =
    n*valueCount a w w w L:=by
  have hf:=(plain_of hb).toFit
  have hm:Model a w w w:= .plain (by have:=hf.tall; omega) (by omega) le_rfl
  rw [valueDegree_eq hf hm,valueCount_eq hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
  have he:=sum_congr (s₁:=tiles a w w w L) (s₂:=tiles a w w w L) rfl
    (f:=fun x:Shape=> n-d*x.degree+d*x.degree) (g:=fun _=> n)
    (fun x hx=> Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans ha))
  rw [he,sum_const,smul_eq_mul,mul_comm]
def volumeTest (b u a w y l d n i δ:ℕ):=
  let r:=a+w-y
  decide (d*a≤n∧d*(a-b)≤n-i ∧
    easy a w (a+w-r) 0∧easy (a-b) (w-u) (a-b+(w-u)-(r-l)) 0 ∧
    262144*δ+(n-i)*valueCount (a-b) (w-u) (w-u) (w-u) (r-l)+d*valueDegree a w w w r <
    n*valueCount a w w w r+d*valueDegree (a-b) (w-u) (w-u) (w-u) (r-l))
def advantage (b u a w y l d n i δ:ℕ):=
  262144*δ+volume (a-b) (w-u) (w-u) (w-u) (a+w-y-l) d (n-i)< volume a w w w (a+w-y) d n
theorem volume_sound (h:volumeTest b u a w Y₀ l d n i δ=true) :
    advantage b u a w Y₀ l d n i δ:=by
  simp only [volumeTest,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hf,hg,h⟩:=h
  have h₁:=column_identity ha hf
  have h₂:=column_identity hb hg
  unfold advantage
  omega
variable {ι:Type} [Fintype ι] {pin msg:ι→k} {μ:ι→ℕ}
  [CharP k 2130706433]
theorem separate (hh:Raw.Atom R H) (hp: ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc:Fintype.card ι=262144)
    (hm:meter H.totalDegree (Raw.index H) a w Y₀ (topSlope H) m e δ=true)
    (hg:advantage H.totalDegree (Raw.index H) a w Y₀ (topSlope H) d n (altitude d H) δ) :
    ∃ F∈physical k a w w d n,¬H∣F∧congruent pin msg (fun i=> m-e*μ i) H F:=by
  have hf:H∈frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H) (topSlope H):=
    joint_box.mpr ⟨le_rfl,le_rfl,(index_caps H).1,(index_caps H).2,le_rfl⟩
  have h₀:volume a w w w (a+w-Y₀) d n≤262144*δ +
      finrank k (reserveC pin msg (fun i=> m-e*μ i) H a w w w (a+w-Y₀) d n):=by
    let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
    let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
      (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
    let _: ∀ i,AddCommGroup (T i):=fun i=> by unfold T;infer_instance
    let _: ∀ i,Module k (T i):=fun i=> by unfold T;infer_instance
    have ht:=simultaneous (V:=stock k a w w w (a+w-Y₀) d n)
      (W:=reserveC pin msg (fun i=> m-e*μ i) H a w w w (a+w-Y₀) d n) (P:=T) f (by
        intro F hF hh
        refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
        obtain ⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
        exact ⟨G,hg⟩)
    rw [stock_dim] at ht
    refine ht.trans (Nat.add_le_add_right ?_ _)
    rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun i _=> local_fee hf hm (hp i) (contact_bound hh (hp i).divides) d n
  by_contra! h
  have he:reserveC pin msg (fun i=> m-e*μ i) H a w w w (a+w-Y₀) d n ≤
      multipleC H a w w w (a+w-Y₀) (Raw.index H) (Raw.index H) (topSlope H) d n:=by
    intro F hF
    obtain ⟨hs,hu⟩:=in_reserveC.mp hF
    apply factor_physicalC (.inr le_rfl) (.inr le_rfl) (.inl rfl) hs
    by_contra hn
    exact h F (stock_full hs) hn hu
  have h₁:=(Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
  exact hg.not_ge (h₀.trans (Nat.add_le_add_left h₁ _))
end Aster71.Bevel.Flat
end
end
open Aster71
section
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat q5 q4)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable {fam:Family} {ρ:K →+*k} {z:K}
variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
structure Source (ρ:K →+*k) (fam:Family) (R:Form k) (E:Type)
    [Field E] [Algebra (Polynomial k) E]:Prop where
  seed:Seed fam (fieldJet E ρ fam) R
  fits:accepts (grid ρ) (word ρ fam) 72 R
  table:Nonempty (Concrete k fam (fieldJet E ρ fam))
end Scalar7109.Contact
end
end
section
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat q5 q4)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable {fam:Family} {ρ:K →+*k} {z:K}
variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
theorem q253 (h:Rich fam jets R H n) (g:Setup fam jets)
    (hb:F∈box k a w w) (hn: ¬ H∣F)
    (hz: ∀ z∈fam.labels,eval (state ((fam.g z).map ρ)) H=0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0 →
      eval (state ((fam.g z).map ρ)) F=0) :
    (n:ℚ)< Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H):=by
  have hf:toE F∈flat.frame E a w:=by
    rw [q5,base_degree,base_index]
    exact q20.mp hb
  have hH:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
    rw [q5,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hd:=flat.mem_frame.mp hH
  have hp:pderiv 3 (toE H)∈flat.frame E H.totalDegree (Raw.index H):=
    flat.mem_frame.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
  refine lt_of_lt_of_le (Nat.cast_lt.mpr h.large) (h.full.intersection g
    (flat.q111 hf hp) ?_ ?_)
  · intro he
    rcases h.full.prime.dvd_or_dvd he with h₁|h₂
    · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
    exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
  intro z hz'
  obtain ⟨hl,he⟩:=mem_filter.mp hz'
  rw [map_mul,mul_eq_zero,pderiv_map]
  exact or_iff_not_imp_right.mpr fun ht =>
    q167.mpr (hz z hl (q167.mp he) (mt q167.mpr ht))
end Scalar7109.Contact
end
end
section
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat q5 q4)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {ι:Type} {pin msg:ι→k}
variable [CharP k 2130706433]
theorem q1243 (hH:Atom R H) (hh:(H.totalDegree+Raw.index H)*178305≤altitude d H)
    (hf:F≠0) (ha:altitude d F< m*178305) (hp:accepts pin msg m F)
    (hb:F∈box k a w w) :
    ∃ G∈box k a w w,¬H∣G∧∃ n,altitude d G< n*178305∧accepts pin msg n G:=by
  suffices ∀ q,∀ F∈box k a w w,F.totalDegree< q→F≠0 →
      ∀ m,altitude d F< m*178305→accepts pin msg m F →
      ∃ G∈box k a w w,¬H∣G∧∃ n,altitude d G< n*178305∧accepts pin msg n G from
    this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
  intro q
  induction q with
  | zero=> exact fun _ _ h=> False.elim (Nat.not_lt_zero _ h)
  | succ q ih =>
    intro F hb hq hf m ha hp
    by_cases he:H∣F
    · obtain ⟨G,rfl⟩:=he
      have hn:=right_ne_zero_of_mul hf
      have hr:=hH.prime.ne_zero
      rw [q20,totalDegree_mul_of_isDomain hr hn,Aster71.Raw.index_mul hr hn] at hb
      rw [totalDegree_mul_of_isDomain hr hn] at hq
      rw [altitude_mul hr hn] at ha
      have hd:=hH.degree_pos
      refine ih G (q20.mpr ⟨by omega,by omega⟩) (by omega) hn
        (m-(H.totalDegree+Raw.index H)) ?_ ?_
      · rw [Nat.sub_mul]
        omega
      intro i
      obtain ⟨j,hj⟩:=precision_exists hH.native (pin i) (msg i)
      exact (pow_dvd_pow _ (Nat.sub_le_sub_left (contact_bound hH.native hj.divides) _)).trans
        (hj.cancel.mp (hp i))
    exact ⟨F,hb,he,m,ha,hp⟩
end Scalar7109.Contact
end
end
section
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat q5 q4)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable {fam:Family} {ρ:K →+*k} {z:K}
variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
def Fits (fam:Family) (d:ℕ):=
  ∀ z∈fam.labels,(fam.g z).natDegree≤d
theorem chosen (ρ:K →+*k) (fam:Family) (hz:z∈fam.labels) :
    ∃ s:Finset I,s.card=178305 ∧
      ∀ i∈s,((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i:=by
  obtain ⟨s,hs,hc⟩:=fam.choose_hits hz
  refine ⟨s,hc,fun i hi=> ?_⟩
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl
theorem q75 (h:Rich fam jets R H n) (g:Source ρ fam R E)
    (hh:(H.totalDegree+Raw.index H)*178305≤altitude d H)
    (hd:d≤131071) (ht:Fits fam d) :
    (n:ℚ)< Layers.slice H.totalDegree (Raw.index H)
      (97+H.totalDegree) (39+Raw.index H):=by
  obtain ⟨G,hb,hn,t,hg,ha⟩:=q1243 h.toAtom hh g.seed.ne
    ((altitude_mono hd R).trans_lt g.seed.height) g.fits
    (q20.mpr ⟨g.seed.degree,g.seed.order⟩)
  obtain ⟨table⟩:=g.table
  apply q253 h table.toSetup hb hn
  intro z hz h₁ _
  obtain ⟨s,hc,hs⟩:=chosen ρ fam hz
  apply q344 (q38 ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
    hs (μ:=fun _=> t) (H:=H) _ h₁
  · rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hg
  exact fun i=> ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩
theorem q74 (h:Rich fam jets R H n) (g:Source ρ fam R E)
    (hd:Fits fam d) (hm:Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg:Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ)< Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H):=by
  choose μ hμ using fun i=> precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩:=hm.pick h.toAtom.native hμ IRSProfile.card_index hg
  obtain ⟨table⟩:=g.table
  have hf:F≠0:=fun h=> hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩:=support_nonempty.mpr hf
  have hp:=(Nat.zero_le _).trans_lt (q10.mp hF _ hx).2
  obtain ⟨hb,hh⟩:=(q28 hp).mp hF
  apply q253 h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩:=chosen ρ fam hz
  exact q238 (q38 ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh
end Scalar7109.Contact
end
end
section
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat q5 q4)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable {fam:Family} {ρ:K →+*k} {z:K}
variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
structure GridCertificate (d b u n:ℕ):Prop where
  tall:Below b u (97+b) (39+u) n
  supply: ∀ L:ℕ,d*b≤L→L≤(b+u)*178305 →
    ∃ a w m e δ,Meter b u a w m e δ∧Gain d L b u a w m e δ∧Below b u (a+b) (w+u) n
theorem q23 (g:Source ρ fam R E) (h:Rich fam jets R H n)
    (hh:GridCertificate d H.totalDegree (Raw.index H) n)
    (hd:d≤131071) (hf:Fits fam d):False:=by
  by_cases he:(H.totalDegree+Raw.index H)*178305≤altitude d H
  · exact hh.tall.sound.not_ge (q75 h g he hd hf).le
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩:=
    hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
  exact hc.sound.not_ge (q74 h g hf hm hg).le
end Scalar7109.Contact
end
end
open Aster71 (Family lifted)
section
section
noncomputable section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {δ:ℕ}
def hot (a w m:ℕ):=
  let n:=max m (a+2*w)
  decide (costFast a w n≤n*massFast a w-degFast a w)
def meterTest (b u a w m e δ:ℕ):=
  decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
    hot (a-b) (w-u) m &&
    Tests.check (fun j=> decide (costFast a w (m-e*j) ≤
      δ+costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem hot_sound (ha:w≤a) (h:hot a w m=true) :
    ∃ n,m≤n∧Contact.Balanced a w n:=by
  let n:=max m (a+2*w)
  refine ⟨n,le_max_left ..,le_max_right ..,?_⟩
  have hd:1*a≤n:=by unfold n;omega
  rw [cost_fast ha,linear_fast ha hd,one_mul]
  exact of_decide_eq_true h
theorem q1241 (h:meterTest b u a w m e δ=true) :
    Contact.Meter b u a w m e δ:=by
  simp only [meterTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩:=h
  refine ⟨hb,hu,hot_sound ht hg,fun j h=> ?_⟩
  rw [cost_fast hw,cost_fast ht]
  exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))
end Scalar7109.Biv
end
end
end
end
