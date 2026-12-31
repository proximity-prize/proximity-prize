import ProximityPrize.SubmissionLower.FastScalar21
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
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {φ:MvPolynomial Coord E →ₐ[E] L} {x:Shape}
  {F G H:MvPolynomial Coord E}
def roof (φ:MvPolynomial Coord E →ₐ[E] L) (l a w t:ℕ):=
  palette l (tailView φ a w t)
instance roof_finite:Module.Finite E (roof φ l a w t):=palette_finite
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable {L:Type} [Field L] [Algebra E L] {φ:MvPolynomial Coord E →ₐ[E] L}
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable {L:Type} [Field L] [Algebra E L] {φ:MvPolynomial Coord E →ₐ[E] L}
variable {ι:Type} {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
open Raw
variable {bdr:ℕ→ℕ}
structure Funding (b u L h l a w m e δ c:ℕ):Prop where
  meter:Meter b u a w m e δ
  large:w≤a
  small:w-u≤a-b
  labels:a≤l
  whole:L+131071*(a-b)≤limitAt (131071+h) L m e
  extra:debit l a w b u (limitAt (131071+h) L m e) h δ c <
    credit l a w b u (limitAt (131071+h) L m e) L h
variable [Fintype ι] [CharP k 2130706433]
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k:Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R:Form k} {P Q S:Labels k} {D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {ι:Type} {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
variable {V:Submodule k (Form k)}
end Aster71.Banner
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
def Under (L:ℤ) (A:Polynomial k):=A≠0→(A.natDegree:ℤ)≤L
namespace Under
end Under
def Slope (g:ℕ) (L:ℤ) (F:Form k):=
  ∀ x:Shape,Under (L+g*(x.degree:ℤ)) (F.coeff x)
namespace Slope
end Slope
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
def Deep (n:ℕ) (F:Form k):=F∈idealOfVars Coord (Polynomial k)^n
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
def dial (A:Polynomial k):Form k →ₐ[Polynomial k] Form k:=
  aeval fun i:Coord=> cc A*xx i
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
def raise (v:Coord→Form k) (F:Form k):Coord→Form k:=
  ![v 0,v 1,v 2,v 3+F]
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
structure Hit (pin msg:ι→k) (J:Finset ι) (μ:ι→ℕ) (H:Form k)
    (P Z₀:Polynomial k) (d γ δ g:ℕ):Prop where
  inj:Function.Injective pin
  count:J.card=d+γ
  degree:P.natDegree≤d
  reach:Z₀.natDegree≤d+g
  hits: ∀ i∈J,P.eval (pin i)=msg i
  zero: ∀ i∈J,Z₀.eval (pin i)=0
  contact: ∀ i,Precision (pin i) (msg i) H (μ i)
  mass:(∑ i∈J,μ i)+δ=altitude d H+γ
  vanish:eval (state P) H=0
  regular:eval (state P) (pderiv 3 H)≠0
namespace Hit
variable [CharP k 2130706433] (ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
end Hit
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
namespace Hit
variable [CharP k 2130706433] (ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
end Hit
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
def motion (P Z₀ A:Polynomial k):Coord→Form k:=fun i=> dial A (perturb P Z₀ i)
def corrected (P Z₀ A W:Polynomial k) (Q:Form k):=
  raise (motion P Z₀ A) (cc W*Q)
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
structure Lift (P Z₀ W:Polynomial k) (H:Form k) (γ g p n:ℕ)
    (A:Polynomial k) (Q:Form k):Prop where
  ne:A≠0
  height:A.natDegree≤p
  zero:constantCoeff Q=0
  slope:Slope (g+p) (-(γ:ℤ)) Q
  depth:Deep (n+1) (aeval (corrected P Z₀ A W Q) H)
namespace Hit
variable [CharP k 2130706433] (ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
end Hit
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
open Banner
variable {v₀:Coord→Form k} {T:Labels k} {S:Axis k} {z:k}
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
open Banner
variable {v₀:Coord→Form k} {T:Labels k} {S:Axis k} {z:k}
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {δ ε γ:ℕ}
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
open Banner
variable {v₀:Coord→Form k} {T:Labels k} {S:Axis k} {z:k}
namespace Hit
variable [CharP k 2130706433] (ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
end Hit
end Aster71.Sprig
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {g:ℕ} {A B P D W:Polynomial k} {L M:ℤ}
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {Z₀:Polynomial k} {y₀ y₁:Coord→MvPolynomial Coord E}
  {ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
  {u₀:MvPolynomial Coord E} {Φ:Type} [Field Φ]
  {φ:MvPolynomial Coord E →+*Φ}
end Aster71.Sprig
end
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {L₀ L₁ t₀:ℕ}
open Banner
variable {P S U:Labels k} {D:Polynomial k} {ι:Type}
  {pin msg:ι→k} {μ:ι→ℕ} {δ:ℕ}
  {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topPair {B:Type} [CommSemiring B] (F:MvPolynomial Coord B):=
  weightedTotalDegree DoubleCut.tag F
theorem pair_mul (hf:F≠0) (hg:G≠0):topPair (F*G)=topPair F+topPair G:=by
  let L:=FractionRing (Polynomial k)
  let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T:Form k):topPair (φ T)=topPair T:=by
    unfold topPair weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)
def topSlope {B:Type} [CommSemiring B] (F:MvPolynomial Coord B):=
  weightedTotalDegree slope F
theorem q1095 (hf:F≠0) (hg:G≠0):topSlope (F*G)=topSlope F+topSlope G:=by
  let L:=FractionRing (Polynomial k)
  let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T:Form k):topSlope (φ T)=topSlope T:=by
    unfold topSlope weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topSlope,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)
theorem joint_box:F∈frame k a w z q₀ L₀ ↔
    F.totalDegree≤a∧Raw.index F≤w∧Clipped.endWeight F≤z∧topPair F≤q₀∧topSlope F≤L₀:=by
  rw [caps,DoubleCut.caps,Clipped.q169,topPair,topSlope]
  simp only [weightedTotalDegree,Finset.sup_le_iff,WeightCap]
  tauto
theorem index_caps (H:Form k) :
    Clipped.endWeight H≤Raw.index H∧topPair H≤Raw.index H:=by
  constructor
  · refine Finset.sup_le fun x hx=> ?_
    rw [Clipped.tag_eq]
    have he:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=> ord x) hx
    rw [ord_eq] at he
    omega
  · refine Finset.sup_le fun x hx=> ?_
    rw [DoubleCut.tag_eq]
    have he:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=> ord x) hx
    rw [ord_eq] at he
    omega
theorem q70 (H:Form k):H.totalDegree≤topSlope H ∧
    topSlope H≤H.totalDegree+Raw.index H:=by
  constructor
  · refine Finset.sup_le fun x hx=> ?_
    have he:Finsupp.weight slope x≤topSlope H:=Finset.le_sup (f:=fun x:Shape=> Finsupp.weight slope x) hx
    rw [slope_eq] at he
    change x.degree≤topSlope H
    omega
  · refine Finset.sup_le fun x hx=> ?_
    rw [slope_eq]
    have he:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=> ord x) hx
    have ht:x.degree≤H.totalDegree:=le_totalDegree hx
    rw [ord_eq] at he
    omega
def multipleC (H:Form k) (a w z q₀ L₀ t₀ r₀ L₁ d n:ℕ):=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)
instance multiple_finiteC:Module.Finite k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n):=by
  unfold multipleC
  infer_instance
theorem multiple_dimC (H:Form k) (a w z q₀ L₀ t₀ r₀ L₁ d n:ℕ) :
    finrank k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) ≤
      volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-altitude d H):=by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..
theorem factor_physicalC (ht:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀) (hp:topPair H=r₀∨w-Raw.index H≤q₀-r₀) (hsl:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hF:F∈stock k a w z q₀ L₀ d n) (hd:H∣F) :
    F∈multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n:=by
  by_cases h₀:F=0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩:=support_nonempty.mpr h₀
  have hn:=(Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩:=hd
  obtain ⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩:=(stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.q45,degreeOf_mul_eq h₁ h₂,←Clipped.q45 H,←Clipped.q45 G,pair_mul h₁ h₂,q1095 h₁ h₂] at hb
  rw [altitude_mul h₁ h₂] at hh
  have ⟨hv,hq⟩:=index_caps G
  have hs:=(q70 G).2
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩
variable {V:Submodule k (Labels k)}
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M:Type} [AddCommGroup M] [Module E M] {ρ:Labels k→M}
  {V:Submodule k (Labels k)} {bill:ℕ→ℕ}
variable {cap:ℕ→Submodule E M} {fees bdr:ℕ→ℕ}
end Aster71.Bevel
end
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d h i j l m n p q r t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def supportSet (a w t q:ℕ):=(entries a w w).filter fun x =>
  x.degree≤t∨x 1+x 2+x 3≤q
def skipped (a w t q:ℕ):=entries a w w \ supportSet a w t q
theorem q129:x∈skipped a w t q ↔
    x.degree≤a∧ord x≤w∧t< x.degree∧q< x 1+x 2+x 3:=by
  simp only [skipped,mem_sdiff,supportSet,mem_filter,entry,ord_eq]
  omega
def pack (w:ℕ) (x:Shape):ℕ × Shape:=
  let s:=w - ord x
  (s%3,vec (x.degree-(x 2+x 3+s/3)) (x 2) (x 3) (s/3))
theorem q245 (hx:x∈skipped a w t q) (hw:w≤t) :
    (pack w x).2.degree=x.degree:=by
  obtain ⟨_,_,ht,_⟩:=q129.mp hx
  have hs:x 2+x 3+(w-ord x)/3≤x.degree:=by rw [deg_eq,ord_eq] at *;omega
  rw [deg_eq]
  change x.degree-(x 2+x 3+(w-ord x)/3)+x 2+x 3+(w-ord x)/3=x.degree
  omega
theorem q1105 (hw:w≤t) :
    Set.InjOn (pack w) ↑(skipped a w t q):=by
  intro x hx y hy he
  have hd:x.degree=y.degree:=(q245 hx hw).symm.trans
    ((congrArg (fun p:ℕ × Shape=> p.2.degree) he).trans (q245 hy hw))
  have h₀:(w-ord x)%3=(w-ord y)%3:=congrArg Prod.fst he
  have h₁:x 2=y 2:=congrArg (fun p:ℕ × Shape=> p.2 1) he
  have h₂:x 3=y 3:=congrArg (fun p:ℕ × Shape=> p.2 2) he
  have h₃:(w-ord x)/3=(w-ord y)/3:=congrArg (fun p:ℕ × Shape=> p.2 3) he
  have h₄:=(q129.mp hx).2.1
  have h₅:=(q129.mp hy).2.1
  simp only [deg_eq,ord_eq] at h₀ h₃ h₄ h₅ hd
  ext j
  fin_cases j
  · change x 0=y 0
    omega
  · change x 1=y 1
    omega
  · exact h₁
  · exact h₂
theorem q1106 (hw:w≤t) (hv:q+v+1=w) :
    (skipped a w t q).image (pack w)⊆range 3 ×ˢ (entries a v v \ entries t v v):=by
  intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
  rw [mem_product,mem_range,mem_sdiff,entry,entry,q245 hx hw,ord_eq]
  obtain ⟨ha,ho,ht,hq⟩:=q129.mp hx
  change (w-ord x)%3< 3∧(x.degree≤a∧x 2+2*x 3+3*((w-ord x)/3)≤v ∧
    (w-ord x)/3≤v)∧¬(x.degree≤t∧_)
  rw [ord_eq] at *
  omega
theorem q71 (hw:w≤t) (ht:t≤a) (hv:q+v+1=w) (d n:ℕ) :
    (∑ x∈skipped a w t q,(n-d*x.degree))+3*columns t v v d n ≤
      3*columns a v v d n:=by
  let fee:ℕ × Shape→ℕ:=fun z=> n-d*z.2.degree
  have h:=sum_le_sum_of_subset_of_nonneg (f:=fee)
    (q1106 (a:=a) hw hv) (fun _ _ _=> Nat.zero_le _)
  rw [sum_image (q1105 hw),sum_product] at h
  have he:(∑ x∈skipped a w t q,fee (pack w x)) =
      ∑ x∈skipped a w t q,(n-d*x.degree):=
    sum_congr rfl fun x hx=> by simp only [fee,q245 hx hw]
  rw [he] at h
  simp only [fee,sum_const,card_range,smul_eq_mul] at h
  refine (Nat.add_le_add_right h _).trans_eq ?_
  have hi:entries t v v⊆entries a v v:=fun x hx =>
    entry.mpr ⟨(entry.mp hx).1.trans ht,(entry.mp hx).2⟩
  rw [columns,columns,←Nat.mul_add,sum_sdiff hi]
end Aster71.Contact.UpperCut
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Contact.ScalarLongCut
open Finset
open scoped Classical
variable {i j m n r s t y:ℕ}
theorem wedge_sum (h:r≤4*n) :
    (r:ℤ)^2≤8* ∑ s∈range n,((r-4*s:ℕ):ℤ) ∧
    8* ∑ s∈range n,((r-4*s:ℕ):ℤ)≤(r:ℤ)^2+8*r:=by
  induction n generalizing r with
  | zero =>
    have:r=0:=by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s:ℕ):r-4*(s+1)=r-4-4*s:=by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩:=ih (r:=r-4) (by omega)
    by_cases hr:4≤r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz:r-4=0:=by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num
def release (r j s:ℕ):=r-j-4*s
def reserve (y r j s:ℕ):=if y≤s+j then r-y-4*(s+j-y) else 0
theorem q1101 (hy:y≤23600) (hj:j< y) :
    (∑ s∈range (30000-j),(reserve y r j s:ℤ)) =
      ∑ s∈range ((30000-j)-(y-j)),((r-y-4*s:ℕ):ℤ):=by
  conv_lhs=> rw [show (30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s=> (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs=> ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]
def income (y r j:ℤ):=j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem q1102 (hy:y≤23600) (hr:24847≤r) (hr':r≤45000) (hj:j< y) :
    income y r j≤16* ∑ _d∈range (j/2+1),∑ s∈range (30000-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)):=by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,q1101 hy hj]
  obtain ⟨h₁,_⟩:=wedge_sum (r:=r-j) (n:=(30000-j)) (by omega)
  obtain ⟨_,h₂⟩:=wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
  unfold income release
  have hh:(j:ℤ)≤2*((j/2+1:ℕ):ℤ):=by omega
  have hv:2*((j/2+1:ℕ):ℤ)≤(j:ℤ)+2:=by omega
  have h₃:=mul_le_mul_of_nonneg_left h₁ (show (0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
  have h₄:=mul_le_mul_of_nonneg_left h₂ (show (0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
  have h₅:=mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆:=mul_le_mul_of_nonneg_right hv
    (show 0≤((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have:(0:ℤ)≤(r:ℤ)-y:=by omega
      positivity)
  rw [Nat.cast_sub (show j≤r by omega)] at h₃
  rw [Nat.cast_sub (show y≤r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]
def prefixIncome (y r l:ℤ):=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))
theorem row_sum (y r:ℤ) (l:ℕ) :
    12*(∑ j∈range l,income y r j)=prefixIncome y r l:=by
  induction l with
  | zero=> simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring
def allIncome (y r n:ℤ):ℤ:=
  let f:=fun i=> prefixIncome y (r+i) y
  6*n*f 0+3*n*(n-1)*(f 1-f 0)+n*(n-1)*(n-2)*(f 2-2*f 1+f 0)
theorem q1104 (r y n:ℕ) :
    72*(∑ i∈range n,∑ j∈range y,income y ((r+i:ℕ):ℤ) j)=allIncome y r n:=by
  induction n with
  | zero=> simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring
def notch (i:ℕ):=
  if i< 1902 then 20814 else
  if i< 3920 then 18852 else
  if i< 6082 then 16758 else
  if i< 8433 then 14496 else
  if i< 11047 then 12004 else
  if i< 14065 then 9165 else 5674
theorem q94 (i:ℕ):notch i≤23600:=by
  unfold notch
  split_ifs <;> decide
theorem q1099:Antitone notch:=by
  intro i j hij
  unfold notch
  split_ifs <;> omega
def gainRow (i:ℕ):= ∑ j∈range (notch i),income (notch i) ((24847+i:ℕ):ℤ) j
theorem q93 (a n y:ℕ) (ok: ∀ i< n,notch (a+i)=y) :
    72*(∑ i∈range (a+n),gainRow i) =
      72*(∑ i∈range a,gainRow i)+allIncome y (24847+a:ℕ) n:=by
  rw [sum_range_add,mul_add,← q1104]
  refine congrArg (_+ ·) (congrArg (72* ·) (sum_congr rfl fun i hi=> ?_))
  rw [gainRow,ok i (mem_range.mp hi),← Nat.add_assoc]
theorem credit:16*18698897990438665334≤∑ i∈range 17857,gainRow i:=by
  have step0:=q93 0 1902 20814 (by intro i h; unfold notch; split_ifs <;> omega)
  have step1:=q93 1902 2018 18852 (by intro i h; unfold notch; split_ifs <;> omega)
  have step2:=q93 3920 2162 16758 (by intro i h; unfold notch; split_ifs <;> omega)
  have step3:=q93 6082 2351 14496 (by intro i h; unfold notch; split_ifs <;> omega)
  have step4:=q93 8433 2614 12004 (by intro i h; unfold notch; split_ifs <;> omega)
  have step5:=q93 11047 3018 9165 (by intro i h; unfold notch; split_ifs <;> omega)
  have step6:=q93 14065 3792 5674 (by intro i h; unfold notch; split_ifs <;> omega)
  refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
  rw [show 17857=14065+3792 by decide,step6,
      show 14065=11047+3018 by decide,step5,
      show 11047=8433+2614 by decide,step4,
      show 8433=6082+2351 by decide,step3,
      show 6082=3920+2162 by decide,step2,
      show 3920=1902+2018 by decide,step1,
      show 1902=0+1902 by decide,step0]
  rw [sum_range_zero]
  decide +kernel
theorem q1103 :
    (18698897990438665334:ℤ) ≤
      ∑ i∈range 17857,∑ j∈range (notch i),∑ _d∈range (j/2+1),∑ s∈range (30000-j),
        ((release (24847+i) j s:ℤ)-(reserve (notch i) (24847+i) j s:ℤ)):=by
  have hh:=credit
  unfold gainRow at hh
  have h:=sum_le_sum (s:=range 17857) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj=> q1102 (r:=24847+i) (q94 i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end Aster71.Contact.ScalarLongCut
end
end
section
set_option autoImplicit false
section MidCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.ScalarLongCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d h i j l m n p q r s t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def allBox:=entries 148213 63000 63000
def headroom (n g:ℕ):=n≤130356∨g≤63000-notch (148213-n)
@[irreducible] def kept:=allBox.filter fun x=> headroom x.degree (x 1+x 2+x 3)
def old (x:Shape):=loss 63000 63000 110060 x
def newFee (x:Shape):=
  if x.degree≤130356 then old x else
  max (old x) (110060-(x 0+3*(63000-notch (148213-x.degree)-(x 1+x 2+x 3))))
def paid (x:Shape):=if x∈kept then newFee x else 0
def diff (x:Shape):ℤ:=(old x:ℤ)-(paid x:ℤ)
theorem q584 (x:Shape):110060-(x 0+3*(63000-ord x))≤old x:=by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ × ℕ
@[irreducible] def gridSet:Finset Tag:=
  (range 17857).sigma fun i=> (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (30000-j)
def point (i j d s:ℕ):Shape:=
  vec (85213-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint (z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x:Shape):Tag:=
  ⟨148213-x.degree,x 2+2*x 3,x 3,63000-ord x⟩
theorem box_iff:⟨i,j,d,s⟩∈gridSet ↔
    i< 17857∧j< (notch i)∧d< j/2+1∧s< (30000-j):=by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]
theorem q348 (hi:i< 17857) (hj:j< (notch i)) (hd:d< j/2+1)
    (hs:s< (30000-j)) :
    (point i j d s).degree=148213-i∧ord (point i j d s)=63000-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j:=by
  have hn:=q94 i
  rw [deg_eq,ord_eq]
  change 85213-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=148213-i ∧
    63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
    63000-s-2*j+d+(j-2*d)+d=63000-s-j
  omega
theorem q585 {z:Tag} (hz:z∈gridSet):fromPoint (toPoint z)=z:=by
  rcases z with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩:=box_iff.mp hz
  obtain ⟨ha,hw,_⟩:=q348 hi hj hd hs
  change fromPoint (point i j d s)=_
  have hn:=q94 i
  rw [fromPoint,ha,hw]
  change (⟨148213-(148213-i),j-2*d+2*d,d,63000-(63000-s)⟩:Tag)=_
  rw [show 148213-(148213-i)=i by omega,show j-2*d+2*d=j by omega,
    show 63000-(63000-s)=s by omega]
theorem mapped:gridSet.image toPoint⊆allBox:=by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hz,rfl⟩:=mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩:=box_iff.mp hz
  obtain ⟨ha,hw,_⟩:=q348 hi hj hd hs
  rw [allBox]
  refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
  have hn:=q94 i
  change d≤63000
  omega
theorem covered (hx:x∈allBox) (ht:130356< x.degree)
    (hj:x 2+2*x 3< notch (148213-x.degree)) (hs:63000-ord x< 30000-(x 2+2*x 3)) :
    x∈gridSet.image toPoint:=by
  have hn:=q94 (148213-x.degree)
  rw [allBox] at hx
  obtain ⟨ha,hw,_⟩:=entry.mp hx
  refine mem_image.mpr ⟨fromPoint x,box_iff.mpr (by omega),?_⟩
  simp only [fromPoint,toPoint,point]
  rw [deg_eq,ord_eq]
  rw [deg_eq] at ht ha
  rw [ord_eq] at hs hw
  have he:vec (x 0) (x 1) (x 2) (x 3)=x:=by
    ext j
    fin_cases j <;> rfl
  refine Eq.trans ?_ he
  congr 1 <;> omega
theorem q1100 (hx:x∈allBox) (hz:x ∉ gridSet.image toPoint) :
    0≤diff x:=by
  have ho:=q584 x
  have hw:=(entry.mp (show x∈entries 148213 63000 63000 by rwa [allBox] at hx)).2.1
  rw [diff,paid]
  split
  · rename_i hk
    rw [kept] at hk
    obtain ⟨_,hg⟩:=mem_filter.mp hk
    rw [newFee]
    split
    · omega
    rename_i ht
    have h:=fun h₁ h₂=> hz (covered hx (by omega) h₁ h₂)
    have hn:=q94 (148213-x.degree)
    unfold headroom at hg
    have he:=deg_eq x
    simp only [ord_eq] at h ho hw
    by_cases hj:x 2+2*x 3< notch (148213-x.degree)
    · have hs:30000-(x 2+2*x 3)≤63000-(x 1+2*x 2+3*x 3):=le_of_not_gt (h hj)
      omega
    omega
  omega
theorem on_grid (hi:i< 17857) (hj:j< (notch i)) (hd:d< j/2+1)
    (hs:s< (30000-j)) :
    (release (24847+i) j s:ℤ)-(reserve (notch i) (24847+i) j s:ℤ)≤diff (point i j d s):=by
  obtain ⟨ha,hw,hg⟩:=q348 hi hj hd hs
  have ho:=q584 (point i j d s)
  rw [hw] at ho
  have hj₀:point i j d s 0=85213-i+s+j:=rfl
  rw [hj₀] at ho
  have h₀:point i j d s∈allBox:=mapped
    (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  have hn:=q94 i
  have hi₀:148213-(148213-i)=i:=by omega
  have hk:point i j d s∈kept↔(notch i)≤s+j:=by
    rw [kept,mem_filter,headroom,ha,hg,hi₀]
    exact ⟨fun h=> by omega,fun h=> ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega: ¬148213-i≤130356)]
  by_cases h:(notch i)≤s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega
theorem q1098 :
    (18698897990438665334:ℤ)≤∑ x∈allBox,diff x:=by
  have hh:Set.InjOn toPoint ↑gridSet:=fun x hx y hy h =>
    (q585 hx).symm.trans ((congrArg fromPoint h).trans (q585 hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn=> q1100 hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i∈range 17857,∑ j∈range (notch i),∑ d∈range (j/2+1),∑ s∈range (30000-j),diff (point i j d s))≤∑ z∈gridSet,diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine q1103.trans (sum_le_sum fun i hi=> sum_le_sum fun j hj =>
    sum_le_sum fun d hd=> sum_le_sum fun s hs=> ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem q1096 :
    18698897990438665334+ ∑ x∈kept,newFee x≤cost 148213 63000 63000 110060:=by
  have h:=q1098
  have hp: ∑ x∈allBox,paid x= ∑ x∈kept,newFee x:=by
    have hk:kept⊆allBox:=by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx=> by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx=> by rw [paid,ite_eq_left hx]
  rw [show cost 148213 63000 63000 110060= ∑ x∈allBox,old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Aster71.Contact.ScalarLongCut
end
end MidCost
section MidBridge
set_option autoImplicit false
noncomputable section
namespace Aster71.Contact.ScalarLongCut
open Aster71.Contact.UpperCut (q71 skipped q129)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d h i j l m n p q r t u v w:ℕ}
  {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n:ℕ):=if n≤130356 then 0 else n-(63000-notch (148213-n))
def tiles:=kept
theorem tile:x∈tiles↔x.degree≤148213∧ord x≤63000 ∧
    x 3≤63000∧headroom x.degree (x 1+x 2+x 3):=by
  rw [tiles,kept,allBox,mem_filter,entry,headroom]
  tauto
def charge (m:ℕ) (x:Shape):=
  let i:=offset x.degree
  Tickets.fee 63000 63000 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill (m:ℕ):= ∑ x∈tiles,charge m x
def keys (m:ℕ):=tiles.sigma (fun x=> range (charge m x))
theorem keys_card (m:ℕ):(keys m).card=bill m:=by
  simp [keys,card_sigma,bill]
def targets (α:k) (m:ℕ):Submodule k (Image α m):=
  Submodule.span k (Set.range fun j: ↥(keys m)=> col α m j.val.1 j.val.2)
instance finite_targets:Module.Finite k (targets α m):=
  Module.Finite.span_of_finite _ (Set.finite_range _)
theorem targets_bound (α:k) (m:ℕ) :
    finrank k (targets α m)≤bill m:=by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _
theorem key_mem (hx:x∈tiles) (hi:i< charge m x) (α:k) :
    col α m x i∈targets α m:=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_tile (α:k) (h m:ℕ) (ha:a+b+c+d≤148213) (hw:b+2*c+3*d≤63000)
    (hd:d≤63000) (htop:headroom (a+b+c+d) (b+c+d)):project α m ((unitJet α).raw h a b c d)∈targets α m:=by
  let q:=a+b+c+d
  let i:=offset q
  have hi:i≤a:=by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J:=unitJet α
  let U:=(targets α m).comap (project α m)
  let V:=U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
    simp only [Jet.raw,pow_add]
    ring
  have hz: ∀ v,J.t^(m-i)∣v→v∈coveredSubspace:=by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i*v))∈targets α m
    have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
      rw [project_zero]
      have hh:J.t^m∣J.u^i*v:=by
        refine (pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m∣_ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs: ∀ h a b c d,b+2*c+3*d≤63000→d≤63000 →
      h< Tickets.fee 63000 63000 (m-i) a b c d →
      J.raw h a b c d∈coveredSubspace:=by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq:i+a+b+c+d=q:=by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he':headroom (i+a+b+c+d) (b+c+d):=by
          have:q≤130356∨i=q-(63000-notch (148213-q)):=by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq:q≤148213:=ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d≤148213 by omega,hw,hd,he'⟩
      rw [charge,deg_eq]
      change h< Tickets.fee 63000 63000 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh:=Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times (α:k) (h m:ℕ) (ha:a+b+c+d≤148213) (hw:b+2*c+3*d≤63000)
    (hd:d≤63000) (htop:headroom (a+b+c+d) (b+c+d)) (P:Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d)∈targets α m:=by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←q16,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d+α • (Q*(unitJet α).raw h a b c d):=by
      rw [q119,q16,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times (α β:k) (m:ℕ) (ha:a+b+c+d≤148213) (hw:b+2*c+3*d≤63000)
    (hd:d≤63000) (htop:headroom (a+b+c+d) (b+c+d)) (P:Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m:=by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi=> ?_
  have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
  have ht:=raw_times α 0 m (a:=i) (by omega:i+b+c+d≤148213) hw hd
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (Nat.sub_le_sub_left (q1099
        (show 148213-(a+b+c+d)≤148213-(i+b+c+d) by omega)) 63000)))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring
theorem mono_tile (α β:k) (m:ℕ) (hx:x∈tiles) (P:Polynomial k) :
    channel α β m (monomial x P)∈targets α m:=by
  obtain ⟨ha,hw,hl,htop⟩:=tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P))∈_
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht:=shifted_times α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring
variable {ι:Type} {pin msg:ι→k}
def collect (k:Type) [Field k] (d n:ℕ):=
  seriesSpace k tiles (fun x=> n-d*x.degree)
def heightSum (d n:ℕ):= ∑ x∈tiles,(n-d*x.degree)
instance collect_finite:Module.Finite k (collect k d n):=space_finite
theorem collect_physical:collect k d n≤physical k 148213 63000 63000 d n:=by
  intro F hF
  apply q13.mpr
  intro x hx
  obtain ⟨ha,hb⟩:=q13.mp hF x hx
  rw [tiles,kept,allBox] at ha
  exact ⟨(mem_filter.mp ha).1,hb⟩
theorem collected (α β:k) (m d n:ℕ) :
    (collect k d n).map (channel α β m)≤targets α m:=by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx=> mono_tile α β m (q13.mp hF x hx).1 _
theorem estimate [Fintype ι] (pin msg:ι→k) (m d n:ℕ) :
    heightSum d n≤Fintype.card ι*bill m+finrank k (vault pin msg m 148213 63000 63000 d n):=by
  rw [show heightSum d n=finrank k (collect k d n) from (q34 ..).symm]
  refine (simultaneous (P:=fun i=> Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 148213 63000 63000 d n) (fun i=> channel (pin i) (msg i) m)
    (fun G hG he=> q22.mpr
      ⟨collect_physical hG,fun i=> q43.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)
theorem fee_lift (hx:x∈tiles):charge 110060 x≤newFee x:=by
  have h:=tile.mp hx
  unfold headroom at h
  rw [charge,newFee,old,loss]
  simp only [Tickets.fee,Tickets.saved,Tickets.gain,offset]
  rw [deg_eq] at h ⊢
  split
  · simp
  omega
theorem saving:bill 110060+18698897990438665334≤cost 148213 63000 63000 110060:=by
  rw [add_comm]
  refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=> fee_lift hx)) _) ?_
  exact q1096
theorem q1097 [Fintype ι] (pin msg:ι→k) (d n:ℕ) :
    columns 148213 63000 63000 d n+3*columns 146311 20813 20813 d n +
      3*columns 144293 18851 18851 d n +
      3*columns 142131 16757 16757 d n +
      3*columns 139780 14495 14495 d n +
      3*columns 137166 12003 12003 d n +
      3*columns 134148 9164 9164 d n +
      3*columns 130356 5673 5673 d n +
      Fintype.card ι*18698897990438665334 ≤
    3*columns 148213 20813 20813 d n +
      3*columns 146311 18851 18851 d n +
      3*columns 144293 16757 16757 d n +
      3*columns 142131 14495 14495 d n +
      3*columns 139780 12003 12003 d n +
      3*columns 137166 9164 9164 d n +
      3*columns 134148 5673 5673 d n +
      Fintype.card ι*cost 148213 63000 63000 110060 +
      finrank k (vault pin msg 110060 148213 63000 63000 d n):=by
  have he:=estimate pin msg 110060 d n
  have hs:=Nat.mul_le_mul_left (Fintype.card ι) saving
  rw [Nat.mul_add] at hs
  have hl0:=q71 (by decide:63000≤146311) (by decide:146311≤148213)
    (by decide:42186+20813+1=63000) d n
  have hl1:=q71 (by decide:63000≤144293) (by decide:144293≤146311)
    (by decide:44148+18851+1=63000) d n
  have hl2:=q71 (by decide:63000≤142131) (by decide:142131≤144293)
    (by decide:46242+16757+1=63000) d n
  have hl3:=q71 (by decide:63000≤139780) (by decide:139780≤142131)
    (by decide:48504+14495+1=63000) d n
  have hl4:=q71 (by decide:63000≤137166) (by decide:137166≤139780)
    (by decide:50996+12003+1=63000) d n
  have hl5:=q71 (by decide:63000≤134148) (by decide:134148≤137166)
    (by decide:53835+9164+1=63000) d n
  have hl6:=q71 (by decide:63000≤130356) (by decide:130356≤134148)
    (by decide:57326+5673+1=63000) d n
  have hx:(∑ x∈allBox \ kept,(n-d*x.degree)) +
      heightSum d n=columns 148213 63000 63000 d n:=by
    have hk:kept⊆allBox:=by rw [kept];exact filter_subset ..
    rw [heightSum,tiles,sum_sdiff hk,columns,allBox]
  have hu:allBox \ kept⊆skipped 148213 63000 146311 42186 ∪
      skipped 146311 63000 144293 44148 ∪
      skipped 144293 63000 142131 46242 ∪
      skipped 142131 63000 139780 48504 ∪
      skipped 139780 63000 137166 50996 ∪
      skipped 137166 63000 134148 53835 ∪
      skipped 134148 63000 130356 57326:=by
    intro x h
    rw [kept,mem_sdiff,mem_filter] at h
    obtain ⟨h,h'⟩:=h
    have hn: ¬headroom x.degree (x 1+x 2+x 3):=fun g=> h' ⟨h,g⟩
    rw [allBox,entry] at h
    simp only [mem_union,q129]
    unfold headroom notch at hn
    split_ifs at hn <;> omega
  have hh:=sum_le_sum_of_subset_of_nonneg (f:=fun x=> n-d*x.degree)
    hu (fun _ _ _=> Nat.zero_le _)
  have sum_union_le (A B:Finset Shape) (f:Shape→ℕ) :
      ∑ x∈A ∪ B,f x≤∑ x∈A,f x+ ∑ x∈B,f x:=by
    rw [← Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
    exact Nat.le_add_right ..
  have hm1:=sum_union_le (skipped 148213 63000 146311 42186)
    (skipped 146311 63000 144293 44148) (fun x=> n-d*x.degree)
  have hm2:=sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148)
    (skipped 144293 63000 142131 46242) (fun x=> n-d*x.degree)
  have hm3:=sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242)
    (skipped 142131 63000 139780 48504) (fun x=> n-d*x.degree)
  have hm4:=sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504)
    (skipped 139780 63000 137166 50996) (fun x=> n-d*x.degree)
  have hm5:=sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504 ∪ skipped 139780 63000 137166 50996)
    (skipped 137166 63000 134148 53835) (fun x=> n-d*x.degree)
  have hm6:=sum_union_le (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504 ∪ skipped 139780 63000 137166 50996 ∪ skipped 137166 63000 134148 53835)
    (skipped 134148 63000 130356 57326) (fun x=> n-d*x.degree)
  omega
end Aster71.Contact.ScalarLongCut
end
end MidBridge
end
