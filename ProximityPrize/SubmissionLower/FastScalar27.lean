import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import ProximityPrize.SubmissionLower.FastScalar26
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
variable {σ₀:Form k →+*MvPolynomial Coord E}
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
variable {ι:Type} {pin msg:ι→k}
variable {J:Finset ι} {μ:ι→ℕ} {Z₀:Polynomial k}
open Banner
variable {v₀:Coord→Form k} {T:Labels k} {S:Axis k} {z:k}
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {Φ:Type} [Field Φ] [Algebra E Φ] {φ:MvPolynomial Coord E →ₐ[E] Φ}
  {U V:Polynomial Φ} {y₀:Coord→E} {ζ:Φ}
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
variable {Φ:Type} [Field Φ] [Algebra E Φ] {φ:MvPolynomial Coord E →ₐ[E] Φ}
  {U V:Polynomial Φ} {y₀:Coord→E} {ζ:Φ}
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
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {Φ:Type} [Field Φ] [Algebra E Φ] {φ:MvPolynomial Coord E →ₐ[E] Φ}
  {U V:Polynomial Φ} {y₀:Coord→E} {ζ:Φ}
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
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
namespace Reduces
end Reduces
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
def cloud (E:Type) [Field E] [Algebra E Φ] (f:Polynomial Φ):=
  Submodule.span E (Set.range f.coeff)
instance cloud_finite:Module.Finite E (cloud E f):=
  Module.Finite.span_of_finite E f.finite_range_coeff
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
open UniqueFactorizationMonoid
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {ι:Type} {I:Finset ι}
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
theorem q1237 (hf:f.Splits) (hg:g.natDegree≤n) (z:Φ) :
    resultant (taylor z f) (taylor z g) f.natDegree n=resultant f g f.natDegree n:=by
  have hx:(taylor z f).roots.map (fun x=>x+z)=f.roots:=by
    simpa only [map_one,one_mul,taylor_apply] using
      f.map_roots_comp_C_mul_X_add_C 1 z isUnit_one
  have ht:=resultant_eq_prod_eval (taylor z f) (taylor z g) n (by simpa using hg)
    (hf.taylor z)
  rw [natDegree_taylor,leadingCoeff_taylor] at ht
  rw [ht,resultant_eq_prod_eval _ _ _ hg hf,←hx,Multiset.map_map]
  congr 2
  exact congrArg (fun w=> (taylor z f).roots.map w) (funext fun x=> taylor_eval z g x)
theorem q252 (f:Polynomial Φ) (hg:g.natDegree≤n) (z:Φ) :
    resultant (taylor z f) (taylor z g) f.natDegree n=resultant f g f.natDegree n:=by
  let ι:=algebraMap Φ (SplittingField f)
  apply ι.injective
  have ht:=q1237 (SplittingField.splits f)
    (show (g.map ι).natDegree≤n by simpa using hg) (ι z)
  rw [natDegree_map] at ht
  rw [←resultant_map_map,←resultant_map_map,map_taylor,map_taylor]
  exact ht
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
theorem q361 (hf:f≠0) (hg:g.natDegree≤n) (hc:IsCoprime f g) :
    resultant f g f.natDegree n≠0:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hg
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)) (resultant_ne_zero _ _ hc)
theorem q616 [CharP Φ 2130706433] (hf:Irreducible f)
    (h:f.natDegree<2130706433):IsCoprime f (derivative f):=by
  have hd:0<f.natDegree:=Irreducible.natDegree_pos hf
  have he:(f.natDegree:Φ)≠0:=
    (CharP.cast_eq_zero_iff Φ 2130706433 f.natDegree).not.mpr
      (Nat.not_dvd_of_pos_of_lt hd h)
  have hn:derivative f≠0:=by
    intro hz
    have hx:=coeff_derivative f (f.natDegree-1)
    rw [hz,coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hd] at hx
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero) he hx.symm
  refine hf.coprime_iff_not_dvd.mpr fun h'=> ?_
  have h₁:=natDegree_le_of_dvd h' hn
  have h₂:=natDegree_derivative_le f
  omega
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {δ:Derivation ℤ Φ Φ}
def turn (δ:Derivation ℤ Φ Φ) (n:ℕ) (f:Polynomial Φ):=
  (coeffDer δ)^[n] f
theorem q362 (δ:Derivation ℤ Φ Φ) (n:ℕ) (f:Polynomial Φ) (i:ℕ) :
    (turn δ n f).coeff i=δ^[n] (f.coeff i):=by
  unfold turn
  induction n with
  | zero=> rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',q46,ih,Function.iterate_succ_apply']
theorem q134 (δ:Derivation ℤ Φ Φ) (n:ℕ) (f:Polynomial Φ) :
    (turn δ n f).natDegree≤f.natDegree:=by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
  rw [q362,coeff_eq_zero_of_natDegree_lt hi]
  exact Function.iterate_fixed (map_zero δ) _
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {δ:Derivation ℤ Φ Φ}
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {δ:Derivation ℤ Φ Φ}
variable {p₀ v:Polynomial Φ}
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {δ:Derivation ℤ Φ Φ}
end Aster71.Pool
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
structure Scale (Φ:Type) [Field Φ] where
  val:Φ→ℚ
  integral: ∀ x,∃ m:ℤ,val x=m
  times: ∀ x y,x≠0→y≠0→val (x*y)=val x+val y
  plus: ∀ x y,x≠0→y≠0→x+y≠0→min (val x) (val y)≤val (x+y)
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
theorem Scale.one (v:Scale Φ):v.val 1=0:=by
  have h:=v.times _ _ one_ne_zero one_ne_zero
  rw [one_mul] at h
  linarith
theorem Scale.q1225 (v:Scale Φ):v.val (-1)=0:=by
  have h:=v.times _ _ (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_mul_neg,one_mul,v.one] at h
  linarith
theorem Scale.neg (v:Scale Φ) (x:Φ):v.val (-x)=v.val x:=by
  by_cases hx:x=0
  · simp [hx]
  simpa only [neg_one_mul,v.q1225,zero_add] using
    v.times _ _ (neg_ne_zero.mpr one_ne_zero) hx
theorem Scale.jump (hv:v.val x< v.val y):v.val x+1≤v.val y:=by
  obtain ⟨a,ha⟩:=v.integral x
  obtain ⟨b,hb⟩:=v.integral y
  rw [ha,hb] at hv ⊢
  exact_mod_cast Int.add_one_le_iff.mpr (show a<b by exact_mod_cast hv)
def Holds (v:Scale Φ) (x:Φ) (r:ℚ):=x≠0→ r≤v.val x
namespace Holds
theorem zero (v:Scale Φ) (q:ℚ):Holds v 0 q:=fun h=> (h rfl).elim
theorem one (v:Scale Φ):Holds v 1 0:=fun _=> v.one.ge
theorem mono (h:Holds v x α) (he:β≤α):Holds v x β:=fun hx=> he.trans (h hx)
theorem neg (h:Holds v x α):Holds v (-x) α:=by
  intro hx
  rw [v.neg]
  exact h (neg_ne_zero.mp hx)
theorem add (ha:Holds v x α) (hb:Holds v y α):Holds v (x+y) α:=by
  by_cases hx:x=0
  · simpa [hx] using hb
  by_cases hy:y=0
  · simpa [hy] using ha
  exact fun he=> (le_min (ha hx) (hb hy)).trans (v.plus x y hx hy he)
theorem mul (ha:Holds v x α) (hb:Holds v y β):Holds v (x*y) (α+β):=by
  intro he
  have hx:=left_ne_zero_of_mul he
  have hy:=right_ne_zero_of_mul he
  rw [v.times _ _ hx hy]
  exact add_le_add (ha hx) (hb hy)
theorem pow (ha:Holds v x α) (n:ℕ):Holds v (x^n) (n*α):=by
  induction n with
  | zero=> simpa using one v
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul ha
theorem nat (v:Scale Φ) (n:ℕ):Holds v (n:Φ) 0:=by
  induction n with
  | zero=> rw [Nat.cast_zero];exact zero _ _
  | succ n ih=> rw [Nat.cast_succ];exact ih.add (one _)
theorem int (v:Scale Φ) (n:ℤ):Holds v (n:Φ) 0:=by
  cases n with
  | ofNat i=> simpa using nat v i
  | negSucc i=> simpa using (nat v (i+1)).neg
end Holds
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
variable {ι:Type} {I:Finset ι} {b₀:ι→Φ} {b₁:ι→ℚ}
theorem Holds.sum (hx: ∀ i∈I,Holds v (b₀ i) α):Holds v (∑ i∈I,b₀ i) α:=by
  induction I using Finset.induction_on with
  | empty=> rw [sum_empty];exact zero _ _
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (hx _ (mem_insert_self ..)).add (ih fun j hj=> hx j (mem_insert_of_mem hj))
theorem Holds.prod (hx: ∀ i∈I,Holds v (b₀ i) (b₁ i)) :
    Holds v (∏ i∈I,b₀ i) (∑ i∈I,b₁ i):=by
  induction I using Finset.induction_on with
  | empty=> rw [sum_empty,prod_empty];exact one _
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hx _ (mem_insert_self ..)).mul (ih fun j hj=> hx j (mem_insert_of_mem hj))
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
def cost (v:Scale Φ) (μ:ℚ) (f:Polynomial Φ) (i:ℕ):=v.val (f.coeff i)+μ*i
def score (v:Scale Φ) (μ:ℚ) (f:Polynomial Φ):=
  if h:f.support.Nonempty then f.support.inf' h (cost v μ f) else 0
theorem Scale.le_cost (v:Scale Φ) (μ:ℚ) (hi:f.coeff i≠0) :
    score v μ f≤v.val (f.coeff i)+μ*i:=by
  have hm:=mem_support_iff.mpr hi
  rw [score,dite_eq_left (show f.support.Nonempty from ⟨_,hm⟩)]
  exact Finset.inf'_le _ hm
theorem Scale.coeff (v:Scale Φ) (μ:ℚ) (f:Polynomial Φ) (i:ℕ) :
    Holds v (f.coeff i) (score v μ f-μ*i):=by
  exact fun hi=> sub_le_iff_le_add.mpr (v.le_cost μ hi)
theorem Scale.first (v:Scale Φ) (μ:ℚ) (hf:f≠0) :
    ∃ i,f.coeff i≠0∧v.val (f.coeff i)+μ*i=score v μ f ∧
      ∀ j,f.coeff j≠0→v.val (f.coeff j)+μ*j=score v μ f→i≤j:=by
  have he:f.support.Nonempty:=support_nonempty.mpr hf
  obtain ⟨i,hi,hi'⟩:=Finset.exists_mem_eq_inf' he (cost v μ f)
  let J:=f.support.filter fun j=> cost v μ f j=score v μ f
  have hj:J.Nonempty:=⟨i,mem_filter.mpr ⟨hi,by rw [score,dite_eq_left he,hi']⟩⟩
  obtain ⟨hu,hv⟩:=mem_filter.mp (J.min'_mem hj)
  exact ⟨_,mem_support_iff.mp hu,hv,fun j h h' =>
    Finset.min'_le J j (mem_filter.mpr ⟨mem_support_iff.mpr h,h'⟩)⟩
theorem q131 (hf:f≠0) (h: ∀ i,Holds v (f.coeff i) (α-μ*i)):α≤score v μ f:=by
  obtain ⟨i,hi,he,_⟩:=v.first μ hf
  rw [←he]
  exact sub_le_iff_le_add.mp (h i hi)
theorem Scale.plain (v:Scale Φ) (f:Polynomial Φ) (i:ℕ) :
    Holds v (f.coeff i) (score v 0 f):=by simpa using v.coeff 0 f i
theorem Scale.low (v:Scale Φ) (hm:0≤μ) (hf:f≠0):score v 0 f≤score v μ f:=
  q131 hf fun i=> (v.plain _ _).mono (sub_le_self _ (by positivity))
theorem Scale.high (v:Scale Φ) (hm:0≤μ) (hf:f≠0) :
    score v μ f≤score v 0 f+μ*f.natDegree:=by
  obtain ⟨i,hi,he,_⟩:=v.first 0 hf
  simp only [zero_mul,add_zero] at he
  have h:=v.le_cost μ hi
  rw [he] at h
  exact h.trans (by gcongr; exact le_natDegree_of_ne_zero hi)
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
end Aster71.Gauge
end
end
end
end
section
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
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
theorem q96 (z:Φ) (hf:f≠0):taylor z f ≠0:=by simpa using hf
theorem q360 (hz:Holds v z 0) (hf:f≠0):score v 0 f≤score v 0 (taylor z f):=by
  refine q131 (q96 z hf) fun i=> ?_
  rw [zero_mul,sub_zero,taylor_coeff,eval_eq_sum_range]
  refine Holds.sum fun j _=> ?_
  rw [hasseDeriv_coeff]
  exact (((Holds.nat v _).mul (v.plain f _)).mul (hz.pow _)).mono (by simp)
theorem translated (hz:Holds v z 0) (hf:f≠0):score v 0 (taylor z f)=score v 0 f:=by
  apply le_antisymm _ (q360 hz hf)
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero] using
    q360 hz.neg (q96 z hf)
def gain (v:Scale Φ) (μ:ℚ) (z:Φ) (f:Polynomial Φ):=
  score v μ (taylor z f)-score v 0 f
theorem q1229 (hz:Holds v z 0) (hm:0≤μ) (hf:f≠0):0≤gain v μ z f:=by
  rw [gain,sub_nonneg,←translated hz hf]
  exact v.low hm (q96 z hf)
theorem gain_le (hz:Holds v z 0) (hm:0≤μ) (hf:f≠0):gain v μ z f≤μ*f.natDegree:=by
  have h:=v.high hm (q96 z hf)
  rw [natDegree_taylor,translated hz hf] at h
  exact sub_le_iff_le_add'.mpr h
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
def ramp (β:ℚ) (i:ℕ):=max 0 (β-i)
def stairs (β:ℚ) (n:ℕ):= ∑ i∈range n,ramp β i
theorem ramp_ge (β:ℚ) (i:ℕ):0≤ramp β i:=le_max_left _ _
theorem ramp_ge' (β:ℚ) (i:ℕ):β-i≤ramp β i:=le_max_right _ _
theorem q359 (h:β≤n):ramp β n=0:=
  max_eq_left (sub_nonpos.mpr h)
theorem q1231 (h:0≤β):ramp β 0=β:=by simp [ramp,h]
theorem q1232 (ha:0≤α) (ha':α≤1) (β:ℚ) (i:ℕ) :
    α*(ramp β i-ramp β (i+1))≤ramp β i-ramp (β-α) i:=by
  have h₁:=mul_le_mul_of_nonneg_left (ramp_ge' β i) (sub_nonneg.mpr ha')
  have h₂:=mul_le_mul_of_nonneg_left (ramp_ge' β (i+1)) ha
  rw [Nat.cast_add,Nat.cast_one] at h₂
  have h₃:ramp (β-α) i≤(1-α)*ramp β i+α*ramp β (i+1):=
    max_le (add_nonneg (mul_nonneg (sub_nonneg.mpr ha') (ramp_ge _ _))
      (mul_nonneg ha (ramp_ge _ _))) (by linarith only [h₁,h₂])
  linarith only [h₃]
theorem q1228 (ha:0≤α) (ha':α≤1) (hb:0≤β) (hb':β≤n) :
    α*β≤stairs β n-stairs (β-α) n:=by
  have hx:=sum_le_sum (s:=range n) (fun i _=> q1232 ha ha' β i)
  rw [←mul_sum,sum_range_sub',q1231 hb,q359 hb',sub_zero,sum_sub_distrib] at hx
  exact hx
theorem q1235 (β:ℚ) (h:m≤n):stairs β m≤stairs β n:=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _=> ramp_ge _ _)
theorem q1233 (h:m≤n):stairs m m=stairs m n:=by
  apply sum_subset (range_mono h)
  intro i _ hi
  exact q359 (by exact_mod_cast (not_lt.mp (mt mem_range.mpr hi)))
theorem q1236 (hb:0≤β) (m n:ℕ) :
    stairs (m+β) (m+n)=stairs m m+m*β+stairs β n:=by
  have he (i:ℕ) (hi:i∈range m):ramp (m+β) i=ramp m i+β:=by
    have h:(i:ℚ)≤m:=by exact_mod_cast (mem_range.mp hi).le
    rw [ramp,ramp,max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  have hh (i:ℕ):ramp (m+β) (m+i)=ramp β i:=by
    rw [ramp,ramp,Nat.cast_add,add_sub_add_left_eq_sub]
  rw [stairs,sum_range_add,sum_congr rfl he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  simp_rw [hh]
  rfl
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
theorem q1230 (h:i≤j) (α β:ℚ) :
    ramp (α+β) j≤ramp α (j-i)+ramp β i:=by
  refine max_le (add_nonneg (ramp_ge _ _) (ramp_ge _ _)) ?_
  have h₁:=ramp_ge' α (j-i)
  rw [Nat.cast_sub h] at h₁
  linarith only [h₁,ramp_ge' β i]
theorem q1234 (ha:0≤α) (ha':α≤m) (hb:0≤β) (hb':β≤n) :
    ∃ c:ℕ,c≤m∧α*β≤stairs (c+β) (m+n)-stairs c m-stairs (β-(α-c)) n:=by
  let c:= ⌊α⌋₊
  have hc:(c:ℚ)≤α:=Nat.floor_le ha
  have hcm:c≤m:=by exact_mod_cast hc.trans ha'
  have h₁:=q1228 (sub_nonneg.mpr hc) (show α-c≤1 by
    have h:α<(c:ℚ)+1:=Nat.lt_floor_add_one α
    linarith) hb hb'
  have h₂:=q1235 (c+β) (Nat.add_le_add_right hcm n)
  rw [q1236 hb] at h₂
  refine ⟨c,hcm,?_⟩
  rw [←q1233 hcm]
  linarith only [h₁,h₂]
theorem q1227 (M:Matrix (Fin m) (Fin m) Φ) (r c:Fin m→ℚ)
    (h: ∀ i j,Holds v (M i j) (r i+c j)) :
    Holds v M.det ((∑ i,r i)+∑ i,c i):=by
  rw [Matrix.det_apply']
  apply Holds.sum
  intro σ _
  have hp:=Holds.prod (I:=univ) (b₀:=fun i=> M (σ i) i) (b₁:=fun i=> r (σ i)+c i)
    (fun i _=> h (σ i) i)
  rw [sum_add_distrib,Equiv.sum_comp σ r] at hp
  exact ((Holds.int v _).mul hp).mono (by simp)
theorem q614 (α μ:ℚ) (m:ℕ) :
    (∑ i:Fin m,μ*ramp α i)=μ*stairs α m:=by
  rw [←mul_sum,stairs,←Fin.sum_univ_eq_sum_range]
theorem q1226 (α μ γ:ℚ) (m:ℕ) :
    (∑ i:Fin m,(γ-μ*ramp α i))=m*γ-μ*stairs α m:=by
  rw [sum_sub_distrib,q614,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
structure Prices (v:Scale Φ) (μ:ℚ) (f:Polynomial Φ) (m:ℕ) (q₀ α:ℚ):Prop where
  low:0≤α
  high:α≤m
  plain: ∀ i,Holds v (f.coeff i) q₀
  tilt: ∀ i,Holds v (f.coeff i) (q₀+μ*α-μ*i)
theorem Prices.column (hf:Prices v μ f m q₀ α) (hμ:0≤μ) (β:ℚ) (h:i≤j) :
    Holds v (f.coeff (j-i)) (μ*ramp (α+β) j+(q₀-μ*ramp β i)):=by
  have he:=mul_le_mul_of_nonneg_left (q1230 h α β) hμ
  rw [mul_add] at he
  by_cases hi:α≤((j-i:ℕ):ℚ)
  · rw [q359 hi] at he
    exact (hf.plain _).mono (by linarith)
  rw [show ramp α (j-i)=α-((j-i:ℕ):ℚ) from max_eq_right (sub_nonneg.mpr (le_of_not_ge hi))] at he
  exact (hf.tilt _).mono (by linarith)
theorem q133 (hf:Prices v μ f m q₀ α) (hg:Prices v μ g n q₁ β)
    (hμ:0≤μ) :
    Holds v (resultant f g m n) (n*q₀+m*q₁+μ*(α*β)):=by
  obtain ⟨c,_,hc⟩:=q1234 hf.low hf.high hg.low hg.high
  let R:=fun i:Fin (m+n)=> μ*ramp (c+β) i
  let D:Fin (m+n)→ℚ:=fun j:Fin (m+n)=> j.addCases
    (fun u:Fin m=> q₁-μ*ramp c u) (fun u:Fin n=> q₀-μ*ramp (β-(α-c)) u)
  have h (i j:Fin (m+n)):Holds v (sylvester f g m n i j) (R i+D j):=by
    unfold sylvester R D
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj=> rw [add_comm (c:ℚ) β];exact hg.column hμ c hj.1
      exact Holds.zero _ _
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        rw [show (c:ℚ)+β=α+(β-(α-c)) by ring]
        exact hf.column hμ _ hj.1
      exact Holds.zero _ _
  refine (q1227 _ R D h).mono ?_
  unfold R D
  rw [q614,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,q1226]
  linarith only [mul_le_mul_of_nonneg_left hc hμ]
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
def lift (v:Scale Φ) (μ:ℚ) (z:Φ) (f:Polynomial Φ):=
  gain v μ z f / μ
theorem gain_eq (hμ:0<μ) (v:Scale Φ) (z:Φ) (f:Polynomial Φ) :
    μ*lift v μ z f=gain v μ z f:=mul_div_cancel₀ _ hμ.ne'
theorem q132 (hz:Holds v z 0) (hμ:0<μ) (hf:f≠0) :
    Prices v μ (taylor z f) f.natDegree (score v 0 f) (lift v μ z f):=by
  refine ⟨div_nonneg (q1229 hz hμ.le hf) hμ.le,?_,?_,?_⟩
  · rw [lift,div_le_iff₀' hμ]
    exact gain_le hz hμ.le hf
  · intro i
    rw [←translated hz hf]
    exact v.plain _ _
  intro i
  rw [gain_eq hμ,gain,add_sub_cancel]
  exact v.coeff _ _ _
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
variable {ι:Type} {I:Finset ι} {b₀:ι→Φ} {b₁:ι→ℚ}
variable [DecidableEq ι]
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
def Steady (v:Scale Φ) (δ:Derivation ℤ Φ Φ):=
  ∀ x q,Holds v x q→Holds v (δ x) q
theorem q615 (hz:δ z=0) (f:Polynomial Φ) :
    taylor z (coeffDer δ f)=coeffDer δ (taylor z f):=by
  induction f using Polynomial.induction_on' with
  | add p q hp hq=> rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    induction n with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,q99,taylor_C,taylor_C,q99]
    | succ n ih =>
      have hX:coeffDer δ Polynomial.X=0:=by ext i;rw [q46,coeff_X];split <;> simp
      rw [mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hX,mul_zero,zero_add,taylor_mul,ih,
        taylor_X,map_add _ Polynomial.X,hX,q99,hz,map_zero,add_zero,mul_zero,zero_add]
theorem Prices.steady (hv:Steady v δ) (hf:Prices v μ f m q₀ α) :
    Prices v μ (coeffDer δ f) m q₀ α:=
  ⟨hf.low,hf.high,fun i=> hv _ _ (hf.plain i),fun i=> hv _ _ (hf.tilt i)⟩
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →+*Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
def Depth (φ:MvPolynomial Coord E →+*Φ) (u:Coord→E) (x:Φ) (n:ℕ):=
  ∃ P a,φ P=x∧Leaf (RingHom.ker φ) u (Ideal.Quotient.mk _ P) a∧a.degree=n
namespace Depth
end Depth
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →+*Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace RationalDepth
end RationalDepth
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →+*Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
structure Local (v:Scale Φ) (φ:MvPolynomial Coord E →+*Φ) (u:Coord→E):Prop where
  marked:Marked (RingHom.ker φ) u
  exact_order: ∀ x n,Depth φ u x n→v.val x=n
namespace Local
end Local
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →+*Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Local
end Local
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
open Sprig Banner
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Local
end Local
end Aster71.Gauge
end
end
section
set_option backward.isDefEq.respectTransparency false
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
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
end Aster71.Gauge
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
open Koala73.Loom
end Aster71.Deck
end
end
end
end
