import ProximityPrize.SubmissionLower.BevelLedger


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


variable {Y₀ : ℕ}

theorem tiles_eq (a w z p L : ℕ) :
    tiles a w z p L = tiles a w z p (a+w-(a+w-L)) := by
  ext x
  rw [tile,tile,ord_eq]
  omega

theorem first_eq (x : Shape) : x.degree-(x 1+x 2+x 3) = x 0 := by
  rw [deg_eq]
  omega

def valueCount (a w z p L : ℕ) :=
  baseCount a w z p - fastRows a w (a+w-L) 1 0 0 0

theorem valueCount_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueCount a w z p L = count a w z p L := by
  have he := loss_eq hf (item 1 0 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueCount,baseCount_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.count,count,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 1 0 0 0)
  omega

def valueDegree (a w z p L : ℕ) :=
  baseDegree a w z p - fastRows a w (a+w-L) 0 1 0 0

theorem valueDegree_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueDegree a w z p L = degree a w z p L := by
  have he := loss_eq hf (item 0 1 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueDegree,baseDegree_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.degree,degree,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 1 0 0)
  omega

def valueDepth (a w z p L : ℕ) :=
  baseDepth a w z p - fastRows a w (a+w-L) 0 0 1 0

theorem valueDepth_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueDepth a w z p L = depth a w z p L := by
  have he := loss_eq hf (item 0 0 1 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueDepth,baseDepth_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.depth,depth,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 0 1 0)
  omega

def valuePoles (a w z p L : ℕ) :=
  basePoles a w z p - fastRows a w (a+w-L) 0 0 0 1

theorem valuePoles_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valuePoles a w z p L = poles a w z p L := by
  have he := loss_eq hf (item 0 0 0 1)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valuePoles,basePoles_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.poles,poles,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 0 0 1)
  omega


end Aster71.Bevel
end
end
