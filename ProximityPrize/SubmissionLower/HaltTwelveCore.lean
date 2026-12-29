import ProximityPrize.SubmissionLower.Parity
import ProximityPrize.SubmissionLower.RowBounds
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem flip10 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
private theorem flip20 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
private theorem flip21 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
private theorem flip30 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
private theorem flip31 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
private theorem flip32 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem die1111111 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
private theorem die111112 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
private theorem die11122 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem die1222 (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die2222 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die11113 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) (by decide))
private theorem die1123 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) (by decide))
private theorem die223 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))
private theorem expand0 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (T H)) =
    (1) * z^1 * T (pd 0 H) +
    (1) * T (pd 1 H) := by
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand3 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 3 (T H)) =
    (1) * z^4 * T (pd 0 H) := by
  simp only [jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand2 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 2 (T H)) =
    (1) * z^3 * T (pd 0 H) +
    (6) * T (pd 3 H) := by
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand1 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (T H)) =
    (1) * z^2 * T (pd 0 H) +
    (-2) * T (pd 2 H) := by
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand00 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (T H))) =
    (1) * z^2 * T (pd 0 (pd 0 H)) +
    (2) * z^1 * T (pd 0 (pd 1 H)) +
    (1) * T (pd 1 (pd 1 H)) := by
  rw [expand0 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand03 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 3 (T H))) =
    (1) * z^5 * T (pd 0 (pd 0 H)) +
    (1) * z^4 * T (pd 0 (pd 1 H)) := by
  rw [expand3 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand33 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 3 (pd 3 (T H))) =
    (1) * z^8 * T (pd 0 (pd 0 H)) := by
  rw [expand3 α β hi ht]
  simp only [jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand02 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 2 (T H))) =
    (1) * z^4 * T (pd 0 (pd 0 H)) +
    (1) * z^3 * T (pd 0 (pd 1 H)) +
    (6) * z^1 * T (pd 0 (pd 3 H)) +
    (6) * T (pd 1 (pd 3 H)) := by
  rw [expand2 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand23 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 2 (pd 3 (T H))) =
    (1) * z^7 * T (pd 0 (pd 0 H)) +
    (6) * z^4 * T (pd 0 (pd 3 H)) := by
  rw [expand3 α β hi ht]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand22 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 2 (pd 2 (T H))) =
    (1) * z^6 * T (pd 0 (pd 0 H)) +
    (12) * z^3 * T (pd 0 (pd 3 H)) := by
  rw [expand2 α β hi ht]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
  all_goals ring1

private theorem expand01 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (T H))) =
    (1) * z^3 * T (pd 0 (pd 0 H)) +
    (1) * z^2 * T (pd 0 (pd 1 H)) +
    (-2) * z^1 * T (pd 0 (pd 2 H)) +
    (-2) * T (pd 1 (pd 2 H)) := by
  rw [expand1 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand13 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 3 (T H))) =
    (1) * z^6 * T (pd 0 (pd 0 H)) +
    (-2) * z^4 * T (pd 0 (pd 2 H)) := by
  rw [expand3 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand12 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 2 (T H))) =
    (1) * z^5 * T (pd 0 (pd 0 H)) +
    (-2) * z^3 * T (pd 0 (pd 2 H)) +
    (6) * z^2 * T (pd 0 (pd 3 H)) +
    (-12) * T (pd 2 (pd 3 H)) := by
  rw [expand2 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand11 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (T H))) =
    (1) * z^4 * T (pd 0 (pd 0 H)) +
    (-4) * z^2 * T (pd 0 (pd 2 H)) +
    (4) * T (pd 2 (pd 2 H)) := by
  rw [expand1 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand000 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (T H)))) =
    (1) * z^3 * T (pd 0 (pd 0 (pd 0 H))) +
    (3) * z^2 * T (pd 0 (pd 0 (pd 1 H))) +
    (3) * z^1 * T (pd 0 (pd 1 (pd 1 H))) +
    (1) * T (pd 1 (pd 1 (pd 1 H))) := by
  rw [expand00 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand003 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 3 (T H)))) =
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 H))) +
    (2) * z^5 * T (pd 0 (pd 0 (pd 1 H))) +
    (1) * z^4 * T (pd 0 (pd 1 (pd 1 H))) := by
  rw [expand03 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand033 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 3 (pd 3 (T H)))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 H))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 1 H))) := by
  rw [expand33 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand002 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 2 (T H)))) =
    (1) * z^5 * T (pd 0 (pd 0 (pd 0 H))) +
    (2) * z^4 * T (pd 0 (pd 0 (pd 1 H))) +
    (1) * z^3 * T (pd 0 (pd 1 (pd 1 H))) +
    (6) * z^2 * T (pd 0 (pd 0 (pd 3 H))) +
    (12) * z^1 * T (pd 0 (pd 1 (pd 3 H))) +
    (6) * T (pd 1 (pd 1 (pd 3 H))) := by
  rw [expand02 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand023 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 2 (pd 3 (T H)))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 H))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 1 H))) +
    (6) * z^5 * T (pd 0 (pd 0 (pd 3 H))) +
    (6) * z^4 * T (pd 0 (pd 1 (pd 3 H))) := by
  rw [expand23 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand022 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 2 (pd 2 (T H)))) =
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 H))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 H))) +
    (12) * z^4 * T (pd 0 (pd 0 (pd 3 H))) +
    (12) * z^3 * T (pd 0 (pd 1 (pd 3 H))) := by
  rw [expand22 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand223 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 2 (pd 2 (pd 3 (T H)))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 H))) +
    (12) * z^7 * T (pd 0 (pd 0 (pd 3 H))) := by
  rw [expand23 α β hi ht]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
  all_goals ring1

private theorem expand222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 2 (pd 2 (pd 2 (T H)))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 H))) +
    (18) * z^6 * T (pd 0 (pd 0 (pd 3 H))) := by
  rw [expand22 α β hi ht]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
  all_goals ring1

private theorem expand001 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (T H)))) =
    (1) * z^4 * T (pd 0 (pd 0 (pd 0 H))) +
    (2) * z^3 * T (pd 0 (pd 0 (pd 1 H))) +
    (1) * z^2 * T (pd 0 (pd 1 (pd 1 H))) +
    (-2) * z^2 * T (pd 0 (pd 0 (pd 2 H))) +
    (-4) * z^1 * T (pd 0 (pd 1 (pd 2 H))) +
    (-2) * T (pd 1 (pd 1 (pd 2 H))) := by
  rw [expand01 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand013 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 3 (T H)))) =
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 H))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 H))) +
    (-2) * z^5 * T (pd 0 (pd 0 (pd 2 H))) +
    (-2) * z^4 * T (pd 0 (pd 1 (pd 2 H))) := by
  rw [expand13 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand133 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 3 (pd 3 (T H)))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 H))) +
    (-2) * z^8 * T (pd 0 (pd 0 (pd 2 H))) := by
  rw [expand33 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand012 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 2 (T H)))) =
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 H))) +
    (1) * z^5 * T (pd 0 (pd 0 (pd 1 H))) +
    (-2) * z^4 * T (pd 0 (pd 0 (pd 2 H))) +
    (-2) * z^3 * T (pd 0 (pd 1 (pd 2 H))) +
    (6) * z^3 * T (pd 0 (pd 0 (pd 3 H))) +
    (6) * z^2 * T (pd 0 (pd 1 (pd 3 H))) +
    (-12) * z^1 * T (pd 0 (pd 2 (pd 3 H))) +
    (-12) * T (pd 1 (pd 2 (pd 3 H))) := by
  rw [expand12 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 2 (pd 3 (T H)))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 H))) +
    (-2) * z^7 * T (pd 0 (pd 0 (pd 2 H))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 3 H))) +
    (-12) * z^4 * T (pd 0 (pd 2 (pd 3 H))) := by
  rw [expand23 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 2 (pd 2 (T H)))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 H))) +
    (-2) * z^6 * T (pd 0 (pd 0 (pd 2 H))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 3 H))) +
    (-24) * z^3 * T (pd 0 (pd 2 (pd 3 H))) := by
  rw [expand22 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand011 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 1 (T H)))) =
    (1) * z^5 * T (pd 0 (pd 0 (pd 0 H))) +
    (1) * z^4 * T (pd 0 (pd 0 (pd 1 H))) +
    (-4) * z^3 * T (pd 0 (pd 0 (pd 2 H))) +
    (-4) * z^2 * T (pd 0 (pd 1 (pd 2 H))) +
    (4) * z^1 * T (pd 0 (pd 2 (pd 2 H))) +
    (4) * T (pd 1 (pd 2 (pd 2 H))) := by
  rw [expand11 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 3 (T H)))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 H))) +
    (-4) * z^6 * T (pd 0 (pd 0 (pd 2 H))) +
    (4) * z^4 * T (pd 0 (pd 2 (pd 2 H))) := by
  rw [expand13 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 2 (T H)))) =
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 H))) +
    (-4) * z^5 * T (pd 0 (pd 0 (pd 2 H))) +
    (4) * z^3 * T (pd 0 (pd 2 (pd 2 H))) +
    (6) * z^4 * T (pd 0 (pd 0 (pd 3 H))) +
    (-24) * z^2 * T (pd 0 (pd 2 (pd 3 H))) := by
  rw [expand12 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
  all_goals ring1

private theorem expand111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 1 (T H)))) =
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 H))) +
    (-6) * z^4 * T (pd 0 (pd 0 (pd 2 H))) +
    (12) * z^2 * T (pd 0 (pd 2 (pd 2 H))) +
    (-8) * T (pd 2 (pd 2 (pd 2 H))) := by
  rw [expand11 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0000 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (T H))))) =
    (1) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (4) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (6) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (4) * z^1 * T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
    (1) * T (pd 1 (pd 1 (pd 1 (pd 1 H)))) := by
  rw [expand000 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0003 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) =
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (3) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (3) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (1) * z^4 * T (pd 0 (pd 1 (pd 1 (pd 1 H)))) := by
  rw [expand003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0033 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 3 (pd 3 (T H))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) := by
  rw [expand033 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0002 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) =
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (3) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (3) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (1) * z^3 * T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
    (6) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (18) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (18) * z^1 * T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
    (6) * T (pd 1 (pd 1 (pd 1 (pd 3 H)))) := by
  rw [expand002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0023 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (2) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (6) * z^4 * T (pd 0 (pd 1 (pd 1 (pd 3 H)))) := by
  rw [expand023 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0022 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (2) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (24) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (12) * z^3 * T (pd 0 (pd 1 (pd 1 (pd 3 H)))) := by
  rw [expand022 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0223 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 2 (pd 2 (pd 3 (T H))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (12) * z^7 * T (pd 0 (pd 0 (pd 1 (pd 3 H)))) := by
  rw [expand223 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (18) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (18) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 3 H)))) := by
  rw [expand222 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0001 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (T H))))) =
    (1) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (3) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (3) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (1) * z^2 * T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
    (-2) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-6) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (-6) * z^1 * T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
    (-2) * T (pd 1 (pd 1 (pd 1 (pd 2 H)))) := by
  rw [expand001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0013 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (2) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (-2) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-4) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (-2) * z^4 * T (pd 0 (pd 1 (pd 1 (pd 2 H)))) := by
  rw [expand013 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0133 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 3 (pd 3 (T H))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (-2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-2) * z^8 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) := by
  rw [expand133 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0012 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) =
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (2) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (1) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (-2) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-4) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (-2) * z^3 * T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
    (6) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (12) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (6) * z^2 * T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
    (-12) * z^2 * T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
    (-24) * z^1 * T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
  rw [expand012 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

private theorem expand0123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 2 (pd 3 (T H))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (-2) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-2) * z^7 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (-12) * z^5 * T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
    (-12) * z^4 * T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
  rw [expand123 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (-2) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-2) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (12) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (-24) * z^4 * T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
    (-24) * z^3 * T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
  rw [expand122 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand1222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 2 (pd 2 (pd 2 (T H))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (-2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (18) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (-36) * z^6 * T (pd 0 (pd 0 (pd 2 (pd 3 H)))) := by
  rw [expand222 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0011 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) =
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (2) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (1) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
    (-4) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-8) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (-4) * z^2 * T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
    (4) * z^2 * T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (8) * z^1 * T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
    (4) * T (pd 1 (pd 1 (pd 2 (pd 2 H)))) := by
  rw [expand011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (-4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-4) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (4) * z^5 * T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (4) * z^4 * T (pd 0 (pd 1 (pd 2 (pd 2 H)))) := by
  rw [expand113 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (-4) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-4) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (4) * z^4 * T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (4) * z^3 * T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
    (6) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (6) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
    (-24) * z^3 * T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
    (-24) * z^2 * T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
  rw [expand112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand1123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 2 (pd 3 (T H))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (-4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (4) * z^7 * T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (-24) * z^6 * T (pd 0 (pd 0 (pd 2 (pd 3 H)))) := by
  rw [expand123 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
  all_goals ring1

private theorem expand0111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) =
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
    (-6) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (-6) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    (12) * z^3 * T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (12) * z^2 * T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
    (-8) * z^1 * T (pd 0 (pd 2 (pd 2 (pd 2 H)))) := by
  rw [expand111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem expand1113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (-6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (12) * z^6 * T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (-8) * z^4 * T (pd 0 (pd 2 (pd 2 (pd 2 H)))) := by
  rw [expand113 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand1112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (-6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (-8) * z^3 * T (pd 0 (pd 2 (pd 2 (pd 2 H)))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
    (-36) * z^4 * T (pd 0 (pd 0 (pd 2 (pd 3 H)))) := by
  rw [expand112 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
  all_goals ring1

private theorem expand1111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (-8) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
    (24) * z^4 * T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
    (-32) * z^2 * T (pd 0 (pd 2 (pd 2 (pd 2 H)))) := by
  rw [expand111 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
  all_goals ring1

private theorem expand00000 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))) =
    (1) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (5) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (10) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (10) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (5) * z^1 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
    (1) * T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))) := by
  rw [expand0000 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand00003 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (4) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (1) * z^4 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) := by
  rw [expand0003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand00033 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (3) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (3) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) := by
  rw [expand0033 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand00002 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) =
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (4) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (6) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (4) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (1) * z^3 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
    (6) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (24) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (36) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
    (24) * z^1 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
  rw [expand0002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

private theorem expand00023 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (3) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (3) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (18) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (18) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
    (6) * z^4 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
  rw [expand0023 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand00022 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (3) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (3) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (12) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (36) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (36) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
    (12) * z^3 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
  rw [expand0022 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand00222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (2) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (18) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (36) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (18) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) := by
  rw [expand0222 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand00001 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) =
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (4) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (6) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (4) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (1) * z^2 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
    (-2) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-8) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-12) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (-8) * z^1 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
    (-2) * T (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) := by
  rw [expand0001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand00013 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (3) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (3) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (-2) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-6) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (-2) * z^4 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) := by
  rw [expand0013 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand00012 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (3) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (3) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (1) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (-2) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-6) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-6) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (-2) * z^3 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
    (6) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (18) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (18) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
    (6) * z^2 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
    (-12) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
    (-36) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) := by
  rw [expand0012 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

private theorem expand00123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H)))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (2) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (-2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-2) * z^7 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
    (-12) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
    (-24) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) := by
  rw [expand0123 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

private theorem expand00122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (-2) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-2) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (24) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
    (-24) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
    (-48) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) := by
  rw [expand0122 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

private theorem expand00011 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) =
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (3) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (3) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (1) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
    (-4) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-12) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-12) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (-4) * z^2 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
    (4) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (12) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
    (12) * z^1 * T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
  rw [expand0011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
  all_goals ring1

private theorem expand00113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (-4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-8) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-4) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (4) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (8) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
    (4) * z^4 * T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
  rw [expand0113 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand00112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (2) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (-4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-8) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-4) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (4) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (8) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
    (4) * z^3 * T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
    (6) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
    (-24) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
    (-48) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) := by
  rw [expand0112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

private theorem expand00111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (2) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
    (-6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-12) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (-6) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    (12) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (24) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
    (12) * z^2 * T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) +
    (-8) * z^2 * T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) := by
  rw [expand0111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem expand01113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (-6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (12) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
    (-8) * z^5 * T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) := by
  rw [expand1113 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem expand01111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
    (-8) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (-8) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
    (24) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (24) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
    (-32) * z^3 * T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) := by
  rw [expand1111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem expand11112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (-8) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (-32) * z^5 * T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
    (-48) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) := by
  rw [expand1112 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi,die223 hi]
  all_goals ring1

private theorem expand11111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    (-10) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
    (40) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
    (-80) * z^4 * T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) := by
  rw [expand1111 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
  all_goals ring1

private theorem expand000000 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))) =
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (6) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (15) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (20) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (15) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (6) * z^1 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (1) * T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) := by
  rw [expand00000 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand000003 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (5) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (10) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (10) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (5) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (1) * z^4 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) := by
  rw [expand00003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand000033 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (4) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) := by
  rw [expand00033 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand000002 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (5) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (10) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (10) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (5) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (1) * z^3 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (6) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (30) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (60) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
    (60) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) := by
  rw [expand00002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

private theorem expand000023 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (4) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (36) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
    (24) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) := by
  rw [expand00023 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

private theorem expand000022 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (48) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (72) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
    (48) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) := by
  rw [expand00022 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

private theorem expand000222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (3) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (3) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (18) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (54) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (54) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
    (18) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) := by
  rw [expand00222 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand000001 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) =
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (5) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (10) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (10) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (5) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (1) * z^2 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (-2) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-10) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-20) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-20) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (-10) * z^1 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) := by
  rw [expand00001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
  all_goals ring1

private theorem expand000013 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (-2) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-8) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-12) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-8) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (-2) * z^4 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) := by
  rw [expand00013 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand000012 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (4) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (1) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (-2) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-8) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-12) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-8) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (-2) * z^3 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (24) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (36) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
    (24) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
    (-12) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
    (-48) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) := by
  rw [expand00012 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die1123 hi]
  all_goals ring1

private theorem expand000123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (3) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (3) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (-2) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-2) * z^7 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (18) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (18) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
    (-12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
    (-36) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) := by
  rw [expand00123 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

private theorem expand000122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (3) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (3) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (-2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-2) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (36) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (36) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
    (-24) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
    (-72) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) := by
  rw [expand00122 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

private theorem expand000011 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (4) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (1) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    (-4) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-16) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-24) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-16) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (-4) * z^2 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (4) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (16) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (24) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) := by
  rw [expand00011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
  all_goals ring1

private theorem expand000113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (3) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (3) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (-4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-4) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (12) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) := by
  rw [expand00113 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
  all_goals ring1

private theorem expand000112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (3) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (3) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (-4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-12) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-4) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (4) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (12) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (18) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (18) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
    (6) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
    (-24) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
    (-72) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) := by
  rw [expand00112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1123 hi]
  all_goals ring1

private theorem expand000111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (3) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (3) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    (-6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-18) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-18) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (-6) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
    (12) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (36) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (36) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
    (-8) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  rw [expand00111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand001113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (2) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (-6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-12) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (12) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
    (-8) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  rw [expand01113 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem expand001111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (-8) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-16) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (-8) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
    (24) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (48) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (24) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
    (-32) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  rw [expand01111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem expand011112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (-8) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-8) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (24) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (-32) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
    (-48) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
    (-48) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) := by
  rw [expand11112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem expand011111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (-10) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (-10) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
    (40) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (40) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
    (-80) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  rw [expand11111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem expand111111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (-12) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    (60) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
    (-160) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  rw [expand11111 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
  all_goals ring1

private theorem expand0000000 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) =
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (7) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (21) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (35) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (35) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (21) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (7) * z^1 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) := by
  rw [expand000000 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

private theorem expand0000003 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (15) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (20) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (15) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (6) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^4 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) := by
  rw [expand000003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem expand0000002 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (15) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (20) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (15) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (6) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^3 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
    (36) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
    (90) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
    (120) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) := by
  rw [expand000002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

private theorem expand0000023 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (5) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (10) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (10) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (5) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
    (30) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
    (60) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
    (60) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) := by
  rw [expand000023 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

private theorem expand0000022 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (5) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (10) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (10) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (5) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
    (60) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
    (120) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
    (120) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) := by
  rw [expand000022 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

private theorem expand0000001 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (15) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (20) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (15) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (6) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^2 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (-2) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-12) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-30) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-40) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-30) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) := by
  rw [expand000001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
  all_goals ring1

private theorem expand0000013 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (5) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (10) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (10) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (5) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (-2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-10) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-20) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-20) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-10) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) := by
  rw [expand000013 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
  all_goals ring1

private theorem expand0000012 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (5) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (10) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (10) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (5) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (-2) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-10) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-20) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-20) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-10) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
    (30) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
    (60) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
    (60) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
    (-12) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
    (-60) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) := by
  rw [expand000012 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

private theorem expand0000122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (4) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (-2) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-8) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-8) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-2) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (12) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
    (48) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
    (72) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
    (48) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
    (-24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
    (-96) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) := by
  rw [expand000122 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die1123 hi]
  all_goals ring1

private theorem expand0000011 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (5) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (10) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (10) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (5) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (-4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-20) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-40) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-40) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-20) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (4) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
    (20) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
    (40) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) := by
  rw [expand000011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
  all_goals ring1

private theorem expand0000113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (4) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (-4) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-16) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-24) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-16) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-4) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
    (16) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
    (24) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) := by
  rw [expand000113 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
  all_goals ring1

private theorem expand0000112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (4) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (-4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-16) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-16) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-4) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
    (16) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
    (24) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
    (24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
    (36) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
    (24) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
    (-24) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
    (-96) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) := by
  rw [expand000112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die11122 hi,die1123 hi]
  all_goals ring1

private theorem expand0000111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
    (-6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-36) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-24) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (-6) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (12) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
    (48) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
    (72) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
    (-8) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) := by
  rw [expand000111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand0001111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (3) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (3) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
    (-8) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-24) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (-8) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
    (24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
    (72) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
    (72) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
    (-32) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) := by
  rw [expand001111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand0011111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    (2) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    (-10) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    (-20) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
    (-10) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
    (40) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
    (80) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
    (40) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
    (-80) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) := by
  rw [expand011111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem expand00000000 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) =
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (8) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (28) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (56) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (70) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (56) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (28) * z^2 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) := by
  rw [expand0000000 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

private theorem expand00000003 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (7) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (21) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (35) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (35) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (21) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (7) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) := by
  rw [expand0000003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

private theorem expand00000002 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (7) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (21) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (35) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (35) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (21) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (7) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
    (42) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
    (126) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
    (210) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) := by
  rw [expand0000002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
  all_goals ring1

private theorem expand00000023 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (6) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (15) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (20) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (15) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
    (36) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
    (90) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
    (120) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) := by
  rw [expand0000023 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

private theorem expand00000022 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (6) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (15) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (20) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (15) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (12) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
    (72) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
    (180) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
    (240) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) := by
  rw [expand0000022 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

private theorem expand00000001 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (7) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (21) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (35) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (35) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (21) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (7) * z^3 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-2) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-14) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-42) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-70) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-70) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) := by
  rw [expand0000001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

private theorem expand00000013 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (6) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (15) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (20) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (15) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-2) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-12) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-30) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-40) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-30) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) := by
  rw [expand0000013 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
  all_goals ring1

private theorem expand00000012 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (15) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (20) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (15) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (6) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (1) * z^5 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-30) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-40) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-30) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
    (36) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
    (90) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
    (120) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
    (-12) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
    (-72) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
  rw [expand0000012 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

private theorem expand00000122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (5) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (10) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (10) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (5) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-2) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-10) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-20) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-20) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-10) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (12) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
    (60) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
    (120) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
    (120) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
    (-24) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
    (-120) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
  rw [expand0000122 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

private theorem expand00000011 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (15) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (20) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (15) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (6) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (1) * z^4 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-60) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-80) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-60) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (4) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
    (24) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
    (60) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) := by
  rw [expand0000011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
  all_goals ring1

private theorem expand00000113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (5) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (10) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (10) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (5) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-4) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-20) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-40) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-40) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-20) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
    (20) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
    (40) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) := by
  rw [expand0000113 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
  all_goals ring1

private theorem expand00000112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (5) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (10) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (10) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (5) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-4) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-20) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-40) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-40) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-20) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
    (20) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
    (40) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
    (30) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
    (60) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
    (60) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
    (-24) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
    (-120) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
  rw [expand0000112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die11122 hi,die1123 hi]
  all_goals ring1

private theorem expand00000111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (5) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (10) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (10) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (5) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-30) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-60) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-60) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-30) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
    (60) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
    (120) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
    (-8) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  rw [expand0000111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand00001111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (4) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-8) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-32) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-48) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-32) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-8) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (24) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
    (96) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
    (144) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
    (-32) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  rw [expand0001111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand00011111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (3) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (3) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-10) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-30) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
    (-30) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    (-10) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
    (40) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
    (120) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
    (120) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
    (-80) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  rw [expand0011111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand000000000 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) =
    (1) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (9) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (36) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (84) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (126) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (126) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (84) * z^3 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) := by
  rw [expand00000000 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

private theorem expand000000003 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (8) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (28) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (56) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (70) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (56) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (28) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) := by
  rw [expand00000003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

private theorem expand000000002 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (8) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (28) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (56) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (70) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (56) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (28) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
    (48) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))) +
    (168) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))) +
    (336) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) := by
  rw [expand00000002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
  all_goals ring1

private theorem expand000000022 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (7) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (21) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (35) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (35) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (21) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (7) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (12) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
    (84) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))) +
    (252) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))) +
    (420) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) := by
  rw [expand00000022 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
  all_goals ring1

private theorem expand000000001 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (8) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (28) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (56) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (70) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (56) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (28) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-2) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-16) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-56) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-112) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-140) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) := by
  rw [expand00000001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

private theorem expand000000013 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (7) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (21) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (35) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (35) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (21) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (7) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-2) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-14) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-42) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-70) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-70) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) := by
  rw [expand00000013 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

private theorem expand000000012 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (7) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (21) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (35) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (35) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (21) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (7) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-2) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-14) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-42) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-70) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-70) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
    (42) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))) +
    (126) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))) +
    (210) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) +
    (-12) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))) +
    (-84) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) := by
  rw [expand00000012 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

private theorem expand000000011 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (7) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (21) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (35) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (35) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (21) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (7) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-28) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-84) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-140) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-140) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (4) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) +
    (28) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))) +
    (84) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) := by
  rw [expand00000011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
  all_goals ring1

private theorem expand000000112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (6) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (15) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (20) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (15) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (6) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (1) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-4) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-24) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-60) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-80) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-60) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) +
    (24) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))) +
    (60) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) +
    (6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
    (36) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))) +
    (90) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))) +
    (120) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) +
    (-24) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))) +
    (-144) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) := by
  rw [expand00000112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die11122 hi,die1123 hi]
  all_goals ring1

private theorem expand000000111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (6) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (15) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (20) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (15) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (6) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (1) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-36) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-90) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-120) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-90) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) +
    (72) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))) +
    (180) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) +
    (-8) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) := by
  rw [expand00000111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand000001111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
    (5) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
    (10) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
    (10) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
    (5) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
    (-8) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
    (-40) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
    (-80) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-80) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (-40) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
    (24) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) +
    (120) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))) +
    (240) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) +
    (-32) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) := by
  rw [expand00001111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand0000000000 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) =
    (1) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (10) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (45) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (120) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (210) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (252) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (210) * z^4 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) := by
  rw [expand000000000 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

private theorem expand0000000003 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (9) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (36) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (84) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (126) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (126) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (84) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) := by
  rw [expand000000003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

private theorem expand0000000002 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (9) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (36) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (84) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (126) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (126) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (84) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))) +
    (54) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))) +
    (216) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))) +
    (504) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) := by
  rw [expand000000002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
  all_goals ring1

private theorem expand0000000022 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))))) =
    (1) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (8) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (28) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (56) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (70) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (56) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (28) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (12) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))) +
    (96) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))) +
    (336) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))) +
    (672) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) := by
  rw [expand000000022 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
  all_goals ring1

private theorem expand0000000001 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) =
    (1) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (9) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (36) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (84) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (126) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (126) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (84) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-2) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (-18) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-72) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-168) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-252) * z^5 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) := by
  rw [expand000000001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

private theorem expand0000000013 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))))) =
    (1) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (8) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (28) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (56) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (70) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (56) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (28) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-2) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (-16) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-56) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-112) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-140) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) := by
  rw [expand000000013 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

private theorem expand0000000012 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (8) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (28) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (56) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (70) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (56) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (28) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-2) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (-16) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-56) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-112) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-140) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))) +
    (48) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))) +
    (168) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))) +
    (336) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) +
    (-12) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))))) +
    (-96) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) := by
  rw [expand000000012 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

private theorem expand0000000011 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (8) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (28) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (56) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (70) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (56) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (28) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-4) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (-32) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-112) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-224) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-280) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (4) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) +
    (32) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))) +
    (112) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) := by
  rw [expand000000011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
  all_goals ring1

private theorem expand0000000112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))))))) =
    (1) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (7) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (21) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (35) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (35) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (21) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (7) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-4) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (-28) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-84) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-140) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-140) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (4) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) +
    (28) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))) +
    (84) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    (6) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))) +
    (42) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))) +
    (126) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))) +
    (210) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) +
    (-24) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))))) +
    (-168) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) := by
  rw [expand000000112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die11122 hi,die1123 hi]
  all_goals ring1

private theorem expand0000000111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (7) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (21) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (35) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (35) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (21) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (7) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-6) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (-42) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-126) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-210) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-210) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (12) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) +
    (84) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))) +
    (252) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    (-8) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  rw [expand000000111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand0000001111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))))) =
    (1) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (6) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (15) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (20) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (15) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (6) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (1) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-8) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (-48) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-120) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-160) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (-120) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (24) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) +
    (144) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))) +
    (360) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
    (-32) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  rw [expand000001111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand00000000003 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))))) =
    (1) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) +
    (10) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (45) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (120) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (210) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (252) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (210) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) := by
  rw [expand0000000003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

private theorem expand00000000002 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) +
    (10) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (45) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (120) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (210) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (252) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (210) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (6) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))))) +
    (60) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))))) +
    (270) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))))) +
    (720) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) := by
  rw [expand0000000002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
  all_goals ring1

private theorem expand00000000001 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))))) =
    (1) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) +
    (10) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (45) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (120) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (210) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (252) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (210) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (-2) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))))) +
    (-20) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))) +
    (-90) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (-240) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (-420) * z^6 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) := by
  rw [expand0000000001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

private theorem expand00000000012 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))))))) =
    (1) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) +
    (9) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (36) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (84) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (126) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (126) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (84) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (-2) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))))) +
    (-18) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))) +
    (-72) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (-168) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (-252) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (6) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))))) +
    (54) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))))) +
    (216) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))))) +
    (504) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) +
    (-12) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))))) +
    (-108) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) := by
  rw [expand0000000012 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

private theorem expand00000000011 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) +
    (9) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (36) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (84) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (126) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (126) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (84) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (-4) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))))) +
    (-36) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))) +
    (-144) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (-336) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (-504) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (4) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) +
    (36) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))))) +
    (144) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) := by
  rw [expand0000000011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
  all_goals ring1

private theorem expand00000000111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))))) =
    (1) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) +
    (8) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    (28) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    (56) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (70) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (56) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (28) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    (-6) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))))) +
    (-48) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))) +
    (-168) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (-336) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (-420) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    (12) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) +
    (96) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))))) +
    (336) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) +
    (-8) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) := by
  rw [expand0000000111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

private theorem expand000000000003 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))))) =
    (1) * z^15 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (11) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (55) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (165) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (330) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (462) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (462) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) := by
  rw [expand00000000003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

private theorem expand000000000002 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))))))) =
    (1) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (11) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (55) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (165) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (330) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (462) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (462) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (6) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))))) +
    (66) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))))) +
    (330) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))))) +
    (990) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) := by
  rw [expand00000000002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
  all_goals ring1

private theorem expand000000000001 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))))) =
    (1) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (11) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (55) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (165) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (330) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (462) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (462) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-2) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
    (-22) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))))) +
    (-110) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-330) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-660) * z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) := by
  rw [expand00000000001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

private theorem expand000000000012 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))))))) =
    (1) * z^15 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (10) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (45) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (120) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (210) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (252) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (210) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-2) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
    (-20) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))))) +
    (-90) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-240) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-420) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (6) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))))) +
    (60) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))))) +
    (270) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))))) +
    (720) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) +
    (-12) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))))))) +
    (-120) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
  rw [expand00000000012 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

private theorem expand000000000011 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))))) =
    (1) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (10) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (45) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (120) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (210) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (252) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (210) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-4) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
    (-40) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))))) +
    (-180) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-480) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-840) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (4) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))))) +
    (40) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    (180) * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
  rw [expand00000000011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
  all_goals ring1

private theorem expand000000000111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))))) =
    (1) * z^15 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (9) * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (36) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (84) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (126) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (126) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (84) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-6) * z^13 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
    (-54) * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))))) +
    (-216) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-504) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-756) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (12) * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))))) +
    (108) * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    (432) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) +
    (-8) * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  rw [expand00000000111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

theorem force10_1122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=72) (by decide) (by decide))
  have eq : (72:Form k) * (z^5 * T (pd 1 (pd 1 (pd 2 (pd 2 H))))) =
    ((18)*z^1) * (pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
    ((72)*z^0) * (pd 0 (pd 1 (pd 3 (pd 3 (T H))))) +
    ((20)*z^1) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-11)*z^3) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-48)*z^0) * (pd 1 (pd 1 (pd 2 (pd 3 (T H))))) +
    ((-36)*z^2) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-36)*z^3) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    ((8)*z^0) * (pd 1 (pd 2 (pd 2 (pd 2 (T H))))) +
    ((24)*z^2) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    ((18)*z^5) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) + z^10 * ((-29)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (-36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0033 α β hi ht,expand0133 α β hi ht,expand1113 α β hi ht,expand1111 α β hi ht,expand1123 α β hi ht,expand0113 α β hi ht,expand0013 α β hi ht,expand1222 α β hi ht,expand1112 α β hi ht,expand0011 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_0222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=48) (by decide) (by decide))
  have eq : (48:Form k) * (z^5 * T (pd 0 (pd 2 (pd 2 (pd 2 H))))) =
    ((8)*z^1) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-5)*z^3) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((-12)*z^0) * (pd 1 (pd 1 (pd 2 (pd 3 (T H))))) +
    ((2)*z^0) * (pd 1 (pd 2 (pd 2 (pd 2 (T H))))) +
    ((6)*z^2) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) + z^10 * ((1)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [expand1113 α β hi ht,expand1111 α β hi ht,expand1123 α β hi ht,expand1222 α β hi ht,expand1112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_1113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^5 * T (pd 1 (pd 1 (pd 1 (pd 3 H))))) =
    ((18)*z^1) * (pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
    ((-4)*z^1) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((-6)*z^4) * (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
    ((1)*z^3) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((6)*z^0) * (pd 1 (pd 1 (pd 2 (pd 3 (T H))))) +
    ((9)*z^0) * (pd 0 (pd 2 (pd 2 (pd 3 (T H))))) +
    ((-18)*z^2) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    ((-4)*z^0) * (pd 1 (pd 2 (pd 2 (pd 2 (T H))))) +
    ((6)*z^5) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) + z^10 * ((-8)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (-9)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0033 α β hi ht,expand1113 α β hi ht,expand0003 α β hi ht,expand1111 α β hi ht,expand1123 α β hi ht,expand0223 α β hi ht,expand0023 α β hi ht,expand1222 α β hi ht,expand0002 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_0123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=216) (by decide) (by decide))
  have eq : (216:Form k) * (z^5 * T (pd 0 (pd 1 (pd 2 (pd 3 H))))) =
    ((18)*z^0) * (pd 0 (pd 1 (pd 3 (pd 3 (T H))))) +
    ((-10)*z^1) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    ((1)*z^3) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    ((6)*z^0) * (pd 1 (pd 1 (pd 2 (pd 3 (T H))))) +
    ((9)*z^0) * (pd 0 (pd 2 (pd 2 (pd 3 (T H))))) +
    ((-4)*z^0) * (pd 1 (pd 2 (pd 2 (pd 2 (T H))))) +
    ((-18)*z^1) * (pd 0 (pd 1 (pd 2 (pd 3 (T H))))) +
    ((6)*z^2) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) + z^10 * ((-8)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    (-9)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0133 α β hi ht,expand1113 α β hi ht,expand1111 α β hi ht,expand1123 α β hi ht,expand0223 α β hi ht,expand1222 α β hi ht,expand0123 α β hi ht,expand1112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 3 (partial_local 3 h₀)))) _) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_111111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) =
    ((1)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((1)*z^6) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))) +
    ((-6)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-6)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((15)*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((15)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    ((-20)*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^10 * (0) := by
    rw [expand111111 α β hi ht,expand000000 α β hi ht,expand011111 α β hi ht,expand000001 α β hi ht,expand001111 α β hi ht,expand000011 α β hi ht,expand000111 α β hi ht]
    ring1
  rw [Nat.cast_one,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_011112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=20) (by decide) (by decide))
  have eq : (20:Form k) * (z^6 * T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) =
    ((-5)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
    ((4)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((-1)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((4)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-4)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((-5)*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((5)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) + z^10 * ((2)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (5)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) := by
    rw [expand000033 α β hi ht,expand000003 α β hi ht,expand111111 α β hi ht,expand011111 α β hi ht,expand000001 α β hi ht,expand001111 α β hi ht,expand000011 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_001122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=120) (by decide) (by decide))
  have eq : (120:Form k) * (z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) =
    ((15)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
    ((6)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((1)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-60)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((-20)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((-6)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((60)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((-6)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((30)*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((45)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    ((-60)*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^10 * ((-5)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (-14)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (-10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) := by
    rw [expand000033 α β hi ht,expand000003 α β hi ht,expand111111 α β hi ht,expand000013 α β hi ht,expand001113 α β hi ht,expand011111 α β hi ht,expand000113 α β hi ht,expand000001 α β hi ht,expand001111 α β hi ht,expand000011 α β hi ht,expand000111 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_000222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=160) (by decide) (by decide))
  have eq : (160:Form k) * (z^6 * T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) =
    ((-15)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
    ((-12)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((-1)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((90)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((60)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((12)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-120)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((12)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((-75)*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-75)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    ((120)*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^10 * ((4)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (15)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000033 α β hi ht,expand000003 α β hi ht,expand111111 α β hi ht,expand000013 α β hi ht,expand001113 α β hi ht,expand011111 α β hi ht,expand000113 α β hi ht,expand000001 α β hi ht,expand001111 α β hi ht,expand000011 α β hi ht,expand000111 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_001113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=120) (by decide) (by decide))
  have eq : (120:Form k) * (z^6 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) =
    ((-25)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
    ((-27)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((-1)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((150)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((80)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((16)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-210)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((15)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
    ((12)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((-90)*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-85)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    ((-10)*z^0) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))) +
    ((60)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))) +
    ((160)*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-5)*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
    ((-40)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) + z^10 * ((9)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (10)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000033 α β hi ht,expand000003 α β hi ht,expand111111 α β hi ht,expand000013 α β hi ht,expand001113 α β hi ht,expand011111 α β hi ht,expand000113 α β hi ht,expand000002 α β hi ht,expand000001 α β hi ht,expand001111 α β hi ht,expand000011 α β hi ht,expand000222 α β hi ht,expand000123 α β hi ht,expand000111 α β hi ht,expand011112 α β hi ht,expand000012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_000123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=720) (by decide) (by decide))
  have eq : (720:Form k) * (z^6 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) =
    ((-75)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H))))))) +
    ((-12)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    ((-1)*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((60)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
    ((150)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    ((60)*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((12)*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-180)*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    ((12)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    ((-75)*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-75)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    ((-20)*z^0) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H))))))) +
    ((60)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H))))))) +
    ((140)*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
    ((-60)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) + z^10 * ((4)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    (18)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    (15)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    (12)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000033 α β hi ht,expand000003 α β hi ht,expand111111 α β hi ht,expand000023 α β hi ht,expand000013 α β hi ht,expand001113 α β hi ht,expand011111 α β hi ht,expand000113 α β hi ht,expand000001 α β hi ht,expand001111 α β hi ht,expand000011 α β hi ht,expand000222 α β hi ht,expand000123 α β hi ht,expand000111 α β hi ht,expand000012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 (partial_local 3 h₀)))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 3 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_00111111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=14) (by decide) (by decide))
  have eq : (14:Form k) * (z^7 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) =
    ((-12)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((3)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((28)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
    ((-14)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) + z^10 * ((-5)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (-24)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (-42)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (-28)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) := by
    rw [expand00000003 α β hi ht,expand00000000 α β hi ht,expand00000023 α β hi ht,expand00000022 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_00011112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=140) (by decide) (by decide))
  have eq : (140:Form k) * (z^7 * T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) =
    ((26)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((7)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((-56)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
    ((-70)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((28)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
    ((140)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    ((-14)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((-140)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((70)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) + z^10 * ((9)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (42)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (70)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) := by
    rw [expand00000003 α β hi ht,expand00000000 α β hi ht,expand00000023 α β hi ht,expand00000001 α β hi ht,expand00000022 α β hi ht,expand00000011 α β hi ht,expand00011111 α β hi ht,expand00000111 α β hi ht,expand00001111 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_00001122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1680) (by decide) (by decide))
  have eq : (1680:Form k) * (z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) =
    ((-72)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((-39)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((224)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
    ((-56)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    ((320)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((-112)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
    ((-700)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    ((112)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((840)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((-490)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) + z^10 * ((-27)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (-136)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (-252)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (-168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (-32)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-112)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi ht,expand00000000 α β hi ht,expand00000023 α β hi ht,expand00000013 α β hi ht,expand00000001 α β hi ht,expand00000022 α β hi ht,expand00000011 α β hi ht,expand00011111 α β hi ht,expand00000111 α β hi ht,expand00001111 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_00000222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=112) (by decide) (by decide))
  have eq : (112:Form k) * (z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) =
    ((18)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((5)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((-56)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    ((-50)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((42)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
    ((140)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    ((-14)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((-154)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((70)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) + z^10 * ((-1)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (2)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (14)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
    (12)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (28)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi ht,expand00000000 α β hi ht,expand00000013 α β hi ht,expand00000001 α β hi ht,expand00000113 α β hi ht,expand00000011 α β hi ht,expand00011111 α β hi ht,expand00000111 α β hi ht,expand00001111 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_00001113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=210) (by decide) (by decide))
  have eq : (210:Form k) * (z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) =
    ((-3)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((2)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((21)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
    ((-28)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    ((15)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
    ((-25)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((21)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
    ((-28)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
    ((70)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    ((-7)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((-70)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((35)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((21)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))))) +
    ((-21)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))))) + z^10 * ((-3)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (-9)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (-7)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (-6)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
    (6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi ht,expand00000000 α β hi ht,expand00000023 α β hi ht,expand00000013 α β hi ht,expand00000002 α β hi ht,expand00000001 α β hi ht,expand00000113 α β hi ht,expand00000022 α β hi ht,expand00000011 α β hi ht,expand00011111 α β hi ht,expand00000111 α β hi ht,expand00001111 α β hi ht,expand00000122 α β hi ht,expand00000112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_00000123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  have eq : (504:Form k) * (z^7 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) =
    ((-12)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    ((-2)*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
    ((-28)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))))) +
    ((70)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    ((25)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
    ((-42)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
    ((35)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
    ((-70)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
    ((7)*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((70)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((-35)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    ((-42)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))) +
    ((-21)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))))) +
    ((42)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))))) + z^10 * ((3)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
    (9)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
    (7)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
    (-6)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    (-14)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi ht,expand00000000 α β hi ht,expand00000023 α β hi ht,expand00000013 α β hi ht,expand00000001 α β hi ht,expand00000113 α β hi ht,expand00000022 α β hi ht,expand00000011 α β hi ht,expand00011111 α β hi ht,expand00000111 α β hi ht,expand00001111 α β hi ht,expand00000012 α β hi ht,expand00000122 α β hi ht,expand00000112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_0000111111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=42) (by decide) (by decide))
  have eq : (42:Form k) * (z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) =
    ((-2)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((1)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) + z^10 * ((1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (27)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (48)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) := by
    rw [expand0000000003 α β hi ht,expand0000000000 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_0000011112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=252) (by decide) (by decide))
  have eq : (252:Form k) * (z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) =
    ((-2)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((2)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) +
    ((9)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))))) +
    ((-6)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) + z^10 * ((-3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (-20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (-54)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (-72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (72)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi ht,expand0000000000 α β hi ht,expand0000000013 α β hi ht,expand0000000001 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_0000001122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
  have eq : (1008:Form k) * (z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) =
    ((30)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((19)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) +
    ((-54)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))))) +
    ((-130)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) +
    ((252)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) +
    ((-168)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))) +
    ((42)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))))) + z^10 * ((9)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (50)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (99)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-32)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (-180)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-288)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi ht,expand0000000000 α β hi ht,expand0000000013 α β hi ht,expand0000000001 α β hi ht,expand0000000011 α β hi ht,expand0000000111 α β hi ht,expand0000001111 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_0000000222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=192) (by decide) (by decide))
  have eq : (192:Form k) * (z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) =
    ((-12)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((-17)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) +
    ((18)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))))) +
    ((100)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) +
    ((-189)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) +
    ((144)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))) +
    ((-42)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))))) + z^10 * ((-2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (-10)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (-9)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (8)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (144)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
    (36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi ht,expand0000000000 α β hi ht,expand0000000013 α β hi ht,expand0000000001 α β hi ht,expand0000000011 α β hi ht,expand0000000111 α β hi ht,expand0000001111 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_0000001113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
  have eq : (1008:Form k) * (z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) =
    ((-6)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((-2)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) +
    ((14)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))))) +
    ((-9)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))))) + z^10 * ((3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (54)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))) +
    (108)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))))) := by
    rw [expand0000000003 α β hi ht,expand0000000000 α β hi ht,expand0000000002 α β hi ht,expand0000000022 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_0000000123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1728) (by decide) (by decide))
  have eq : (1728:Form k) * (z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) =
    ((-20)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))) +
    ((9)*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) +
    ((36)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))))) +
    ((42)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))))) +
    ((-70)*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) +
    ((18)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))))) +
    ((189)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) +
    ((-168)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))) +
    ((42)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))))) +
    ((-144)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))))) +
    ((72)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))))))) + z^10 * ((-6)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
    (-30)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
    (-63)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
    (-72)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (-42)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    (16)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    (36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
    (-36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))) +
    (-108)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))) +
    (-36)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi ht,expand0000000000 α β hi ht,expand0000000013 α β hi ht,expand0000000002 α β hi ht,expand0000000001 α β hi ht,expand0000000022 α β hi ht,expand0000000011 α β hi ht,expand0000000111 α β hi ht,expand0000001111 α β hi ht,expand0000000012 α β hi ht,expand0000000112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_000000111111 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=462) (by decide) (by decide))
  have eq : (462:Form k) * (z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) =
    ((1)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))))) + z^10 * ((-1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (-11)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (-55)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (-165)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-330)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-462)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) := by
    rw [expand000000000003 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))))) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_000000011112 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=660) (by decide) (by decide))
  have eq : (660:Form k) * (z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) =
    ((1)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))))) +
    ((-1)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))))) + z^10 * ((-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
    (-22)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))))) +
    (-110)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-330)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) := by
    rw [expand000000000003 α β hi ht,expand000000000001 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_000000001122 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=1980) (by decide) (by decide))
  have eq : (1980:Form k) * (z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) =
    ((9)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))))) +
    ((-14)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))))) +
    ((11)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))))) + z^10 * ((-6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (-55)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (-220)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (-495)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-660)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-462)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (16)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
    (132)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))))) +
    (440)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (660)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-44)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))))) +
    (-440)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))))))) := by
    rw [expand000000000003 α β hi ht,expand000000000001 α β hi ht,expand000000000011 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_000000000222 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=440) (by decide) (by decide))
  have eq : (440:Form k) * (z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))) =
    ((55)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))))) +
    ((-105)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))))) +
    ((132)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))))) +
    ((-55)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))))))) + z^10 * ((-27)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (-275)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (-1210)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (-2970)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-4290)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-3234)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (-12)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
    (330)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (990)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (132)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))))) +
    (660)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))))))) := by
    rw [expand000000000003 α β hi ht,expand000000000001 α β hi ht,expand000000000011 α β hi ht,expand000000000111 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_000000001113 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=990) (by decide) (by decide))
  have eq : (990:Form k) * (z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))) =
    ((-1)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))))) +
    ((1)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))))))) + z^10 * ((-6)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))))) +
    (-66)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))))) +
    (-330)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))))))) := by
    rw [expand000000000003 α β hi ht,expand000000000002 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

theorem force10_000000000123 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=1320) (by decide) (by decide))
  have eq : (1320:Form k) * (z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))) =
    ((-10)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))))) +
    ((8)*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))))))) +
    ((7)*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))))) +
    ((-11)*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))))))) + z^10 * ((6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))))) +
    (55)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))))) +
    (220)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))))) +
    (495)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (660)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (462)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) +
    (18)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))))) +
    (132)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))))) +
    (330)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))))) +
    (-8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))))) +
    (-66)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))))) +
    (-220)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-330)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) +
    (-132)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))))))) := by
    rw [expand000000000003 α β hi ht,expand000000000002 α β hi ht,expand000000000001 α β hi ht,expand000000000012 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))))))) _)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 10)) _)

end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem plusBudget10 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hpv : summit H%2=0) (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤12 → x.degree%2=0 →
      ∀ i, lineX (pin i)^(min (μ i) 10-(10-(14-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1834996 ≤ (∑ i,(10-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans (show H.totalDegree≤16 by omega))
  have hcost := cut_cost hn d
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  have hvd : v.degree≤13 := (le_totalDegree hv).trans hb
  have hl : v.degree≤12 := by omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (14-v.degree)/2
  let val := fun i => min (μ i) 10-(10-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' hl hpv i)) y)
  have hv : R*262144 ≤ (∑ i,(10-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  interval_cases v.degree <;> omega
theorem plusReserve10 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hpv : summit H%2=0) (hd : 131071≤d) :
    1834996 ≤ (∑ i,(10-μ i)) + altitude d H := by
  apply plusBudget10 hi hc hp hu ht hb hpv hd
  intro x hx h₃ hn he i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn he ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤9 := by omega
    interval_cases x 0
    · omega
    · exact force10_0222 _ _ hu.le hz hh
    · omega
    · exact force10_000222 _ _ hu.le hz hh
    · omega
    · exact force10_00000222 _ _ hu.le hz hh
    · omega
    · exact force10_0000000222 _ _ hu.le hz hh
    · omega
    · exact force10_000000000222 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤9 := by omega
    interval_cases x 0
    · omega
    · exact force10_0123 _ _ hu.le hz hh
    · omega
    · exact force10_000123 _ _ hu.le hz hh
    · omega
    · exact force10_00000123 _ _ hu.le hz hh
    · omega
    · exact force10_0000000123 _ _ hu.le hz hh
    · omega
    · exact force10_000000000123 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact force10_1122 _ _ hu.le hz hh
    · omega
    · exact force10_001122 _ _ hu.le hz hh
    · omega
    · exact force10_00001122 _ _ hu.le hz hh
    · omega
    · exact force10_0000001122 _ _ hu.le hz hh
    · omega
    · exact force10_000000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact force10_1113 _ _ hu.le hz hh
    · omega
    · exact force10_001113 _ _ hu.le hz hh
    · omega
    · exact force10_00001113 _ _ hu.le hz hh
    · omega
    · exact force10_0000001113 _ _ hu.le hz hh
    · omega
    · exact force10_000000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · omega
    · exact force10_011112 _ _ hu.le hz hh
    · omega
    · exact force10_00011112 _ _ hu.le hz hh
    · omega
    · exact force10_0000011112 _ _ hu.le hz hh
    · omega
    · exact force10_000000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force10_111111 _ _ hu.le hz hh
    · omega
    · exact force10_00111111 _ _ hu.le hz hh
    · omega
    · exact force10_0000111111 _ _ hu.le hz hh
    · omega
    · exact force10_000000111111 _ _ hu.le hz hh
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
