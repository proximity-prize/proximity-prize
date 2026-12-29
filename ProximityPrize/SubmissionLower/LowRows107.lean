import ProximityPrize.SubmissionLower.LBudget
set_option Elab.async false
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
namespace LowRows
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
-- Digits read from left to right, outermost derivative first.
local notation "D0" x:max => pd 0 x
local notation "D1" x:max => pd 1 x
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D00" x:max => pd 0 (D0 x)
local notation "D01" x:max => pd 0 (D1 x)
local notation "D02" x:max => pd 0 (D2 x)
local notation "D03" x:max => pd 0 (D3 x)
local notation "D11" x:max => pd 1 (D1 x)
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D33" x:max => pd 3 (D3 x)
local notation "D000" x:max => pd 0 (D00 x)
local notation "D001" x:max => pd 0 (D01 x)
local notation "D002" x:max => pd 0 (D02 x)
local notation "D003" x:max => pd 0 (D03 x)
local notation "D011" x:max => pd 0 (D11 x)
local notation "D012" x:max => pd 0 (D12 x)
local notation "D013" x:max => pd 0 (D13 x)
local notation "D022" x:max => pd 0 (D22 x)
local notation "D023" x:max => pd 0 (D23 x)
local notation "D033" x:max => pd 0 (D33 x)
local notation "D111" x:max => pd 1 (D11 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D133" x:max => pd 1 (D33 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D223" x:max => pd 2 (D23 x)
local notation "D0000" x:max => pd 0 (D000 x)
local notation "D0001" x:max => pd 0 (D001 x)
local notation "D0002" x:max => pd 0 (D002 x)
local notation "D0003" x:max => pd 0 (D003 x)
local notation "D0011" x:max => pd 0 (D011 x)
local notation "D0012" x:max => pd 0 (D012 x)
local notation "D0013" x:max => pd 0 (D013 x)
local notation "D0022" x:max => pd 0 (D022 x)
local notation "D0023" x:max => pd 0 (D023 x)
local notation "D0033" x:max => pd 0 (D033 x)
local notation "D0111" x:max => pd 0 (D111 x)
local notation "D0112" x:max => pd 0 (D112 x)
local notation "D0113" x:max => pd 0 (D113 x)
local notation "D0122" x:max => pd 0 (D122 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0133" x:max => pd 0 (D133 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D0223" x:max => pd 0 (D223 x)
local notation "D1111" x:max => pd 1 (D111 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D1123" x:max => pd 1 (D123 x)
local notation "D1222" x:max => pd 1 (D222 x)
local notation "D00000" x:max => pd 0 (D0000 x)
local notation "D00001" x:max => pd 0 (D0001 x)
local notation "D00002" x:max => pd 0 (D0002 x)
local notation "D00003" x:max => pd 0 (D0003 x)
local notation "D00011" x:max => pd 0 (D0011 x)
local notation "D00012" x:max => pd 0 (D0012 x)
local notation "D00013" x:max => pd 0 (D0013 x)
local notation "D00022" x:max => pd 0 (D0022 x)
local notation "D00023" x:max => pd 0 (D0023 x)
local notation "D00033" x:max => pd 0 (D0033 x)
local notation "D00111" x:max => pd 0 (D0111 x)
local notation "D00112" x:max => pd 0 (D0112 x)
local notation "D00113" x:max => pd 0 (D0113 x)
local notation "D00122" x:max => pd 0 (D0122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01111" x:max => pd 0 (D1111 x)
local notation "D01112" x:max => pd 0 (D1112 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11111" x:max => pd 1 (D1111 x)
local notation "D11112" x:max => pd 1 (D1112 x)
local notation "P0" x:max => partial_local 0 x
local notation "P1" x:max => partial_local 1 x
local notation "P2" x:max => partial_local 2 x
local notation "P3" x:max => partial_local 3 x
local notation "P00" x:max => partial_local 0 (P0 x)
local notation "P01" x:max => partial_local 0 (P1 x)
local notation "P02" x:max => partial_local 0 (P2 x)
local notation "P03" x:max => partial_local 0 (P3 x)
local notation "P11" x:max => partial_local 1 (P1 x)
local notation "P12" x:max => partial_local 1 (P2 x)
local notation "P13" x:max => partial_local 1 (P3 x)
local notation "P22" x:max => partial_local 2 (P2 x)
local notation "P23" x:max => partial_local 2 (P3 x)
local notation "P33" x:max => partial_local 3 (P3 x)
local notation "P000" x:max => partial_local 0 (P00 x)
local notation "P001" x:max => partial_local 0 (P01 x)
local notation "P002" x:max => partial_local 0 (P02 x)
local notation "P003" x:max => partial_local 0 (P03 x)
local notation "P011" x:max => partial_local 0 (P11 x)
local notation "P012" x:max => partial_local 0 (P12 x)
local notation "P013" x:max => partial_local 0 (P13 x)
local notation "P022" x:max => partial_local 0 (P22 x)
local notation "P023" x:max => partial_local 0 (P23 x)
local notation "P033" x:max => partial_local 0 (P33 x)
local notation "P111" x:max => partial_local 1 (P11 x)
local notation "P112" x:max => partial_local 1 (P12 x)
local notation "P113" x:max => partial_local 1 (P13 x)
local notation "P122" x:max => partial_local 1 (P22 x)
local notation "P123" x:max => partial_local 1 (P23 x)
local notation "P133" x:max => partial_local 1 (P33 x)
local notation "P222" x:max => partial_local 2 (P22 x)
local notation "P223" x:max => partial_local 2 (P23 x)
local notation "P0000" x:max => partial_local 0 (P000 x)
local notation "P0001" x:max => partial_local 0 (P001 x)
local notation "P0002" x:max => partial_local 0 (P002 x)
local notation "P0003" x:max => partial_local 0 (P003 x)
local notation "P0011" x:max => partial_local 0 (P011 x)
local notation "P0012" x:max => partial_local 0 (P012 x)
local notation "P0013" x:max => partial_local 0 (P013 x)
local notation "P0022" x:max => partial_local 0 (P022 x)
local notation "P0023" x:max => partial_local 0 (P023 x)
local notation "P0033" x:max => partial_local 0 (P033 x)
local notation "P0111" x:max => partial_local 0 (P111 x)
local notation "P0112" x:max => partial_local 0 (P112 x)
local notation "P0113" x:max => partial_local 0 (P113 x)
local notation "P0122" x:max => partial_local 0 (P122 x)
local notation "P0123" x:max => partial_local 0 (P123 x)
local notation "P0133" x:max => partial_local 0 (P133 x)
local notation "P0222" x:max => partial_local 0 (P222 x)
local notation "P0223" x:max => partial_local 0 (P223 x)
local notation "P1111" x:max => partial_local 1 (P111 x)
local notation "P1112" x:max => partial_local 1 (P112 x)
local notation "P1113" x:max => partial_local 1 (P113 x)
local notation "P1122" x:max => partial_local 1 (P122 x)
local notation "P1123" x:max => partial_local 1 (P123 x)
local notation "P1222" x:max => partial_local 1 (P222 x)
local notation "P00000" x:max => partial_local 0 (P0000 x)
local notation "P00001" x:max => partial_local 0 (P0001 x)
local notation "P00002" x:max => partial_local 0 (P0002 x)
local notation "P00003" x:max => partial_local 0 (P0003 x)
local notation "P00011" x:max => partial_local 0 (P0011 x)
local notation "P00012" x:max => partial_local 0 (P0012 x)
local notation "P00013" x:max => partial_local 0 (P0013 x)
local notation "P00022" x:max => partial_local 0 (P0022 x)
local notation "P00023" x:max => partial_local 0 (P0023 x)
local notation "P00033" x:max => partial_local 0 (P0033 x)
local notation "P00111" x:max => partial_local 0 (P0111 x)
local notation "P00112" x:max => partial_local 0 (P0112 x)
local notation "P00113" x:max => partial_local 0 (P0113 x)
local notation "P00122" x:max => partial_local 0 (P0122 x)
local notation "P00123" x:max => partial_local 0 (P0123 x)
local notation "P00222" x:max => partial_local 0 (P0222 x)
local notation "P01111" x:max => partial_local 0 (P1111 x)
local notation "P01112" x:max => partial_local 0 (P1112 x)
local notation "P01113" x:max => partial_local 0 (P1113 x)
local notation "P11111" x:max => partial_local 1 (P1111 x)
local notation "P11112" x:max => partial_local 1 (P1112 x)
local infixl:55 " <+|> " => dvd_add
local notation "Rr" h:max => dvd_mul_of_dvd_right h _
local notation "Ll" n:max => dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m n)) _

private theorem ex3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D3 (T H)) =
    (1)*z^4*T (D0 H) := by
  simp only [jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D2 (T H)) =
    (1)*z^3*T (D0 H) + (6)*T (D3 H) := by
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D1 (T H)) =
    (1)*z^2*T (D0 H) + (-2)*T (D2 H) := by
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex03 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D03 (T H)) =
    (1)*z^5*T (D00 H) + (1)*z^4*T (D01 H) := by
  rw [ex3 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex33 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D33 (T H)) =
    (1)*z^8*T (D00 H) := by
  rw [ex3 α β hi ht]
  simp only [jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex02 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D02 (T H)) =
    (1)*z^4*T (D00 H) + (1)*z^3*T (D01 H) +
    (6)*z^1*T (D03 H) + (6)*T (D13 H) := by
  rw [ex2 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex23 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D23 (T H)) =
    (1)*z^7*T (D00 H) + (6)*z^4*T (D03 H) := by
  rw [ex3 α β hi ht]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex22 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D22 (T H)) =
    (1)*z^6*T (D00 H) + (12)*z^3*T (D03 H) := by
  rw [ex2 α β hi ht]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
  all_goals ring1

private theorem ex01 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D01 (T H)) =
    (1)*z^3*T (D00 H) + (1)*z^2*T (D01 H) +
    (-2)*z^1*T (D02 H) + (-2)*T (D12 H) := by
  rw [ex1 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex13 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D13 (T H)) =
    (1)*z^6*T (D00 H) + (-2)*z^4*T (D02 H) := by
  rw [ex3 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex12 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D12 (T H)) =
    (1)*z^5*T (D00 H) + (-2)*z^3*T (D02 H) +
    (6)*z^2*T (D03 H) + (-12)*T (D23 H) := by
  rw [ex2 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex11 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D11 (T H)) =
    (1)*z^4*T (D00 H) + (-4)*z^2*T (D02 H) +
    (4)*T (D22 H) := by
  rw [ex1 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex003 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D003 (T H)) =
    (1)*z^6*T (D000 H) + (2)*z^5*T (D001 H) +
    (1)*z^4*T (D011 H) := by
  rw [ex03 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex033 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D033 (T H)) =
    (1)*z^9*T (D000 H) + (1)*z^8*T (D001 H) := by
  rw [ex33 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex002 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D002 (T H)) =
    (1)*z^5*T (D000 H) + (2)*z^4*T (D001 H) +
    (1)*z^3*T (D011 H) + (6)*z^2*T (D003 H) +
    (12)*z^1*T (D013 H) + (6)*T (D113 H) := by
  rw [ex02 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex023 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D023 (T H)) =
    (1)*z^8*T (D000 H) + (1)*z^7*T (D001 H) +
    (6)*z^5*T (D003 H) + (6)*z^4*T (D013 H) := by
  rw [ex23 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex223 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D223 (T H)) =
    (1)*z^10*T (D000 H) + (12)*z^7*T (D003 H) := by
  rw [ex23 α β hi ht]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
  all_goals ring1

private theorem ex222 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D222 (T H)) =
    (1)*z^9*T (D000 H) + (18)*z^6*T (D003 H) := by
  rw [ex22 α β hi ht]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
  all_goals ring1

private theorem ex001 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D001 (T H)) =
    (1)*z^4*T (D000 H) + (2)*z^3*T (D001 H) +
    (1)*z^2*T (D011 H) + (-2)*z^2*T (D002 H) +
    (-4)*z^1*T (D012 H) + (-2)*T (D112 H) := by
  rw [ex01 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex013 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D013 (T H)) =
    (1)*z^7*T (D000 H) + (1)*z^6*T (D001 H) +
    (-2)*z^5*T (D002 H) + (-2)*z^4*T (D012 H) := by
  rw [ex13 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex133 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D133 (T H)) =
    (1)*z^10*T (D000 H) + (-2)*z^8*T (D002 H) := by
  rw [ex33 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex012 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D012 (T H)) =
    (1)*z^6*T (D000 H) + (1)*z^5*T (D001 H) +
    (-2)*z^4*T (D002 H) + (-2)*z^3*T (D012 H) +
    (6)*z^3*T (D003 H) + (6)*z^2*T (D013 H) +
    (-12)*z^1*T (D023 H) + (-12)*T (D123 H) := by
  rw [ex12 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex123 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D123 (T H)) =
    (1)*z^9*T (D000 H) + (-2)*z^7*T (D002 H) +
    (6)*z^6*T (D003 H) + (-12)*z^4*T (D023 H) := by
  rw [ex23 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex122 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D122 (T H)) =
    (1)*z^8*T (D000 H) + (-2)*z^6*T (D002 H) +
    (12)*z^5*T (D003 H) + (-24)*z^3*T (D023 H) := by
  rw [ex22 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex011 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D011 (T H)) =
    (1)*z^5*T (D000 H) + (1)*z^4*T (D001 H) +
    (-4)*z^3*T (D002 H) + (-4)*z^2*T (D012 H) +
    (4)*z^1*T (D022 H) + (4)*T (D122 H) := by
  rw [ex11 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex113 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D113 (T H)) =
    (1)*z^8*T (D000 H) + (-4)*z^6*T (D002 H) +
    (4)*z^4*T (D022 H) := by
  rw [ex13 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex112 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D112 (T H)) =
    (1)*z^7*T (D000 H) + (-4)*z^5*T (D002 H) +
    (4)*z^3*T (D022 H) + (6)*z^4*T (D003 H) +
    (-24)*z^2*T (D023 H) := by
  rw [ex12 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
  all_goals ring1

private theorem ex111 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D111 (T H)) =
    (1)*z^6*T (D000 H) + (-6)*z^4*T (D002 H) +
    (12)*z^2*T (D022 H) + (-8)*T (D222 H) := by
  rw [ex11 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0003 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0003 (T H)) =
    (1)*z^7*T (D0000 H) + (3)*z^6*T (D0001 H) +
    (3)*z^5*T (D0011 H) + (1)*z^4*T (D0111 H) := by
  rw [ex003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0033 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0033 (T H)) =
    (1)*z^10*T (D0000 H) + (2)*z^9*T (D0001 H) +
    (1)*z^8*T (D0011 H) := by
  rw [ex033 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0002 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0002 (T H)) =
    (1)*z^6*T (D0000 H) + (3)*z^5*T (D0001 H) +
    (3)*z^4*T (D0011 H) + (1)*z^3*T (D0111 H) +
    (6)*z^3*T (D0003 H) + (18)*z^2*T (D0013 H) +
    (18)*z^1*T (D0113 H) + (6)*T (D1113 H) := by
  rw [ex002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0023 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0023 (T H)) =
    (1)*z^9*T (D0000 H) + (2)*z^8*T (D0001 H) +
    (1)*z^7*T (D0011 H) + (6)*z^6*T (D0003 H) +
    (12)*z^5*T (D0013 H) + (6)*z^4*T (D0113 H) := by
  rw [ex023 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0222 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0222 (T H)) =
    (1)*z^10*T (D0000 H) + (1)*z^9*T (D0001 H) +
    (18)*z^7*T (D0003 H) + (18)*z^6*T (D0013 H) := by
  rw [ex222 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0001 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0001 (T H)) =
    (1)*z^5*T (D0000 H) + (3)*z^4*T (D0001 H) +
    (3)*z^3*T (D0011 H) + (1)*z^2*T (D0111 H) +
    (-2)*z^3*T (D0002 H) + (-6)*z^2*T (D0012 H) +
    (-6)*z^1*T (D0112 H) + (-2)*T (D1112 H) := by
  rw [ex001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0013 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0013 (T H)) =
    (1)*z^8*T (D0000 H) + (2)*z^7*T (D0001 H) +
    (1)*z^6*T (D0011 H) + (-2)*z^6*T (D0002 H) +
    (-4)*z^5*T (D0012 H) + (-2)*z^4*T (D0112 H) := by
  rw [ex013 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0123 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0123 (T H)) =
    (1)*z^10*T (D0000 H) + (1)*z^9*T (D0001 H) +
    (-2)*z^8*T (D0002 H) + (-2)*z^7*T (D0012 H) +
    (6)*z^7*T (D0003 H) + (6)*z^6*T (D0013 H) +
    (-12)*z^5*T (D0023 H) + (-12)*z^4*T (D0123 H) := by
  rw [ex123 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0122 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0122 (T H)) =
    (1)*z^9*T (D0000 H) + (1)*z^8*T (D0001 H) +
    (-2)*z^7*T (D0002 H) + (-2)*z^6*T (D0012 H) +
    (12)*z^6*T (D0003 H) + (12)*z^5*T (D0013 H) +
    (-24)*z^4*T (D0023 H) + (-24)*z^3*T (D0123 H) := by
  rw [ex122 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0011 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0011 (T H)) =
    (1)*z^6*T (D0000 H) + (2)*z^5*T (D0001 H) +
    (1)*z^4*T (D0011 H) + (-4)*z^4*T (D0002 H) +
    (-8)*z^3*T (D0012 H) + (-4)*z^2*T (D0112 H) +
    (4)*z^2*T (D0022 H) + (8)*z^1*T (D0122 H) +
    (4)*T (D1122 H) := by
  rw [ex011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0113 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0113 (T H)) =
    (1)*z^9*T (D0000 H) + (1)*z^8*T (D0001 H) +
    (-4)*z^7*T (D0002 H) + (-4)*z^6*T (D0012 H) +
    (4)*z^5*T (D0022 H) + (4)*z^4*T (D0122 H) := by
  rw [ex113 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0112 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0112 (T H)) =
    (1)*z^8*T (D0000 H) + (1)*z^7*T (D0001 H) +
    (-4)*z^6*T (D0002 H) + (-4)*z^5*T (D0012 H) +
    (4)*z^4*T (D0022 H) + (4)*z^3*T (D0122 H) +
    (6)*z^5*T (D0003 H) + (6)*z^4*T (D0013 H) +
    (-24)*z^3*T (D0023 H) + (-24)*z^2*T (D0123 H) := by
  rw [ex112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex0111 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D0111 (T H)) =
    (1)*z^7*T (D0000 H) + (1)*z^6*T (D0001 H) +
    (-6)*z^5*T (D0002 H) + (-6)*z^4*T (D0012 H) +
    (12)*z^3*T (D0022 H) + (12)*z^2*T (D0122 H) +
    (-8)*z^1*T (D0222 H) := by
  rw [ex111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem ex1113 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D1113 (T H)) =
    (1)*z^10*T (D0000 H) + (-6)*z^8*T (D0002 H) +
    (12)*z^6*T (D0022 H) + (-8)*z^4*T (D0222 H) := by
  rw [ex113 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex1112 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D1112 (T H)) =
    (1)*z^9*T (D0000 H) + (-6)*z^7*T (D0002 H) +
    (12)*z^5*T (D0022 H) + (-8)*z^3*T (D0222 H) +
    (6)*z^6*T (D0003 H) + (-36)*z^4*T (D0023 H) := by
  rw [ex112 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
  all_goals ring1

private theorem ex1111 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D1111 (T H)) =
    (1)*z^8*T (D0000 H) + (-8)*z^6*T (D0002 H) +
    (24)*z^4*T (D0022 H) + (-32)*z^2*T (D0222 H) := by
  rw [ex111 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
  all_goals ring1

private theorem ex00003 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00003 (T H)) =
    (1)*z^8*T (D00000 H) + (4)*z^7*T (D00001 H) +
    (6)*z^6*T (D00011 H) + (4)*z^5*T (D00111 H) +
    (1)*z^4*T (D01111 H) := by
  rw [ex0003 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex00033 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00033 (T H)) =
    (1)*z^11*T (D00000 H) + (3)*z^10*T (D00001 H) +
    (3)*z^9*T (D00011 H) + (1)*z^8*T (D00111 H) := by
  rw [ex0033 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex00002 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00002 (T H)) =
    (1)*z^7*T (D00000 H) + (4)*z^6*T (D00001 H) +
    (6)*z^5*T (D00011 H) + (4)*z^4*T (D00111 H) +
    (1)*z^3*T (D01111 H) + (6)*z^4*T (D00003 H) +
    (24)*z^3*T (D00013 H) + (36)*z^2*T (D00113 H) +
    (24)*z^1*T (D01113 H) := by
  rw [ex0002 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

private theorem ex00023 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00023 (T H)) =
    (1)*z^10*T (D00000 H) + (3)*z^9*T (D00001 H) +
    (3)*z^8*T (D00011 H) + (1)*z^7*T (D00111 H) +
    (6)*z^7*T (D00003 H) + (18)*z^6*T (D00013 H) +
    (18)*z^5*T (D00113 H) + (6)*z^4*T (D01113 H) := by
  rw [ex0023 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex00222 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00222 (T H)) =
    (1)*z^11*T (D00000 H) + (2)*z^10*T (D00001 H) +
    (1)*z^9*T (D00011 H) + (18)*z^8*T (D00003 H) +
    (36)*z^7*T (D00013 H) + (18)*z^6*T (D00113 H) := by
  rw [ex0222 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex00001 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00001 (T H)) =
    (1)*z^6*T (D00000 H) + (4)*z^5*T (D00001 H) +
    (6)*z^4*T (D00011 H) + (4)*z^3*T (D00111 H) +
    (1)*z^2*T (D01111 H) + (-2)*z^4*T (D00002 H) +
    (-8)*z^3*T (D00012 H) + (-12)*z^2*T (D00112 H) +
    (-8)*z^1*T (D01112 H) + (-2)*T (D11112 H) := by
  rw [ex0001 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex00013 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00013 (T H)) =
    (1)*z^9*T (D00000 H) + (3)*z^8*T (D00001 H) +
    (3)*z^7*T (D00011 H) + (1)*z^6*T (D00111 H) +
    (-2)*z^7*T (D00002 H) + (-6)*z^6*T (D00012 H) +
    (-6)*z^5*T (D00112 H) + (-2)*z^4*T (D01112 H) := by
  rw [ex0013 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex00123 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00123 (T H)) =
    (1)*z^11*T (D00000 H) + (2)*z^10*T (D00001 H) +
    (1)*z^9*T (D00011 H) + (-2)*z^9*T (D00002 H) +
    (-4)*z^8*T (D00012 H) + (-2)*z^7*T (D00112 H) +
    (6)*z^8*T (D00003 H) + (12)*z^7*T (D00013 H) +
    (6)*z^6*T (D00113 H) + (-12)*z^6*T (D00023 H) +
    (-24)*z^5*T (D00123 H) := by
  rw [ex0123 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

private theorem ex00122 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00122 (T H)) =
    (1)*z^10*T (D00000 H) + (2)*z^9*T (D00001 H) +
    (1)*z^8*T (D00011 H) + (-2)*z^8*T (D00002 H) +
    (-4)*z^7*T (D00012 H) + (-2)*z^6*T (D00112 H) +
    (12)*z^7*T (D00003 H) + (24)*z^6*T (D00013 H) +
    (12)*z^5*T (D00113 H) + (-24)*z^5*T (D00023 H) +
    (-48)*z^4*T (D00123 H) := by
  rw [ex0122 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

private theorem ex00011 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00011 (T H)) =
    (1)*z^7*T (D00000 H) + (3)*z^6*T (D00001 H) +
    (3)*z^5*T (D00011 H) + (1)*z^4*T (D00111 H) +
    (-4)*z^5*T (D00002 H) + (-12)*z^4*T (D00012 H) +
    (-12)*z^3*T (D00112 H) + (-4)*z^2*T (D01112 H) +
    (4)*z^3*T (D00022 H) + (12)*z^2*T (D00122 H) +
    (12)*z^1*T (D01122 H) := by
  rw [ex0011 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
  all_goals ring1

private theorem ex00113 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00113 (T H)) =
    (1)*z^10*T (D00000 H) + (2)*z^9*T (D00001 H) +
    (1)*z^8*T (D00011 H) + (-4)*z^8*T (D00002 H) +
    (-8)*z^7*T (D00012 H) + (-4)*z^6*T (D00112 H) +
    (4)*z^6*T (D00022 H) + (8)*z^5*T (D00122 H) +
    (4)*z^4*T (D01122 H) := by
  rw [ex0113 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

private theorem ex00112 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00112 (T H)) =
    (1)*z^9*T (D00000 H) + (2)*z^8*T (D00001 H) +
    (1)*z^7*T (D00011 H) + (-4)*z^7*T (D00002 H) +
    (-8)*z^6*T (D00012 H) + (-4)*z^5*T (D00112 H) +
    (4)*z^5*T (D00022 H) + (8)*z^4*T (D00122 H) +
    (4)*z^3*T (D01122 H) + (6)*z^6*T (D00003 H) +
    (12)*z^5*T (D00013 H) + (6)*z^4*T (D00113 H) +
    (-24)*z^4*T (D00023 H) + (-48)*z^3*T (D00123 H) := by
  rw [ex0112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

private theorem ex00111 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D00111 (T H)) =
    (1)*z^8*T (D00000 H) + (2)*z^7*T (D00001 H) +
    (1)*z^6*T (D00011 H) + (-6)*z^6*T (D00002 H) +
    (-12)*z^5*T (D00012 H) + (-6)*z^4*T (D00112 H) +
    (12)*z^4*T (D00022 H) + (24)*z^3*T (D00122 H) +
    (12)*z^2*T (D01122 H) + (-8)*z^2*T (D00222 H) := by
  rw [ex0111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem ex01113 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D01113 (T H)) =
    (1)*z^11*T (D00000 H) + (1)*z^10*T (D00001 H) +
    (-6)*z^9*T (D00002 H) + (-6)*z^8*T (D00012 H) +
    (12)*z^7*T (D00022 H) + (12)*z^6*T (D00122 H) +
    (-8)*z^5*T (D00222 H) := by
  rw [ex1113 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem ex01112 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D01112 (T H)) =
    (1)*z^10*T (D00000 H) + (1)*z^9*T (D00001 H) +
    (-6)*z^8*T (D00002 H) + (-6)*z^7*T (D00012 H) +
    (12)*z^6*T (D00022 H) + (12)*z^5*T (D00122 H) +
    (-8)*z^4*T (D00222 H) + (6)*z^7*T (D00003 H) +
    (6)*z^6*T (D00013 H) + (-36)*z^5*T (D00023 H) +
    (-36)*z^4*T (D00123 H) := by
  rw [ex1112 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem ex01111 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D01111 (T H)) =
    (1)*z^9*T (D00000 H) + (1)*z^8*T (D00001 H) +
    (-8)*z^7*T (D00002 H) + (-8)*z^6*T (D00012 H) +
    (24)*z^5*T (D00022 H) + (24)*z^4*T (D00122 H) +
    (-32)*z^3*T (D00222 H) := by
  rw [ex1111 α β hi ht]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

private theorem ex11112 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D11112 (T H)) =
    (1)*z^11*T (D00000 H) + (-8)*z^9*T (D00002 H) +
    (24)*z^7*T (D00022 H) + (-32)*z^5*T (D00222 H) +
    (6)*z^8*T (D00003 H) + (-48)*z^6*T (D00023 H) := by
  rw [ex1112 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi,die223 hi]
  all_goals ring1

private theorem ex11111 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0) :
    (D11111 (T H)) =
    (1)*z^10*T (D00000 H) + (-10)*z^8*T (D00002 H) +
    (40)*z^6*T (D00022 H) + (-80)*z^4*T (D00222 H) := by
  rw [ex1111 α β hi ht]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
  all_goals ring1


theorem low10_222 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (D222 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k)*(z^4*T (D222 H)) =
    ((-1)*z^4)*(D111 (T H)) + ((3)*z^2)*(D113 (T H)) + ((-3)*z^0)*(D133 (T H)) + z^10*((1)*z^0*T (D000 H)) := by
    rw [ex111 α β hi ht,ex113 α β hi ht,ex133 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P111 h₀) <+|> Rr (P113 h₀) <+|> Rr (P133 h₀) <+|> Ll 10

theorem low10_123 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (D123 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k)*(z^4*T (D123 H)) =
    ((-2)*z^4)*(D012 (T H)) + ((2)*z^3)*(D013 (T H)) + ((2)*z^2)*(D023 (T H)) + ((-2)*z^1)*(D033 (T H)) + ((2)*z^1)*(D123 (T H)) + ((-2)*z^0)*(D133 (T H)) + ((-1)*z^0)*(D223 (T H)) + z^10*((1)*z^0*T (D000 H)) := by
    rw [ex012 α β hi ht,ex013 α β hi ht,ex023 α β hi ht,ex033 α β hi ht,ex123 α β hi ht,ex133 α β hi ht,ex223 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P012 h₀) <+|> Rr (P013 h₀) <+|> Rr (P023 h₀) <+|> Rr (P033 h₀) <+|> Rr (P123 h₀) <+|> Rr (P133 h₀) <+|> Rr (P223 h₀) <+|> Ll 10

theorem low10_11112 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D11112 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k)*(z^5*T (D11112 H)) =
    ((-5)*z^5)*(D00001 (T H)) + ((5)*z^3)*(D00003 (T H)) + ((10)*z^4)*(D00011 (T H)) + ((-10)*z^0)*(D00033 (T H)) + ((-10)*z^3)*(D00111 (T H)) + ((30)*z^2)*(D00112 (T H)) + ((-30)*z^1)*(D00113 (T H)) + ((-60)*z^1)*(D00122 (T H)) + ((60)*z^0)*(D00123 (T H)) + ((10)*z^0)*(D00222 (T H)) + ((5)*z^2)*(D01111 (T H)) + ((-1)*z^1)*(D11111 (T H)) + z^10*((-4)*z^1*T (D00000 H) + (-5)*z^0*T (D00001 H)) := by
    rw [ex00001 α β hi ht,ex00003 α β hi ht,ex00011 α β hi ht,ex00033 α β hi ht,ex00111 α β hi ht,ex00112 α β hi ht,ex00113 α β hi ht,ex00122 α β hi ht,ex00123 α β hi ht,ex00222 α β hi ht,ex01111 α β hi ht,ex11111 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00001 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P11111 h₀) <+|> Ll 10

theorem low10_01122 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D01122 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k)*(z^5*T (D01122 H)) =
    ((6)*z^4)*(D00011 (T H)) + ((-12)*z^2)*(D00013 (T H)) + ((6)*z^0)*(D00033 (T H)) + ((-8)*z^3)*(D00111 (T H)) + ((-12)*z^2)*(D00112 (T H)) + ((24)*z^1)*(D00113 (T H)) + ((24)*z^1)*(D00122 (T H)) + ((-24)*z^0)*(D00123 (T H)) + ((-4)*z^0)*(D00222 (T H)) + ((3)*z^2)*(D01111 (T H)) + ((-4)*z^0)*(D01113 (T H)) + z^10*((1)*z^1*T (D00000 H) + (1)*z^0*T (D00001 H)) := by
    rw [ex00011 α β hi ht,ex00013 α β hi ht,ex00033 α β hi ht,ex00111 α β hi ht,ex00112 α β hi ht,ex00113 α β hi ht,ex00122 α β hi ht,ex00123 α β hi ht,ex00222 α β hi ht,ex01111 α β hi ht,ex01113 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01113 h₀) <+|> Ll 10

theorem low10_00222 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D00222 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k)*(z^5*T (D00222 H)) =
    ((-1)*z^3)*(D00111 (T H)) + ((3)*z^2)*(D00112 (T H)) + ((-3)*z^1)*(D00122 (T H)) + ((1)*z^0)*(D00222 (T H)) := by
    rw [ex00111 α β hi ht,ex00112 α β hi ht,ex00122 α β hi ht,ex00222 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00222 h₀)

theorem low10_01113 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D01113 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=120) (by decide) (by decide))
  have eq : (120:Form k)*(z^5*T (D01113 H)) =
    ((5)*z^4)*(D00002 (T H)) + ((-5)*z^3)*(D00003 (T H)) + ((-30)*z^4)*(D00011 (T H)) + ((60)*z^2)*(D00013 (T H)) + ((-30)*z^0)*(D00033 (T H)) + ((60)*z^3)*(D00111 (T H)) + ((60)*z^2)*(D00112 (T H)) + ((-150)*z^1)*(D00113 (T H)) + ((-180)*z^1)*(D00122 (T H)) + ((180)*z^0)*(D00123 (T H)) + ((30)*z^0)*(D00222 (T H)) + ((-45)*z^2)*(D01111 (T H)) + ((40)*z^1)*(D01112 (T H)) + ((20)*z^0)*(D01113 (T H)) + ((12)*z^1)*(D11111 (T H)) + ((-15)*z^0)*(D11112 (T H)) + z^10*((-12)*z^1*T (D00000 H) + (-15)*z^0*T (D00001 H)) := by
    rw [ex00002 α β hi ht,ex00003 α β hi ht,ex00011 α β hi ht,ex00013 α β hi ht,ex00033 α β hi ht,ex00111 α β hi ht,ex00112 α β hi ht,ex00113 α β hi ht,ex00122 α β hi ht,ex00123 α β hi ht,ex00222 α β hi ht,ex01111 α β hi ht,ex01112 α β hi ht,ex01113 α β hi ht,ex11111 α β hi ht,ex11112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00002 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P11112 h₀) <+|> Ll 10

theorem low10_00123 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D00123 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=240) (by decide) (by decide))
  have eq : (240:Form k)*(z^5*T (D00123 H)) =
    ((-5)*z^4)*(D00002 (T H)) + ((5)*z^3)*(D00003 (T H)) + ((-10)*z^4)*(D00011 (T H)) + ((20)*z^2)*(D00013 (T H)) + ((20)*z^1)*(D00023 (T H)) + ((-30)*z^0)*(D00033 (T H)) + ((20)*z^3)*(D00111 (T H)) + ((20)*z^2)*(D00112 (T H)) + ((-50)*z^1)*(D00113 (T H)) + ((-80)*z^1)*(D00122 (T H)) + ((80)*z^0)*(D00123 (T H)) + ((10)*z^0)*(D00222 (T H)) + ((-15)*z^2)*(D01111 (T H)) + ((20)*z^1)*(D01112 (T H)) + ((4)*z^1)*(D11111 (T H)) + ((-5)*z^0)*(D11112 (T H)) + z^10*((-4)*z^1*T (D00000 H) + (-5)*z^0*T (D00001 H)) := by
    rw [ex00002 α β hi ht,ex00003 α β hi ht,ex00011 α β hi ht,ex00013 α β hi ht,ex00023 α β hi ht,ex00033 α β hi ht,ex00111 α β hi ht,ex00112 α β hi ht,ex00113 α β hi ht,ex00122 α β hi ht,ex00123 α β hi ht,ex00222 α β hi ht,ex01111 α β hi ht,ex01112 α β hi ht,ex11111 α β hi ht,ex11112 α β hi ht]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00002 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00023 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P11112 h₀) <+|> Ll 10

end LowRows
end Triple
end Aster71.Contact
end
end SlopeRows
