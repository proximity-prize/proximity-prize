import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.FibreGrants

import ProximityPrize.SubmissionLower.Slateord9_16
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
local notation "dvdRight" => dvd_mul_of_dvd_right
local notation "dvdLeft" => dvd_mul_of_dvd_left
local notation "dvdAdd" => dvd_add
local notation "divPart" => partial_local
local notation "powDvd" => pow_dvd_pow
local notation "natLiteral" => Nat.cast_ofNat
local notation "Pr7000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q))))))
local notation "Pr8000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q)))))))
local notation "Pr9000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q))))))))
local notation "Pr9100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))))))
local notation "Pr9001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))))
local notation "Pr8100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))))
local notation "Pr8200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))))
local notation "Pr8010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q))))))))
local notation "Pr8001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))))
local notation "Pr7100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))))
local notation "Pr7200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))))
local notation "Pr7300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))))
local notation "Pr7101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))))
local notation "Pr7010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q)))))))
local notation "Pr7001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))
local notation "Pr6100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))
local notation "Pr6200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))
local notation "Pr6300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))))
local notation "Pr6110" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 q)))))))
local notation "Pr6101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))))
local notation "Pr6020" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 q)))))))
local notation "Pr6001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))
local notation "Pr5200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))
local notation "Pr5300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr5210" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 q)))))))
local notation "Pr5101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))
local notation "Pr4400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr4201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))))
local notation "Pr3400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "P0002" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 q)))
local notation "P0003" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))
local notation "P0011" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))
local notation "Pr2500" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "P0013" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))
local notation "P0022" q:max => divPart 0 (divPart 0 (divPart 2 (divPart 2 q)))
local notation "P0023" q:max => divPart 0 (divPart 0 (divPart 2 (divPart 3 q)))
local notation "P0111" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))
local notation "P0113" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))
local notation "P0122" q:max => divPart 0 (divPart 1 (divPart 2 (divPart 2 q)))
local notation "P1111" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))
local notation "P1112" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 2 q)))
local notation "Dr7000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))
local notation "Dr8000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))
local notation "Dr9000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))
local notation "DrA000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))))
local notation "Dr9100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))))
local notation "Dr9010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))))
local notation "Dr9001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))))
local notation "Dr8100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))
local notation "Dr8200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))))
local notation "Dr8110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))))
local notation "Dr8101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))))
local notation "Dr8010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))
local notation "Dr8020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))))))
local notation "Dr8001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))))
local notation "Dr8002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q)))))))))
local notation "Dr7100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))
local notation "Dr7200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))
local notation "Dr7300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr7210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr7201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q)))))))))
local notation "Dr7110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))
local notation "Dr7111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))))))
local notation "Dr7101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))))
local notation "Dr7010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))
local notation "Dr7020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q))))))))
local notation "Dr7030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))
local notation "Dr7001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))
local notation "Dr7002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q))))))))
local notation "Dr6100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))
local notation "Dr6200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))
local notation "Dr6300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr6400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr6310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr6301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))))
local notation "Dr6210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr6220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))
local notation "Dr6110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))
local notation "Dr6111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))))))
local notation "Dr6101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))
local notation "Dr6010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))
local notation "Dr6020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))))
local notation "Dr6030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))
local notation "Dr6001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))
local notation "Dr6002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q)))))))
local notation "Dr5200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))
local notation "Dr5300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr5400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr5500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr5410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr5301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))))
local notation "Dr5210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr5220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr5110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))
local notation "Dr5111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))))
local notation "Dr5030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))
local notation "Dr4300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr4400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr4600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))
local notation "Dr4220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr4030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))
local notation "Dr3600" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr3410" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr2600" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "D0033" q:max => pd 0 (pd 0 (pd 3 (pd 3 q)))
local notation "D0123" q:max => pd 0 (pd 1 (pd 2 (pd 3 q)))
local notation "D0222" q:max => pd 0 (pd 2 (pd 2 (pd 2 q)))
local notation "D1113" q:max => pd 1 (pd 1 (pd 1 (pd 3 q)))
local notation "D1122" q:max => pd 1 (pd 1 (pd 2 (pd 2 q)))
local notation "D123" q:max => pd 1 (pd 2 (pd 3 q))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α

theorem wideSpareDrop0x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr4600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=84) (by decide) (by decide))
  have eq : (84:Form k) * (z^7 * T ((Dr4600 H))) =
    (1*z^0) * (Dr9001 (T H)) + z^8 * (-1*z^5*T (DrA000 H) +
    -9*z^4*T (Dr9100 H) +
    -36*z^3*T (Dr8200 H) +
    -84*z^2*T (Dr7300 H) +
    -126*z^1*T (Dr6400 H) +
    -126*z^0*T (Dr5500 H)) := by
    rw [expand0000000003 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdRight (Pr9001 h₀) _) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop1x0 (hi : Raw.index H≤6) (hz0 : ((Dr4600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=252) (by decide) (by decide))
  have eq : (252:Form k) * (z^7 * T ((Dr5410 H))) =
    (84*z^7) * T (iter 0 0 ((Dr4600 H))) +
    (-1*z^2) * (Dr9100 (T H)) + z^8 * (1*z^5*T (DrA000 H) +
    9*z^4*T (Dr9100 H) +
    36*z^3*T (Dr8200 H) +
    84*z^2*T (Dr7300 H) +
    126*z^1*T (Dr6400 H) +
    126*z^0*T (Dr5500 H) +
    -2*z^3*T (Dr9010 H) +
    -18*z^2*T (Dr8110 H) +
    -72*z^1*T (Dr7210 H) +
    -168*z^0*T (Dr6310 H)) := by
    rw [expand0000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr9100 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop2x0 (hi : Raw.index H≤6) (hz0 : ((Dr4600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=32) (by decide) (by decide))
  have eq : (32:Form k) * (z^7 * T ((Dr7030 H))) =
    (-224*z^7) * T (iter 0 0 ((Dr4600 H))) +
    (1680*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (9*z^1) * (Dr8200 (T H)) +
    (-4*z^0) * (Dr7300 (T H)) + z^8 * (-5*z^5*T (DrA000 H) +
    -44*z^4*T (Dr9100 H) +
    -168*z^3*T (Dr8200 H) +
    -364*z^2*T (Dr7300 H) +
    -490*z^1*T (Dr6400 H) +
    -420*z^0*T (Dr5500 H) +
    12*z^3*T (Dr9010 H) +
    120*z^2*T (Dr8110 H) +
    504*z^1*T (Dr7210 H) +
    1176*z^0*T (Dr6310 H) +
    12*z^1*T (Dr8020 H) +
    48*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop3x0 (hi : Raw.index H≤6) (hz0 : ((Dr4600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr6301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  have eq : (504:Form k) * (z^7 * T ((Dr6301 H))) =
    (-84*z^7) * T (iter 0 0 ((Dr4600 H))) +
    (1*z^1) * (Dr9010 (T H)) + z^8 * (-1*z^5*T (DrA000 H) +
    -9*z^4*T (Dr9100 H) +
    -36*z^3*T (Dr8200 H) +
    -84*z^2*T (Dr7300 H) +
    -126*z^1*T (Dr6400 H) +
    -126*z^0*T (Dr5500 H) +
    -6*z^2*T (Dr9001 H) +
    -54*z^1*T (Dr8101 H) +
    -216*z^0*T (Dr7201 H)) := by
    rw [expand0000000002 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop4x0 (hi : Raw.index H≤6) (hz0 : ((Dr4600 H))=0) (hz1 : ((Dr5410 H))=0) (hz3 : ((Dr6301 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=96) (by decide) (by decide))
  have eq : (96:Form k) * (z^7 * T ((Dr7111 H))) =
    (28*z^7) * T (iter 0 0 ((Dr4600 H))) +
    (-140*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (336*z^7) * T (iter 0 0 ((Dr6301 H))) +
    (-1*z^0) * (Dr8110 (T H)) + z^8 * (1*z^5*T (DrA000 H) +
    8*z^4*T (Dr9100 H) +
    28*z^3*T (Dr8200 H) +
    56*z^2*T (Dr7300 H) +
    70*z^1*T (Dr6400 H) +
    56*z^0*T (Dr5500 H) +
    -2*z^3*T (Dr9010 H) +
    -16*z^2*T (Dr8110 H) +
    -56*z^1*T (Dr7210 H) +
    -112*z^0*T (Dr6310 H) +
    6*z^2*T (Dr9001 H) +
    48*z^1*T (Dr8101 H) +
    168*z^0*T (Dr7201 H) +
    -12*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))))) := by
    rw [expand0000000012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop5x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=420) (by decide) (by decide))
  have eq : (420:Form k) * (z^7 * T ((Dr4410 H))) =
    (-3*z^1) * (Dr8001 (T H)) +
    (4*z^4) * (Dr9000 (T H)) +
    (24*z^0) * (Dr7101 (T H)) +
    (-15*z^3) * (Dr8100 (T H)) + z^9 * (-10*z^4*T (Dr9000 H) +
    -60*z^3*T (Dr8100 H) +
    -144*z^2*T (Dr7200 H) +
    -168*z^1*T (Dr6300 H) +
    -84*z^0*T (Dr5400 H) +
    18*z^2*T (Dr8010 H) +
    96*z^1*T (Dr7110 H) +
    168*z^0*T (Dr6210 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr8001 h₀) _) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop5x1 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5410 H))) =
    (1*z^7) * T (iter 0 0 ((Dr5410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop6x0 (hi : Raw.index H≤6) (hz5 : ((Dr4410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
  have eq : (1008:Form k) * (z^7 * T ((Dr5220 H))) =
    (3360*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (60*z^1) * (Dr8001 (T H)) +
    (-17*z^4) * (Dr9000 (T H)) +
    (-264*z^0) * (Dr7101 (T H)) +
    (252*z^2) * (Dr7200 (T H)) +
    (-168*z^1) * (Dr6300 (T H)) +
    (42*z^0) * (Dr5400 (T H)) + z^9 * (95*z^4*T (Dr9000 H) +
    555*z^3*T (Dr8100 H) +
    1284*z^2*T (Dr7200 H) +
    1428*z^1*T (Dr6300 H) +
    672*z^0*T (Dr5400 H) +
    -192*z^2*T (Dr8010 H) +
    -1008*z^1*T (Dr7110 H) +
    -1680*z^0*T (Dr6210 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop6x1 (hi : Raw.index H≤6) (hz0 : ((Dr4600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=336) (by decide) (by decide))
  have eq : (336:Form k) * (z^7 * T ((Dr6220 H))) =
    (140*z^7) * T (iter 0 0 ((Dr4600 H))) +
    (-336*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (-64*z^7) * T (iter 0 0 ((Dr7030 H))) +
    (10*z^0) * (Dr9001 (T H)) +
    (-18*z^2) * (Dr9100 (T H)) +
    (21*z^1) * (Dr8200 (T H)) +
    (-8*z^0) * (Dr7300 (T H)) + z^9 * (-5*z^4*T (DrA000 H) +
    -40*z^3*T (Dr9100 H) +
    -132*z^2*T (Dr8200 H) +
    -224*z^1*T (Dr7300 H) +
    -182*z^0*T (Dr6400 H) +
    12*z^1*T (Dr8110 H) +
    48*z^0*T (Dr7210 H) +
    12*z^0*T (Dr8020 H)) := by
    rw [expand0000000003 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (Pr9100 h₀) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop7x0 (hi : Raw.index H≤6) (hz5 : ((Dr4410 H))=0) (hz6 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5301 H) + (Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=2016) (by decide) (by decide))
  have eq : (2016:Form k) * (z^7 * T ((Dr5301 H) + (Dr6111 H))) =
    (-1680*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (1008*z^7) * T (iter 0 0 ((Dr5220 H))) +
    (-90*z^1) * (Dr8001 (T H)) +
    (4*z^4) * (Dr9000 (T H)) +
    (216*z^0) * (Dr7101 (T H)) +
    (81*z^2) * (Dr8010 (T H)) +
    (-72*z^2) * (Dr7200 (T H)) +
    (-168*z^1) * (Dr7110 (T H)) +
    (84*z^0) * (Dr6210 (T H)) + z^9 * (-55*z^4*T (Dr9000 H) +
    -300*z^3*T (Dr8100 H) +
    -648*z^2*T (Dr7200 H) +
    -672*z^1*T (Dr6300 H) +
    -294*z^0*T (Dr5400 H) +
    144*z^2*T (Dr8010 H) +
    672*z^1*T (Dr7110 H) +
    1008*z^0*T (Dr6210 H) +
    18*z^1*T (Dr8001 H) +
    144*z^0*T (Dr7101 H) +
    -48*z^0*T (Dr7020 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000002 α β hi,expand000000011 α β hi,expand000000012 α β hi,expand000000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8010 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop7x1 (hi : Raw.index H≤6) (hz3 : ((Dr6301 H))=0) (hz4 : ((Dr7111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6301 H) + (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6301 H) + (Dr7111 H))) =
    (1*z^7) * T (iter 0 0 ((Dr6301 H))) +
    (1*z^7) * T (iter 0 0 ((Dr7111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop8x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr2600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T ((Dr2600 H))) =
    (-8*z^1) * (Dr7001 (T H)) +
    (3*z^4) * (Dr8000 (T H)) + z^8 * (5*z^4*T (Dr8000 H) +
    32*z^3*T (Dr7100 H) +
    84*z^2*T (Dr6200 H) +
    112*z^1*T (Dr5300 H) +
    70*z^0*T (Dr4400 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdRight (Pr7001 h₀) _) (dvdRight (Pr8000 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop8x1 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr3600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=84) (by decide) (by decide))
  have eq : (84:Form k) * (z^6 * T ((Dr3600 H))) =
    (-9*z^0) * (Dr8001 (T H)) +
    (4*z^3) * (Dr9000 (T H)) + z^8 * (5*z^4*T (Dr9000 H) +
    36*z^3*T (Dr8100 H) +
    108*z^2*T (Dr7200 H) +
    168*z^1*T (Dr6300 H) +
    126*z^0*T (Dr5400 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdRight (Pr8001 h₀) _) (dvdRight (Pr9000 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop8x2 (hi : Raw.index H≤6) (hz0 : ((Dr4600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr4600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4600 H))) =
    (1*z^6) * T (iter 0 0 ((Dr4600 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop9x0 (hi : Raw.index H≤6) (hz8 : ((Dr2600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr3410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=70) (by decide) (by decide))
  have eq : (70:Form k) * (z^6 * T ((Dr3410 H))) =
    (7*z^6) * T (iter 0 0 ((Dr2600 H))) +
    (2*z^1) * (Dr7001 (T H)) +
    (7*z^0) * (Dr6101 (T H)) +
    (-4*z^3) * (Dr7100 (T H)) + z^8 * (-5*z^4*T (Dr8000 H) +
    -28*z^3*T (Dr7100 H) +
    -63*z^2*T (Dr6200 H) +
    -70*z^1*T (Dr5300 H) +
    -35*z^0*T (Dr4400 H) +
    6*z^2*T (Dr7010 H) +
    28*z^1*T (Dr6110 H) +
    42*z^0*T (Dr5210 H)) := by
    rw [expand00000003 α β hi,expand00000013 α β hi,expand00000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop9x1 (hi : Raw.index H≤6) (hz5 : ((Dr4410 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4410 H))) =
    (1*z^6) * T (iter 0 0 ((Dr4410 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop9x2 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5410 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5410 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop10x0 (hi : Raw.index H≤6) (hz8 : ((Dr2600 H))=0) (hz9 : ((Dr3410 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=672) (by decide) (by decide))
  have eq : (672:Form k) * (z^6 * T ((Dr5030 H))) =
    (112*z^6) * T (iter 0 0 ((Dr2600 H))) +
    (-3360*z^6) * T (iter 0 0 ((Dr3410 H))) +
    (-16*z^1) * (Dr7001 (T H)) +
    (420*z^0) * (Dr6101 (T H)) +
    (-420*z^2) * (Dr6200 (T H)) +
    (336*z^1) * (Dr5300 (T H)) +
    (-105*z^0) * (Dr4400 (T H)) + z^8 * (-215*z^4*T (Dr8000 H) +
    -1148*z^3*T (Dr7100 H) +
    -2394*z^2*T (Dr6200 H) +
    -2380*z^1*T (Dr5300 H) +
    -1015*z^0*T (Dr4400 H) +
    336*z^2*T (Dr7010 H) +
    1680*z^1*T (Dr6110 H) +
    2520*z^0*T (Dr5210 H) +
    168*z^0*T (Dr6020 H)) := by
    rw [expand00000003 α β hi,expand00000013 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr4400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop10x1 (hi : Raw.index H≤6) (hz5 : ((Dr4410 H))=0) (hz6 : ((Dr5220 H))=0) (hz8 : ((Dr2600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^6 * T ((Dr6030 H))) =
    (-210*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (-252*z^6) * T (iter 0 0 ((Dr5220 H))) +
    (49*z^6) * T (iter 0 1 ((Dr2600 H))) +
    (9*z^0) * (Dr8001 (T H)) +
    (-15*z^2) * (Dr8100 (T H)) +
    (18*z^1) * (Dr7200 (T H)) +
    (-7*z^0) * (Dr6300 (T H)) + z^8 * (-5*z^4*T (Dr9000 H) +
    -36*z^3*T (Dr8100 H) +
    -105*z^2*T (Dr7200 H) +
    -154*z^1*T (Dr6300 H) +
    -105*z^0*T (Dr5400 H) +
    12*z^1*T (Dr7110 H) +
    42*z^0*T (Dr6210 H) +
    12*z^0*T (Dr7020 H)) := by
    rw [expand000000003 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop10x2 (hi : Raw.index H≤6) (hz2 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop11x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=280) (by decide) (by decide))
  have eq : (280:Form k) * (z^6 * T ((Dr4030 H))) =
    (35*z^2) * (Dr6001 (T H)) +
    (4*z^5) * (Dr7000 (T H)) +
    (-126*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    (-63*z^4) * (Dr6100 (T H)) +
    (105*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    (-21*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (210*z^3) * (Dr5200 (T H)) +
    (105*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (-245*z^2) * (Dr4300 (T H)) + z^9 * (-4*z^3*T (Dr7000 H) +
    7*z^2*T (Dr6100 H) +
    42*z^1*T (Dr5200 H) +
    35*z^0*T (Dr4300 H) +
    42*z^1*T (Dr6010 H) +
    84*z^0*T (Dr5110 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr6001 h₀) _) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop11x1 (hi : Raw.index H≤6) (hz10 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop11x2 (hi : Raw.index H≤6) (hz10 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr6030 H))) =
    (1*z^6) * T (iter 0 1 ((Dr5030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop11x3 (hi : Raw.index H≤6) (hz2 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop12x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-3) ∣ T (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) =
    (-4*z^2) * (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
    (3*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    (-12*z^0) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    (-12*z^0) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    (24*z^1) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    (-4*z^0) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-12*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    (4*z^3) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    (18*z^1) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    (6*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    (-12*z^0) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    (36*z^1) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-36*z^2) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) + z^9 * (1*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi,expand0012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (P0003 h₀) _) (dvdRight (P1111 h₀) _)) (dvdRight (P0113 h₀) _)) (dvdRight (P0023 h₀) _)) (dvdRight (P0013 h₀) _)) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P0002 h₀) _)) (dvdRight (P0022 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀)))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop12x6 (hi : Raw.index H≤6) (hz0 : ((Dr4600 H))=0) (hz2 : ((Dr7030 H))=0) (hz3 : ((Dr6301 H))=0) (hz4 : ((Dr7111 H))=0) (hz6 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (3 * (Dr6220 H) + 4 * (Dr7030 H) + 3 * (Dr6301 H) + 36 * (Dr7111 H) + 27 * (Dr8002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^8 * T (3 * (Dr6220 H) + 4 * (Dr7030 H) + 3 * (Dr6301 H) + 36 * (Dr7111 H) + 27 * (Dr8002 H))) =
    (-84*z^8) * T (iter 0 0 ((Dr4600 H))) +
    (16*z^8) * T (iter 0 0 ((Dr7030 H))) +
    (-2004*z^8) * T (iter 0 0 ((Dr6301 H))) +
    (144*z^8) * T (iter 0 0 ((Dr7111 H))) +
    (12*z^8) * T (iter 0 1 ((Dr5220 H))) +
    (3*z^0) * (Dr8020 (T H)) + z^9 * (-3*z^5*T (DrA000 H) +
    -24*z^4*T (Dr9100 H) +
    -84*z^3*T (Dr8200 H) +
    -168*z^2*T (Dr7300 H) +
    -210*z^1*T (Dr6400 H) +
    -168*z^0*T (Dr5500 H) +
    -36*z^2*T (Dr9001 H) +
    -288*z^1*T (Dr8101 H) +
    -1008*z^0*T (Dr7201 H)) := by
    rw [expand0000000022 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop13x0 (hi : Raw.index H≤6) (hz8 : ((Dr2600 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (-7 * (Dr5301 H) + 3 * (Dr7002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=96) (by decide) (by decide))
  have eq : (96:Form k) * (z^7 * T (-7 * (Dr5301 H) + 3 * (Dr7002 H))) =
    (28*z^7) * T (iter 0 1 ((Dr2600 H))) +
    (9*z^1) * (Dr8001 (T H)) +
    (-12*z^2) * (Dr8010 (T H)) +
    (8*z^0) * (Dr7020 (T H)) + z^9 * (-5*z^4*T (Dr9000 H) +
    -32*z^3*T (Dr8100 H) +
    -84*z^2*T (Dr7200 H) +
    -112*z^1*T (Dr6300 H) +
    -70*z^0*T (Dr5400 H) +
    -24*z^1*T (Dr8001 H) +
    -96*z^0*T (Dr7101 H)) := by
    rw [expand000000003 α β hi,expand000000002 α β hi,expand000000022 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr8010 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop13x1 (hi : Raw.index H≤6) (hz2 : ((Dr7030 H))=0) (hz3 : ((Dr6301 H))=0) (hz4 : ((Dr7111 H))=0) (hz6 : ((Dr5220 H))=0) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (-7 * (Dr6301 H) + 3 * (Dr8002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=9) (by decide) (by decide))
  have eq : (9:Form k) * (z^7 * T (-7 * (Dr6301 H) + 3 * (Dr8002 H))) =
    (-4*z^7) * T (iter 0 0 ((Dr7030 H))) +
    (-66*z^7) * T (iter 0 0 ((Dr6301 H))) +
    (-36*z^7) * T (iter 0 0 ((Dr7111 H))) +
    (-3*z^7) * T (iter 0 1 ((Dr5220 H))) +
    (1*z^7) * T (iter 0 6 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop14x0 (hi : Raw.index H≤6) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=3)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^3 * T (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) =
    (16*z^3) * T (iter 0 0 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) +
    (-4*z^2) * (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
    (3*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    (6*z^0) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    (24*z^0) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    (-12*z^1) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    (-4*z^0) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-6*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    (4*z^3) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    (-18*z^1) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    (6*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    (6*z^0) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) + z^8 * (-5*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    -6*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (P0003 h₀) _)) (dvdRight (P1111 h₀) _)) (dvdRight (P0113 h₀) _)) (dvdRight (P0023 h₀) _)) (dvdRight (P0013 h₀) _)) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P0002 h₀) _)) (dvdRight (P0022 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop14x4 (hi : Raw.index H≤6) (hz8 : ((Dr2600 H))=0) (hz9 : ((Dr3410 H))=0) (hz10 : ((Dr5030 H))=0) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (3 * (Dr4220 H) + 2 * (Dr5030 H) + 3 * (Dr4301 H) + 18 * (Dr5111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=168) (by decide) (by decide))
  have eq : (168:Form k) * (z^6 * T (3 * (Dr4220 H) + 2 * (Dr5030 H) + 3 * (Dr4301 H) + 18 * (Dr5111 H))) =
    (-35*z^6) * T (iter 0 0 ((Dr2600 H))) +
    (-1050*z^6) * T (iter 0 0 ((Dr3410 H))) +
    (-224*z^6) * T (iter 0 0 ((Dr5030 H))) +
    (-112*z^6) * T (iter 0 4 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) +
    (-142*z^1) * (Dr7001 (T H)) +
    (343*z^0) * (Dr6101 (T H)) +
    (160*z^2) * (Dr7010 (T H)) +
    (84*z^0) * (Dr6020 (T H)) +
    (70*z^2) * (Dr6200 (T H)) +
    (-126*z^1) * (Dr5300 (T H)) +
    (-588*z^1) * (Dr6110 (T H)) +
    (294*z^0) * (Dr5210 (T H)) + z^8 * (-95*z^4*T (Dr8000 H) +
    -420*z^3*T (Dr7100 H) +
    -693*z^2*T (Dr6200 H) +
    -490*z^1*T (Dr5300 H) +
    -105*z^0*T (Dr4400 H) +
    210*z^2*T (Dr7010 H) +
    840*z^1*T (Dr6110 H) +
    1050*z^0*T (Dr5210 H) +
    -204*z^1*T (Dr7001 H) +
    -420*z^0*T (Dr6101 H) +
    56*z^0*T (Dr6020 H)) := by
    rw [expand00000003 α β hi,expand00000013 α β hi,expand00000002 α β hi,expand00000022 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00000012 α β hi,expand00000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7010 h₀) _)) (dvdRight (Pr6020 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr6110 h₀) _)) (dvdRight (Pr5210 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop14x5 (hi : Raw.index H≤6) (hz6 : ((Dr5220 H))=0) (hz7 : ((Dr5301 H) + (Dr6111 H))=0) (hz10 : ((Dr5030 H))=0) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0) (hz13 : (-7 * (Dr5301 H) + 3 * (Dr7002 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (3 * (Dr5220 H) + 2 * (Dr6030 H) + 3 * (Dr5301 H) + 18 * (Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=2) (by decide) (by decide))
  have eq : (2:Form k) * (z^6 * T (3 * (Dr5220 H) + 2 * (Dr6030 H) + 3 * (Dr5301 H) + 18 * (Dr6111 H))) =
    (9*z^6) * T (iter 0 0 ((Dr5220 H))) +
    (72*z^6) * T (iter 0 0 ((Dr5301 H) + (Dr6111 H))) +
    (8*z^6) * T (iter 0 1 ((Dr5030 H))) +
    (-1*z^6) * T (iter 0 5 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) +
    (9*z^6) * T (iter 0 0 (-7 * (Dr5301 H) + 3 * (Dr7002 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop14x6 (hi : Raw.index H≤6) (hz2 : ((Dr7030 H))=0) (hz3 : ((Dr6301 H))=0) (hz4 : ((Dr7111 H))=0) (hz6 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (3 * (Dr6220 H) + 2 * (Dr7030 H) + 3 * (Dr6301 H) + 18 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (3 * (Dr6220 H) + 2 * (Dr7030 H) + 3 * (Dr6301 H) + 18 * (Dr7111 H))) =
    (2*z^6) * T (iter 0 0 ((Dr7030 H))) +
    (3*z^6) * T (iter 0 0 ((Dr6301 H))) +
    (18*z^6) * T (iter 0 0 ((Dr7111 H))) +
    (3*z^6) * T (iter 0 1 ((Dr5220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop15x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-3) ∣ T ((D123 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=3)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^3 * T ((D123 H))) =
    (-3*z^0) * (pd 0 (pd 3 (pd 3 (T H)))) +
    (-1*z^0) * (pd 2 (pd 2 (pd 2 (T H)))) +
    (-3*z^0) * (D123 (T H)) +
    (3*z^1) * (pd 0 (pd 2 (pd 3 (T H)))) +
    (3*z^2) * (pd 0 (pd 1 (pd 3 (T H)))) +
    (3*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    (-3*z^3) * (pd 0 (pd 1 (pd 2 (T H)))) + z^9 * (1*z^0*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [expand033 α β hi,expand222 α β hi,expand123 α β hi,expand023 α β hi,expand013 α β hi,expand122 α β hi,expand012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 3 (divPart 3 h₀))) _) (dvdRight (divPart 2 (divPart 2 (divPart 2 h₀))) _)) (dvdRight (divPart 1 (divPart 2 (divPart 3 h₀))) _)) (dvdRight (divPart 0 (divPart 2 (divPart 3 h₀))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 3 h₀))) _)) (dvdRight (divPart 1 (divPart 2 (divPart 2 h₀))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 2 h₀))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop15x4 (hi : Raw.index H≤6) (hz11 : ((Dr4030 H))=0) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0) (hz14 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=24696) (by decide) (by decide))
  have eq : (24696:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) =
    (-1904*z^6) * T (iter 0 0 ((Dr4030 H))) +
    (-1568*z^6) * T (iter 0 3 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) +
    (5488*z^6) * T (iter 0 3 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (924*z^2) * (Dr6001 (T H)) +
    (51*z^5) * (Dr7000 (T H)) +
    (-2940*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    (1260*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    (-980*z^3) * (Dr6010 (T H)) +
    (-301*z^4) * (Dr6100 (T H)) +
    (-1050*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    (-231*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (1911*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    (-630*z^3) * (Dr5200 (T H)) +
    (665*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (1470*z^2) * (Dr5110 (T H)) +
    (-735*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) + z^9 * (586*z^3*T (Dr7000 H) +
    2037*z^2*T (Dr6100 H) +
    2520*z^1*T (Dr5200 H) +
    1120*z^0*T (Dr4300 H) +
    588*z^0*T (Dr6001 H) +
    -322*z^1*T (Dr6010 H) +
    -252*z^0*T (Dr5110 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000023 α β hi,expand0000013 α β hi,expand0000002 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000022 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000012 α β hi,expand0000122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀))))))) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀))))))) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀))))))) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 2 h₀))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop15x5 (hi : Raw.index H≤6) (hz8 : ((Dr2600 H))=0) (hz9 : ((Dr3410 H))=0) (hz10 : ((Dr5030 H))=0) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0) (hz14 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr5111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=20160) (by decide) (by decide))
  have eq : (20160:Form k) * (z^6 * T ((Dr5111 H))) =
    (84*z^6) * T (iter 0 0 ((Dr2600 H))) +
    (1680*z^6) * T (iter 0 0 ((Dr3410 H))) +
    (-2240*z^6) * T (iter 0 0 ((Dr5030 H))) +
    (112*z^6) * T (iter 0 4 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) +
    (1568*z^6) * T (iter 0 4 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (120*z^1) * (Dr7001 (T H)) +
    (-45*z^4) * (Dr8000 (T H)) +
    (-168*z^0) * (Dr6101 (T H)) +
    (-360*z^2) * (Dr7010 (T H)) +
    (480*z^3) * (Dr7100 (T H)) +
    (-84*z^0) * (Dr6020 (T H)) +
    (-1260*z^2) * (Dr6200 (T H)) +
    (1008*z^1) * (Dr5300 (T H)) +
    (-210*z^0) * (Dr4400 (T H)) +
    (1008*z^1) * (Dr6110 (T H)) +
    (-504*z^0) * (Dr5210 (T H)) + z^9 * (15*z^3*T (Dr8000 H) +
    24*z^2*T (Dr7100 H) +
    -48*z^1*T (Dr7010 H) +
    144*z^0*T (Dr7001 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000002 α β hi,expand00000001 α β hi,expand00000022 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi,expand00000012 α β hi,expand00000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7010 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr6020 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr4400 h₀) _)) (dvdRight (Pr6110 h₀) _)) (dvdRight (Pr5210 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop15x6 (hi : Raw.index H≤6) (hz6 : ((Dr5220 H))=0) (hz7 : ((Dr5301 H) + (Dr6111 H))=0) (hz10 : ((Dr5030 H))=0) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0) (hz13 : (-7 * (Dr5301 H) + 3 * (Dr7002 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=30) (by decide) (by decide))
  have eq : (30:Form k) * (z^6 * T ((Dr6111 H))) =
    (3*z^6) * T (iter 0 0 ((Dr5220 H))) +
    (66*z^6) * T (iter 0 0 ((Dr5301 H) + (Dr6111 H))) +
    (4*z^6) * T (iter 0 1 ((Dr5030 H))) +
    (-1*z^6) * T (iter 0 5 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) +
    (9*z^6) * T (iter 0 0 (-7 * (Dr5301 H) + 3 * (Dr7002 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop15x7 (hi : Raw.index H≤6) (hz4 : ((Dr7111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7111 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideSpareDrop16x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-2) ∣ T ((pd 3 (pd 3 H))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=2)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^2 * T ((pd 3 (pd 3 H)))) =
    (-2*z^1) * (pd 2 (pd 3 (T H))) +
    (1*z^2) * (pd 2 (pd 2 (T H))) + z^8 * (1*z^0*T (pd 0 (pd 0 H))) := by
    rw [expand23 α β hi,expand22 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdRight (divPart 2 (divPart 3 h₀)) _) (dvdRight (divPart 2 (divPart 2 h₀)) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop16x4 (hi : Raw.index H≤6) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0) (hz14 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0) (hz15 : ((D123 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=1080) (by decide) (by decide))
  have eq : (1080:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) =
    (40*z^5) * T (iter 0 2 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) +
    (-40*z^5) * T (iter 0 2 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (-720*z^5) * T (iter 0 3 ((D123 H))) +
    (-6*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (30*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (3*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-30*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (6*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    (-15*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-30*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    (40*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^8 * (2*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    -3*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    -15*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    -10*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    -18*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    -30*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀)))))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop16x5 (hi : Raw.index H≤6) (hz11 : ((Dr4030 H))=0) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0) (hz14 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0) (hz15 : ((D123 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=27) (by decide) (by decide))
  have eq : (27:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
    (-2*z^5) * T (iter 0 0 ((Dr4030 H))) +
    (1*z^5) * T (iter 0 3 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) +
    (-1*z^5) * T (iter 0 3 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (-18*z^5) * T (iter 0 4 ((D123 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop16x6 (hi : Raw.index H≤6) (hz10 : ((Dr5030 H))=0) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0) (hz14 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0) (hz15 : ((D123 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((Dr6002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=27) (by decide) (by decide))
  have eq : (27:Form k) * (z^5 * T ((Dr6002 H))) =
    (-2*z^5) * T (iter 0 0 ((Dr5030 H))) +
    (1*z^5) * T (iter 0 4 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) +
    (-1*z^5) * T (iter 0 4 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (-18*z^5) * T (iter 0 5 ((D123 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop16x7 (hi : Raw.index H≤6) (hz6 : ((Dr5220 H))=0) (hz7 : ((Dr5301 H) + (Dr6111 H))=0) (hz10 : ((Dr5030 H))=0) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0) (hz13 : (-7 * (Dr5301 H) + 3 * (Dr7002 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((Dr7002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=90) (by decide) (by decide))
  have eq : (90:Form k) * (z^5 * T ((Dr7002 H))) =
    (-21*z^5) * T (iter 0 0 ((Dr5220 H))) +
    (-252*z^5) * T (iter 0 0 ((Dr5301 H) + (Dr6111 H))) +
    (-28*z^5) * T (iter 0 1 ((Dr5030 H))) +
    (7*z^5) * T (iter 0 5 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) +
    (-33*z^5) * T (iter 0 0 (-7 * (Dr5301 H) + 3 * (Dr7002 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideSpareDrop16x8 (hi : Raw.index H≤6) (hz2 : ((Dr7030 H))=0) (hz3 : ((Dr6301 H))=0) (hz4 : ((Dr7111 H))=0) (hz6 : ((Dr5220 H))=0) (hz12 : (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((Dr8002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=27) (by decide) (by decide))
  have eq : (27:Form k) * (z^5 * T ((Dr8002 H))) =
    (-4*z^5) * T (iter 0 0 ((Dr7030 H))) +
    (-3*z^5) * T (iter 0 0 ((Dr6301 H))) +
    (-36*z^5) * T (iter 0 0 ((Dr7111 H))) +
    (-3*z^5) * T (iter 0 1 ((Dr5220 H))) +
    (1*z^5) * T (iter 0 6 (3 * (D1122 H) + 4 * (D0222 H) + 3 * (D1113 H) + 36 * (D0123 H) + 27 * (D0033 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
set_option linter.all false
set_option Elab.async false
section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel
open Contact.Triple.QuadCut

theorem Trace.wideSpare (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤10) (hs : topSlope H≤16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq8 : (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) < 1580900)
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1682176)
    : pd 3 (pd 3 H) = 0 := by
  have hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop0x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop0x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t)
    have ht := τ.tight
    omega
  have hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop1x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop1x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t)
    have ht := τ.tight
    omega
  have hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop2x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop2x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t)
    have ht := τ.tight
    omega
  have hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop3x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop3x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t)
    have ht := τ.tight
    omega
  have hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop4x0 _ _ hu.le hz0 hz1 hz3 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop4x0 _ _ hu.le hz0 hz1 hz3 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t)
    have ht := τ.tight
    omega
  have hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop5x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop5x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop5x1 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop6x0 _ _ hu.le hz5 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop6x0 _ _ hu.le hz5 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop6x1 _ _ hu.le hz0 hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).plus (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0)))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop7x0 _ _ hu.le hz5 hz6 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop7x0 _ _ hu.le hz5 hz6 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop7x1 _ _ hu.le hz3 hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop8x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop8x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop8x1 _ _ hu.le (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop8x2 _ _ hu.le hz0 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop9x0 _ _ hu.le hz8 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop9x0 _ _ hu.le hz8 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop9x1 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop9x2 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop10x0 _ _ hu.le hz8 hz9 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop10x0 _ _ hu.le hz8 hz9 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop10x1 _ _ hu.le hz5 hz6 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop10x2 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz11 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop11x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop11x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop11x1 _ _ hu.le hz10 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop11x2 _ _ hu.le hz10 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop11x3 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz12 : ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (4) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (36) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (4) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (36) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1)).times 3).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0)).times 4)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1)).times 3)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0)).times 36)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 3).step 0).step 0)).times 27))
    have hv := τ.collectWide g hh hu hx hn 9 3 5 (by decide) (μ:=μ)
      (fun i => wideSpareDrop12x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤5
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop12x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (4) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (36) * (pd 0 (pd 1 (pd 2 (pd 3 H)))) + (27) * (pd 0 (pd 0 (pd 3 (pd 3 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 6≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop12x6 _ _ hu.le hz0 hz2 hz3 hz4 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz13 : ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) 9 := by
      convert ((((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 7).minus).plus ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0)).times 3)) using 1 <;> push_cast <;> ring
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideSpareDrop13x0 _ _ hu.le hz8 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop13x0 _ _ hu.le hz8 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((-7) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop13x1 _ _ hu.le hz2 hz3 hz4 hz6 hz12 (hp i).divides)
    have ht := τ.tight
    omega
  have hz14 : ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (2) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (18) * (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (2) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (18) * (pd 0 (pd 1 (pd 2 (pd 3 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1)).times 3).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0)).times 2)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1)).times 3)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0)).times 18))
    have hv := τ.collectWide g hh hu hx hn 8 3 3 (by decide) (μ:=μ)
      (fun i => wideSpareDrop14x0 _ _ hu.le hz12 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop14x0 _ _ hu.le hz12 (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (2) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (18) * (pd 0 (pd 1 (pd 2 (pd 3 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop14x4 _ _ hu.le hz8 hz9 hz10 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop14x5 _ _ hu.le hz6 hz7 hz10 hz12 hz13 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop14x6 _ _ hu.le hz2 hz3 hz4 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz15 : ((pd 1 (pd 2 (pd 3 H))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 2 (pd 3 H)))) 3 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=1) ((((HugeStep.start hu (by omega)).step 3).step 2).step 1))
    have hv := τ.collectWide g hh hu hx hn 9 3 3 (by decide) (μ:=μ)
      (fun i => wideSpareDrop15x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop15x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((pd 1 (pd 2 (pd 3 H)))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤9 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop15x4 _ _ hu.le hz11 hz12 hz14 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop15x5 _ _ hu.le hz8 hz9 hz10 hz12 hz14 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop15x6 _ _ hu.le hz6 hz7 hz10 hz12 hz13 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop15x7 _ _ hu.le hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz16 : ((pd 3 (pd 3 H)))=0 := by
    by_contra hn
    have hx : QBase H ((pd 3 (pd 3 H))) 2 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=0) (((HugeStep.start hu (by omega)).step 3).step 3))
    have hv := τ.collectWide g hh hu hx hn 8 2 3 (by decide) (μ:=μ)
      (fun i => wideSpareDrop16x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideSpareDrop16x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 9≤t
        · have he : iter 0 9 ((pd 3 (pd 3 H))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤10 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop16x4 _ _ hu.le hz12 hz14 hz15 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop16x5 _ _ hu.le hz11 hz12 hz14 hz15 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop16x6 _ _ hu.le hz10 hz12 hz14 hz15 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop16x7 _ _ hu.le hz6 hz7 hz10 hz12 hz13 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideSpareDrop16x8 _ _ hu.le hz2 hz3 hz4 hz6 hz12 (hp i).divides)
    have ht := τ.tight
    omega
  exact hz16

end Aster71.Swell
end
end SpotBalance
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Triple
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Aster71.Bevel
open scoped Classical Pointwise

local notation "Coord" => Fin 4
local notation "pd" => MvPolynomial.pderiv

variable {k : Type} [Field k] [CharP k 2130706433]
  {H : Form k} {x : Shape} {α β : k} {m d : ℕ}

private theorem two_rows_six (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 11 ≤ m) : lineX α^2 ∣ tube α β (iter 0 6 (iter 1 6 H)) := by
  obtain ⟨B,hB⟩ := rowbase (n:=12) ho h (by omega)
  obtain ⟨G,hG⟩ := row3 (n:=11) ho h (by omega)
  simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 12 6=924 by decide,show Nat.choose 12 5=792 by decide,
    show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
  apply strip_unit (small_unit (n:=924) (by decide) (by decide))
  refine ⟨7*B - 12*G,?_⟩
  linear_combination 7*hB - 12*hG

private theorem six_coeff_six (ho : Raw.index H ≤ 6) (hs : topSlope H ≤ 18)
    (h : lineX α^m ∣ tube α β H) (hm : 11≤m) (hx : x 1 = 6) :
    localX α^2 ∣ H.coeff x := by
  obtain ⟨hi,hd⟩ := six_shape (n:=6) ho hs
  have he : lineX α^2 ∣ iter 1 6 H := by
    apply lift_dvd (β:=β) hi hd (by omega)
    intro j hj
    rcases lt_or_eq_of_le hj with hj|rfl
    · exact two_rows ho h (by omega) (by omega)
    · exact two_rows_six ho h hm
  have hx' : Finsupp.single (1:Coord) 6 ≤ x := Finsupp.single_le_iff.mpr hx.ge
  let y := x - Finsupp.single 1 6
  have hy : y + Finsupp.single 1 6 = x := tsub_add_cancel_of_le hx'
  have h₆ : y 1 + 6 < 2130706433 := by
    have hv := congrArg (fun z : Shape => z 1) hy
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hv
    omega
  exact hy ▸ iter_coeff_div 1 h₆ (line_coeff.mp he y)

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem crest_fourteen (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=14) (hu : Raw.index H=6) (hs : 18≤topSlope H)
    (hd : 131071≤d) :
    262144 + 13*d ≤ (∑ i,(9-μ i)) + altitude d H ∨
    524286 + 12*d ≤ (∑ i,(11-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h; rw [h,totalDegree_zero] at hb; omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ 14 := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  by_cases h14 : x.degree=14
  · right
    have h := crest_bound hi hc hp hx ht (by omega : x 0 < 11) d
    rw [h14] at h
    omega
  by_cases h13 : x.degree=13
  · left
    have h := crest_bound hi hc hp hx ht (by omega : x 0 < 9) d
    rw [h13] at h
    omega
  right
  have h12 : x.degree=12 := by omega
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ 18 := by omega
  let v := fun i => if 11 ≤ μ i then 2 else if 10 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(11-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff_six hu.le ht' (hp i).divides (by omega) hx₁
    split
    · rw [pow_one]; exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero]; exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [h12] at hh'
  omega

end Aster71.Contact.Triple
end
end
