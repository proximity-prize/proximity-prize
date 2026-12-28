import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.WideLow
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
local notation "Pr6000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q)))))
local notation "Pr8000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q)))))))
local notation "Pr9010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q)))))))))
local notation "Pr9001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))))
local notation "Pr8100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))))
local notation "Pr8200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))))
local notation "Pr8110" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 q)))))))))
local notation "Pr8001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))))
local notation "Pr7100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))))
local notation "Pr7200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))))
local notation "Pr7101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))))
local notation "Pr7001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))
local notation "Pr6200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))
local notation "Pr6300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))))
local notation "Pr6101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))))
local notation "Pr5100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))
local notation "Pr5400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))))
local notation "Pr5201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))))))
local notation "Pr5001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))
local notation "Pr4100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))
local notation "Pr4200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))
local notation "Pr4101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))
local notation "Pr4010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q))))
local notation "Pr4001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))
local notation "Pr3200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))
local notation "Pr3300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr3500" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr3201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))))
local notation "Pr3110" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 q))))
local notation "Pr3101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))
local notation "P0002" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 q)))
local notation "Pr3020" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 q))))
local notation "P0003" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))
local notation "P0011" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))
local notation "Pr2300" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr2400" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr2210" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 q))))
local notation "Pr2201" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))
local notation "Pr2120" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 2 q))))
local notation "P0013" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))
local notation "P0022" q:max => divPart 0 (divPart 0 (divPart 2 (divPart 2 q)))
local notation "P0023" q:max => divPart 0 (divPart 0 (divPart 2 (divPart 3 q)))
local notation "P0033" q:max => divPart 0 (divPart 0 (divPart 3 (divPart 3 q)))
local notation "P0111" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))
local notation "Pr1400" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr1500" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr1310" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 2 q))))
local notation "P0113" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))
local notation "P0122" q:max => divPart 0 (divPart 1 (divPart 2 (divPart 2 q)))
local notation "P0123" q:max => divPart 0 (divPart 1 (divPart 2 (divPart 3 q)))
local notation "P0222" q:max => divPart 0 (divPart 2 (divPart 2 (divPart 2 q)))
local notation "P1111" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))
local notation "Pr0500" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "P1112" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 2 q)))
local notation "P1113" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 3 q)))
local notation "P1122" q:max => divPart 1 (divPart 1 (divPart 2 (divPart 2 q)))
local notation "D0000" q:max => pd 0 (pd 0 (pd 0 (pd 0 q)))
local notation "Dr6000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))
local notation "Dr8000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))
local notation "Dr9000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))
local notation "DrA000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))))
local notation "DrB000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))))
local notation "DrA100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))))
local notation "DrA010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))))
local notation "Dr9100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))))
local notation "Dr9200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))))
local notation "Dr9110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))))
local notation "Dr9111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))))))))
local notation "Dr9010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))))
local notation "Dr9030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))))
local notation "Dr9001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))))
local notation "Dr8100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))
local notation "Dr8200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))))
local notation "Dr8300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr8301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))))))
local notation "Dr8210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr8220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))))
local notation "Dr8110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))))
local notation "Dr8111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))))))))
local notation "Dr8101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))))
local notation "Dr8010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))
local notation "Dr8020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))))))
local notation "Dr8030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))))
local notation "Dr8001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))))
local notation "Dr7100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))
local notation "Dr7200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))
local notation "Dr7300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr7400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr7410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))))
local notation "Dr7310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr7301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))))))
local notation "Dr7210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr7220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))))
local notation "Dr7110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))
local notation "Dr7111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))))))
local notation "Dr7101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))))
local notation "Dr7010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))
local notation "Dr7030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))
local notation "Dr7001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))
local notation "Dr6200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))
local notation "Dr6300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr6400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr6500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr6600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr6410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr6301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))))
local notation "Dr6210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr6220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))
local notation "Dr6110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))
local notation "Dr6111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))))))
local notation "Dr6101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))
local notation "Dr6030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))
local notation "Dr5100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))
local notation "Dr5300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr5400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr5600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr5410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr5301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))))
local notation "Dr5220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr5201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q)))))))
local notation "Dr5111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))))
local notation "Dr5030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))
local notation "Dr4100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))
local notation "Dr4200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))
local notation "Dr4600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))
local notation "Dr4220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr4030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))
local notation "Dr3500" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr3600" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr3301" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))
local notation "Dr3220" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))
local notation "Dr3111" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))
local notation "D0002" q:max => pd 0 (pd 0 (pd 0 (pd 2 q)))
local notation "Dr3030" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))
local notation "D0003" q:max => pd 0 (pd 0 (pd 0 (pd 3 q)))
local notation "D0011" q:max => pd 0 (pd 0 (pd 1 (pd 1 q)))
local notation "Dr2410" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))
local notation "Dr2301" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))
local notation "Dr2220" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))
local notation "Dr2111" q:max => pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))
local notation "D0013" q:max => pd 0 (pd 0 (pd 1 (pd 3 q)))
local notation "D0022" q:max => pd 0 (pd 0 (pd 2 (pd 2 q)))
local notation "Dr2030" q:max => pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))
local notation "D0023" q:max => pd 0 (pd 0 (pd 2 (pd 3 q)))
local notation "D0033" q:max => pd 0 (pd 0 (pd 3 (pd 3 q)))
local notation "D0111" q:max => pd 0 (pd 1 (pd 1 (pd 1 q)))
local notation "Dr1600" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr1410" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))
local notation "Dr1301" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))
local notation "Dr1220" q:max => pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))
local notation "D0113" q:max => pd 0 (pd 1 (pd 1 (pd 3 q)))
local notation "D0122" q:max => pd 0 (pd 1 (pd 2 (pd 2 q)))
local notation "D0123" q:max => pd 0 (pd 1 (pd 2 (pd 3 q)))
local notation "D0222" q:max => pd 0 (pd 2 (pd 2 (pd 2 q)))
local notation "D1111" q:max => pd 1 (pd 1 (pd 1 (pd 1 q)))
local notation "Dr0600" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))
local notation "Dr0410" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))
local notation "D1112" q:max => pd 1 (pd 1 (pd 1 (pd 2 q)))
local notation "D1113" q:max => pd 1 (pd 1 (pd 1 (pd 3 q)))
local notation "D1122" q:max => pd 1 (pd 1 (pd 2 (pd 2 q)))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α

theorem wideTopDrop6x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^8 * T ((Dr8030 H))) =
    (28*z^8) * T (iter 0 2 ((Dr3600 H))) +
    (-420*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (336*z^8) * T (iter 0 0 ((Dr7220 H))) +
    (-1*z^0) * (Dr8300 (T H)) + z^9 * (1*z^5*T (DrB000 H) +
    8*z^4*T (DrA100 H) +
    28*z^3*T (Dr9200 H) +
    56*z^2*T (Dr8300 H) +
    70*z^1*T (Dr7400 H) +
    56*z^0*T (Dr6500 H) +
    -6*z^3*T (DrA010 H) +
    -48*z^2*T (Dr9110 H) +
    -168*z^1*T (Dr8210 H) +
    -336*z^0*T (Dr7310 H) +
    12*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) +
    96*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
    rw [expand00000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀))))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop6x1 (hi : Raw.index H≤6) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr9030 H))) =
    (1*z^8) * T (iter 0 0 ((Dr9030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop7x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=140) (by decide) (by decide))
  have eq : (140:Form k) * (z^7 * T ((Dr4410 H))) =
    (28*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (2*z^1) * (Dr8001 (T H)) +
    (8*z^0) * (Dr7101 (T H)) +
    (-5*z^3) * (Dr8100 (T H)) + z^9 * (-5*z^4*T (Dr9000 H) +
    -32*z^3*T (Dr8100 H) +
    -84*z^2*T (Dr7200 H) +
    -112*z^1*T (Dr6300 H) +
    -70*z^0*T (Dr5400 H) +
    6*z^2*T (Dr8010 H) +
    32*z^1*T (Dr7110 H) +
    56*z^0*T (Dr6210 H)) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop7x1 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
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
theorem wideTopDrop7x2 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6410 H))) =
    (1*z^7) * T (iter 0 1 ((Dr5410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop7x3 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr7410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr7410 H))) =
    (1*z^7) * T (iter 0 2 ((Dr5410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop8x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz7 : ((Dr4410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (21 * (Dr5220 H) + 4 * (Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=448) (by decide) (by decide))
  have eq : (448:Form k) * (z^7 * T (21 * (Dr5220 H) + 4 * (Dr6030 H))) =
    (-1596*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (11200*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (125*z^1) * (Dr8001 (T H)) +
    (-1120*z^0) * (Dr7101 (T H)) +
    (912*z^2) * (Dr7200 (T H)) +
    (-448*z^1) * (Dr6300 (T H)) +
    (56*z^0) * (Dr5400 (T H)) + z^9 * (475*z^4*T (Dr9000 H) +
    2864*z^3*T (Dr8100 H) +
    7028*z^2*T (Dr7200 H) +
    8680*z^1*T (Dr6300 H) +
    4970*z^0*T (Dr5400 H) +
    -832*z^2*T (Dr8010 H) +
    -4032*z^1*T (Dr7110 H) +
    -6272*z^0*T (Dr6210 H) +
    384*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (Pr5400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop8x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (21 * (Dr6220 H) + 4 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=16) (by decide) (by decide))
  have eq : (16:Form k) * (z^7 * T (21 * (Dr6220 H) + 4 * (Dr7030 H))) =
    (140*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (-336*z^7) * T (iter 0 0 ((Dr5410 H))) +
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
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀)))))))))) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop8x2 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0) (hz6 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (21 * (Dr7220 H) + 4 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T (21 * (Dr7220 H) + 4 * (Dr8030 H))) =
    (21*z^7) * T (iter 0 0 ((Dr7220 H))) +
    (4*z^7) * T (iter 0 0 ((Dr8030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop8x3 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (21 * (Dr8220 H) + 4 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T (21 * (Dr8220 H) + 4 * (Dr9030 H))) =
    (21*z^7) * T (iter 0 1 ((Dr7220 H))) +
    (4*z^7) * T (iter 0 0 ((Dr9030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop9x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=168) (by decide) (by decide))
  have eq : (168:Form k) * (z^7 * T (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) =
    (54*z^1) * (Dr8001 (T H)) +
    (85*z^4) * (Dr9000 (T H)) +
    (-72*z^0) * (Dr7101 (T H)) +
    (-450*z^3) * (Dr8100 (T H)) +
    (756*z^2) * (Dr7200 (T H)) +
    (-504*z^1) * (Dr6300 (T H)) +
    (126*z^0) * (Dr5400 (T H)) + z^10 * (5*z^3*T (Dr9000 H) +
    9*z^2*T (Dr8100 H) +
    -36*z^1*T (Dr7200 H) +
    -84*z^0*T (Dr6300 H) +
    -36*z^1*T (Dr8010 H) +
    -144*z^0*T (Dr7110 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr8001 h₀) _) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 h₀))))))))) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (Pr5400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop9x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (2 * (Dr5600 H) + 15 * (Dr6410 H) + 18 * (Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T (2 * (Dr5600 H) + 15 * (Dr6410 H) + 18 * (Dr7220 H))) =
    (2*z^8) * T (iter 0 2 ((Dr3600 H))) +
    (15*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (18*z^8) * T (iter 0 0 ((Dr7220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop9x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (2 * (Dr6600 H) + 15 * (Dr7410 H) + 18 * (Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T (2 * (Dr6600 H) + 15 * (Dr7410 H) + 18 * (Dr8220 H))) =
    (2*z^8) * T (iter 0 3 ((Dr3600 H))) +
    (15*z^8) * T (iter 0 2 ((Dr5410 H))) +
    (18*z^8) * T (iter 0 1 ((Dr7220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop10x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) =
    (63*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
    (20*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
    (-168*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    (-175*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
    (105*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    (-21*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (420*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
    (140*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (-385*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) + z^10 * (1*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
    14*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
    21*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
    14*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀))))))) _) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 h₀))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀))))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop10x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz7 : ((Dr4410 H))=0) (hz8 : (21 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H) + 10 * (Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^7 * T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H) + 10 * (Dr6030 H))) =
    (14*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (135*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (10*z^7) * T (iter 0 0 (21 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-5*z^7) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop10x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz8 : (21 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^7 * T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H))) =
    (14*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (135*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (10*z^7) * T (iter 0 1 (21 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-5*z^7) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop10x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz6 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H))) =
    (1*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (15*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (30*z^7) * T (iter 0 0 ((Dr7220 H))) +
    (10*z^7) * T (iter 0 0 ((Dr8030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop10x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H) + 10 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H) + 10 * (Dr9030 H))) =
    (1*z^7) * T (iter 0 3 ((Dr3600 H))) +
    (15*z^7) * T (iter 0 2 ((Dr5410 H))) +
    (30*z^7) * T (iter 0 1 ((Dr7220 H))) +
    (10*z^7) * T (iter 0 0 ((Dr9030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop11x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^5 * T ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) =
    (30*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (4*z^5) * (Dr6000 (T H)) +
    (-90*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (-6*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (60*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (-54*z^4) * (Dr5100 (T H)) +
    (45*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (150*z^3) * (Dr4200 (T H)) +
    (-140*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^9 * (1*z^2*T (Dr6000 H) +
    12*z^1*T (Dr5100 H) +
    15*z^0*T (Dr4200 H) +
    12*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr5001 h₀) _) (dvdRight (Pr6000 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (Pr4200 h₀) _)) (dvdRight (Pr3300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop11x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz7 : ((Dr4410 H))=0) (hz8 : (21 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr3600 H) + 30 * (Dr4410 H) + 90 * (Dr5220 H) + 40 * (Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=3) (by decide) (by decide))
  have eq : (3:Form k) * (z^7 * T ((Dr3600 H) + 30 * (Dr4410 H) + 90 * (Dr5220 H) + 40 * (Dr6030 H))) =
    (43*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (390*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (30*z^7) * T (iter 0 0 (21 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-20*z^7) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop11x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz8 : (21 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr4600 H) + 30 * (Dr5410 H) + 90 * (Dr6220 H) + 40 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=3) (by decide) (by decide))
  have eq : (3:Form k) * (z^7 * T ((Dr4600 H) + 30 * (Dr5410 H) + 90 * (Dr6220 H) + 40 * (Dr7030 H))) =
    (43*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (390*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (30*z^7) * T (iter 0 1 (21 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-20*z^7) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop11x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz6 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5600 H) + 30 * (Dr6410 H) + 90 * (Dr7220 H) + 40 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5600 H) + 30 * (Dr6410 H) + 90 * (Dr7220 H) + 40 * (Dr8030 H))) =
    (1*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (30*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (90*z^7) * T (iter 0 0 ((Dr7220 H))) +
    (40*z^7) * T (iter 0 0 ((Dr8030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop11x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6600 H) + 30 * (Dr7410 H) + 90 * (Dr8220 H) + 40 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6600 H) + 30 * (Dr7410 H) + 90 * (Dr8220 H) + 40 * (Dr9030 H))) =
    (1*z^7) * T (iter 0 3 ((Dr3600 H))) +
    (30*z^7) * T (iter 0 2 ((Dr5410 H))) +
    (90*z^7) * T (iter 0 1 ((Dr7220 H))) +
    (40*z^7) * T (iter 0 0 ((Dr9030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop12x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=4)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^4 * T (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) =
    (-25*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    (-3*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (60*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    (-30*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (45*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (40*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    (-15*z^4) * (Dr4100 (T H)) +
    (30*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    (-120*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (90*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    (-40*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    (-180*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    (-30*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) +
    (180*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) + z^9 * (-2*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    -5*z^0*T (Dr4100 H)) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand00122 α β hi,expand00112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr4001 h₀) _) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1310 h₀) _)) (dvdRight (Pr3110 h₀) _)) (dvdRight (Pr2120 h₀) _)) (dvdRight (Pr2210 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop12x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz8 : (21 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (3 * (Dr5410 H) + 24 * (Dr6220 H) + 8 * (Dr7030 H) + 24 * (Dr6301 H) + 72 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=84) (by decide) (by decide))
  have eq : (84:Form k) * (z^8 * T (3 * (Dr5410 H) + 24 * (Dr6220 H) + 8 * (Dr7030 H) + 24 * (Dr6301 H) + 72 * (Dr7111 H))) =
    (-1932*z^8) * T (iter 0 1 ((Dr3600 H))) +
    (-7308*z^8) * T (iter 0 0 ((Dr5410 H))) +
    (168*z^8) * T (iter 0 1 (21 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-84*z^8) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (46*z^2) * (Dr9010 (T H)) +
    (-63*z^1) * (Dr8110 (T H)) + z^9 * (17*z^5*T (DrA000 H) +
    90*z^4*T (Dr9100 H) +
    108*z^3*T (Dr8200 H) +
    -336*z^2*T (Dr7300 H) +
    -1386*z^1*T (Dr6400 H) +
    -2268*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
    102*z^2*T (Dr9001 H) +
    540*z^1*T (Dr8101 H) +
    648*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))) +
    -126*z^3*T (Dr9010 H) +
    -1008*z^2*T (Dr8110 H) +
    -3528*z^1*T (Dr7210 H) +
    -7056*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
    -756*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))))) := by
    rw [expand0000000002 α β hi,expand0000000012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9010 h₀) _)) (dvdRight (Pr8110 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop12x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz4 : ((Dr7301 H))=0) (hz6 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (3 * (Dr6410 H) + 24 * (Dr7220 H) + 8 * (Dr8030 H) + 24 * (Dr7301 H) + 72 * (Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=3) (by decide) (by decide))
  have eq : (3:Form k) * (z^8 * T (3 * (Dr6410 H) + 24 * (Dr7220 H) + 8 * (Dr8030 H) + 24 * (Dr7301 H) + 72 * (Dr8111 H))) =
    (168*z^8) * T (iter 0 2 ((Dr3600 H))) +
    (-495*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (72*z^8) * T (iter 0 0 ((Dr7220 H))) +
    (1080*z^8) * T (iter 0 0 ((Dr7301 H))) +
    (24*z^8) * T (iter 0 0 ((Dr8030 H))) +
    (-2*z^0) * (Dr9110 (T H)) + z^9 * (2*z^5*T (DrB000 H) +
    18*z^4*T (DrA100 H) +
    72*z^3*T (Dr9200 H) +
    168*z^2*T (Dr8300 H) +
    252*z^1*T (Dr7400 H) +
    252*z^0*T (Dr6500 H) +
    -4*z^3*T (DrA010 H) +
    -36*z^2*T (Dr9110 H) +
    -144*z^1*T (Dr8210 H) +
    -336*z^0*T (Dr7310 H) +
    12*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))))) +
    108*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))))) +
    432*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))))) +
    -24*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))))))) := by
    rw [expand00000000012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop12x7 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr9030 H))=0) (hz4 : ((Dr7301 H))=0) (hz5 : ((Dr9111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (3 * (Dr7410 H) + 24 * (Dr8220 H) + 8 * (Dr9030 H) + 24 * (Dr8301 H) + 72 * (Dr9111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T (3 * (Dr7410 H) + 24 * (Dr8220 H) + 8 * (Dr9030 H) + 24 * (Dr8301 H) + 72 * (Dr9111 H))) =
    (3*z^8) * T (iter 0 2 ((Dr5410 H))) +
    (24*z^8) * T (iter 0 1 ((Dr7220 H))) +
    (8*z^8) * T (iter 0 0 ((Dr9030 H))) +
    (24*z^8) * T (iter 0 1 ((Dr7301 H))) +
    (72*z^8) * T (iter 0 0 ((Dr9111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop13x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=4)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^4 * T (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))) =
    (117*z^0) * (D0033 (T H)) +
    (-16*z^0) * (D1113 (T H)) +
    (-16*z^3) * (D0003 (T H)) +
    (-12*z^2) * (D1111 (T H)) +
    (-45*z^1) * (D0113 (T H)) +
    (-162*z^1) * (D0023 (T H)) +
    (-24*z^2) * (D0013 (T H)) +
    (24*z^0) * (D0222 (T H)) +
    (162*z^0) * (D0123 (T H)) +
    (56*z^1) * (D1112 (T H)) +
    (7*z^3) * (D0111 (T H)) +
    (16*z^4) * (D0002 (T H)) +
    (-36*z^0) * (D1122 (T H)) +
    (57*z^2) * (D0022 (T H)) +
    (12*z^4) * (D0011 (T H)) +
    (-93*z^1) * (D0122 (T H)) + z^9 * (-47*z^1*T (D0000 H) +
    -55*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0033 α β hi,expand1113 α β hi,expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand0222 α β hi,expand0123 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand1122 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (P0033 h₀) _) (dvdRight (P1113 h₀) _)) (dvdRight (P0003 h₀) _)) (dvdRight (P1111 h₀) _)) (dvdRight (P0113 h₀) _)) (dvdRight (P0023 h₀) _)) (dvdRight (P0013 h₀) _)) (dvdRight (P0222 h₀) _)) (dvdRight (P0123 h₀) _)) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P0002 h₀) _)) (dvdRight (P1122 h₀) _)) (dvdRight (P0022 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop13x3 (hi : Raw.index H≤6) (hz10 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (6 * (Dr3220 H) + (Dr4030 H) + 12 * (Dr3301 H) + 36 * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^6 * T (6 * (Dr3220 H) + (Dr4030 H) + 12 * (Dr3301 H) + 36 * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) =
    (1*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-1*z^6) * T (iter 0 1 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (5*z^6) * T (iter 0 2 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop13x4 (hi : Raw.index H≤6) (hz10 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (6 * (Dr4220 H) + (Dr5030 H) + 12 * (Dr4301 H) + 36 * (Dr5111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^6 * T (6 * (Dr4220 H) + (Dr5030 H) + 12 * (Dr4301 H) + 36 * (Dr5111 H))) =
    (1*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-1*z^6) * T (iter 0 2 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (5*z^6) * T (iter 0 3 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop13x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz7 : ((Dr4410 H))=0) (hz8 : (21 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (6 * (Dr5220 H) + (Dr6030 H) + 12 * (Dr5301 H) + 36 * (Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^6 * T (6 * (Dr5220 H) + (Dr6030 H) + 12 * (Dr5301 H) + 36 * (Dr6111 H))) =
    (-26*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (-231*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (-18*z^6) * T (iter 0 0 (21 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (13*z^6) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (12*z^6) * T (iter 0 4 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop13x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz8 : (21 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (6 * (Dr6220 H) + (Dr7030 H) + 12 * (Dr6301 H) + 36 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^6 * T (6 * (Dr6220 H) + (Dr7030 H) + 12 * (Dr6301 H) + 36 * (Dr7111 H))) =
    (-26*z^6) * T (iter 0 1 ((Dr3600 H))) +
    (-231*z^6) * T (iter 0 0 ((Dr5410 H))) +
    (-18*z^6) * T (iter 0 1 (21 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (13*z^6) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (12*z^6) * T (iter 0 5 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop13x7 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz6 : ((Dr8030 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (6 * (Dr7220 H) + (Dr8030 H) + 12 * (Dr7301 H) + 36 * (Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=2) (by decide) (by decide))
  have eq : (2:Form k) * (z^6 * T (6 * (Dr7220 H) + (Dr8030 H) + 12 * (Dr7301 H) + 36 * (Dr8111 H))) =
    (-3*z^6) * T (iter 0 1 ((Dr5410 H))) +
    (-12*z^6) * T (iter 0 0 ((Dr7220 H))) +
    (-6*z^6) * T (iter 0 0 ((Dr8030 H))) +
    (1*z^6) * T (iter 0 6 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop13x8 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr9030 H))=0) (hz4 : ((Dr7301 H))=0) (hz5 : ((Dr9111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (6 * (Dr8220 H) + (Dr9030 H) + 12 * (Dr8301 H) + 36 * (Dr9111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (6 * (Dr8220 H) + (Dr9030 H) + 12 * (Dr8301 H) + 36 * (Dr9111 H))) =
    (6*z^6) * T (iter 0 1 ((Dr7220 H))) +
    (1*z^6) * T (iter 0 0 ((Dr9030 H))) +
    (12*z^6) * T (iter 0 1 ((Dr7301 H))) +
    (36*z^6) * T (iter 0 0 ((Dr9111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop14x0 (hi : Raw.index H≤6) (hz13 : (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T ((D1122 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=1320) (by decide) (by decide))
  have eq : (1320:Form k) * (z^4 * T ((D1122 H))) =
    (32*z^4) * T (iter 0 0 (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))) +
    (-138*z^0) * (D0033 (T H)) +
    (-156*z^0) * (D1113 (T H)) +
    (64*z^3) * (D0003 (T H)) +
    (213*z^2) * (D1111 (T H)) +
    (840*z^1) * (D0113 (T H)) +
    (648*z^1) * (D0023 (T H)) +
    (-564*z^2) * (D0013 (T H)) +
    (-96*z^0) * (D0222 (T H)) +
    (-648*z^0) * (D0123 (T H)) +
    (-224*z^1) * (D1112 (T H)) +
    (-468*z^3) * (D0111 (T H)) +
    (-64*z^4) * (D0002 (T H)) +
    (144*z^0) * (D1122 (T H)) +
    (-228*z^2) * (D0022 (T H)) +
    (282*z^4) * (D0011 (T H)) +
    (372*z^1) * (D0122 (T H)) + z^10 * (23*z^0*T (D0000 H)) := by
    rw [expand0033 α β hi,expand1113 α β hi,expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand0222 α β hi,expand0123 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand1122 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (P0033 h₀) _)) (dvdRight (P1113 h₀) _)) (dvdRight (P0003 h₀) _)) (dvdRight (P1111 h₀) _)) (dvdRight (P0113 h₀) _)) (dvdRight (P0023 h₀) _)) (dvdRight (P0013 h₀) _)) (dvdRight (P0222 h₀) _)) (dvdRight (P0123 h₀) _)) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P0002 h₀) _)) (dvdRight (P1122 h₀) _)) (dvdRight (P0022 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop14x4 (hi : Raw.index H≤6) (hz10 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr4220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=3360) (by decide) (by decide))
  have eq : (3360:Form k) * (z^7 * T ((Dr4220 H))) =
    (-812*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (224*z^7) * T (iter 0 2 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (51*z^2) * (Dr7001 (T H)) +
    (186*z^5) * (Dr8000 (T H)) +
    (168*z^1) * (Dr6101 (T H)) +
    (-915*z^4) * (Dr7100 (T H)) +
    (-315*z^0) * (Dr5201 (T H)) +
    (1260*z^3) * (Dr6200 (T H)) +
    (63*z^0) * (Dr3500 (T H)) +
    (-525*z^2) * (Dr5300 (T H)) + z^10 * (27*z^3*T (Dr8000 H) +
    3*z^2*T (Dr7100 H) +
    -273*z^1*T (Dr6200 H) +
    -399*z^0*T (Dr5300 H) +
    -234*z^1*T (Dr7010 H) +
    -714*z^0*T (Dr6110 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000113 α β hi,expand00000011 α β hi,expand00011111 α β hi,expand00000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr5201 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr3500 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop14x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz7 : ((Dr4410 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=18) (by decide) (by decide))
  have eq : (18:Form k) * (z^7 * T ((Dr5220 H))) =
    (-2*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (-15*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (1*z^7) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop14x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=18) (by decide) (by decide))
  have eq : (18:Form k) * (z^7 * T ((Dr6220 H))) =
    (-2*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (-15*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (1*z^7) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop14x7 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr7220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr7220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop14x8 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr8220 H))) =
    (1*z^7) * T (iter 0 1 ((Dr7220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop15x0 (hi : Raw.index H≤6) (hz13 : (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))=0) (hz14 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T ((D0222 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=124) (by decide) (by decide))
  have eq : (124:Form k) * (z^4 * T ((D0222 H))) =
    (-4*z^4) * T (iter 0 0 (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))) +
    (72*z^4) * T (iter 0 0 ((D1122 H))) +
    (-6*z^0) * (D0033 (T H)) +
    (4*z^0) * (D1113 (T H)) +
    (-8*z^3) * (D0003 (T H)) +
    (-15*z^2) * (D1111 (T H)) +
    (-12*z^1) * (D0113 (T H)) +
    (12*z^1) * (D0023 (T H)) +
    (24*z^2) * (D0013 (T H)) +
    (12*z^0) * (D0222 (T H)) +
    (-12*z^0) * (D0123 (T H)) +
    (28*z^1) * (D1112 (T H)) +
    (12*z^3) * (D0111 (T H)) +
    (8*z^4) * (D0002 (T H)) +
    (-18*z^0) * (D1122 (T H)) +
    (-18*z^2) * (D0022 (T H)) +
    (-12*z^4) * (D0011 (T H)) + z^10 * (1*z^0*T (D0000 H)) := by
    rw [expand0033 α β hi,expand1113 α β hi,expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand0222 α β hi,expand0123 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand1122 α β hi,expand0022 α β hi,expand0011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (P0033 h₀) _)) (dvdRight (P1113 h₀) _)) (dvdRight (P0003 h₀) _)) (dvdRight (P1111 h₀) _)) (dvdRight (P0113 h₀) _)) (dvdRight (P0023 h₀) _)) (dvdRight (P0013 h₀) _)) (dvdRight (P0222 h₀) _)) (dvdRight (P0123 h₀) _)) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P0002 h₀) _)) (dvdRight (P1122 h₀) _)) (dvdRight (P0022 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop15x4 (hi : Raw.index H≤6) (hz10 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0) (hz14 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=2100) (by decide) (by decide))
  have eq : (2100:Form k) * (z^7 * T ((Dr5030 H))) =
    (-854*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (308*z^7) * T (iter 0 2 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (-4620*z^7) * T (iter 0 4 ((D1122 H))) +
    (-183*z^2) * (Dr7001 (T H)) +
    (162*z^5) * (Dr8000 (T H)) +
    (756*z^1) * (Dr6101 (T H)) +
    (-555*z^4) * (Dr7100 (T H)) +
    (-630*z^0) * (Dr5201 (T H)) +
    (420*z^3) * (Dr6200 (T H)) +
    (21*z^0) * (Dr3500 (T H)) + z^10 * (9*z^3*T (Dr8000 H) +
    -99*z^2*T (Dr7100 H) +
    -441*z^1*T (Dr6200 H) +
    -483*z^0*T (Dr5300 H) +
    -228*z^1*T (Dr7010 H) +
    -588*z^0*T (Dr6110 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000113 α β hi,expand00000011 α β hi,expand00011111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr5201 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr3500 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop15x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz7 : ((Dr4410 H))=0) (hz8 : (21 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^7 * T ((Dr6030 H))) =
    (14*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (105*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (6*z^7) * T (iter 0 0 (21 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-7*z^7) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop15x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz8 : (21 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^7 * T ((Dr7030 H))) =
    (14*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (105*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (6*z^7) * T (iter 0 1 (21 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (-7*z^7) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop15x7 (hi : Raw.index H≤6) (hz6 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr8030 H))) =
    (1*z^7) * T (iter 0 0 ((Dr8030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop15x8 (hi : Raw.index H≤6) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr9030 H))) =
    (1*z^7) * T (iter 0 0 ((Dr9030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop16x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T ((Dr0600 H) + 45 * (Dr1410 H) + 180 * (Dr2220 H) + 40 * (Dr3030 H) + 180 * (Dr2301 H) + 360 * (Dr3111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=2) (by decide) (by decide))
  have eq : (2:Form k) * (z^5 * T ((Dr0600 H) + 45 * (Dr1410 H) + 180 * (Dr2220 H) + 40 * (Dr3030 H) + 180 * (Dr2301 H) + 360 * (Dr3111 H))) =
    (-27*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (2*z^5) * (Dr6000 (T H)) +
    (60*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (-9*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-30*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (60*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
    (-45*z^4) * (Dr5100 (T H)) +
    (90*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (30*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    (180*z^3) * (Dr4200 (T H)) +
    (-220*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-240*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) +
    (-60*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
    (-30*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))) +
    (240*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))) + z^10 * (-1*z^1*T (Dr6000 H) +
    -3*z^0*T (Dr5100 H)) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000002 α β hi,expand000001 α β hi,expand001111 α β hi,expand000022 α β hi,expand000011 α β hi,expand000111 α β hi,expand000012 α β hi,expand001112 α β hi,expand000122 α β hi,expand000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr5001 h₀) _) (dvdRight (Pr6000 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀)))))) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀)))))) _)) (dvdRight (Pr4200 h₀) _)) (dvdRight (Pr3300 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 2 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 2 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀)))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop16x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz8 : (21 * (Dr5220 H) + 4 * (Dr6030 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr4600 H) + 45 * (Dr5410 H) + 180 * (Dr6220 H) + 40 * (Dr7030 H) + 180 * (Dr6301 H) + 360 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^8 * T ((Dr4600 H) + 45 * (Dr5410 H) + 180 * (Dr6220 H) + 40 * (Dr7030 H) + 180 * (Dr6301 H) + 360 * (Dr7111 H))) =
    (52*z^8) * T (iter 0 1 ((Dr3600 H))) +
    (-3408*z^8) * T (iter 0 0 ((Dr5410 H))) +
    (48*z^8) * T (iter 0 1 (21 * (Dr5220 H) + 4 * (Dr6030 H))) +
    (112*z^8) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (96*z^8) * T (iter 0 5 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (-70*z^1) * (Dr9001 (T H)) +
    (180*z^0) * (Dr8101 (T H)) +
    (70*z^2) * (Dr9010 (T H)) +
    (-63*z^2) * (Dr8200 (T H)) +
    (-144*z^1) * (Dr8110 (T H)) +
    (72*z^0) * (Dr7210 (T H)) + z^10 * (-45*z^4*T (DrA000 H) +
    -288*z^3*T (Dr9100 H) +
    -756*z^2*T (Dr8200 H) +
    -1008*z^1*T (Dr7300 H) +
    -630*z^0*T (Dr6400 H) +
    108*z^2*T (Dr9010 H) +
    576*z^1*T (Dr8110 H) +
    1008*z^0*T (Dr7210 H) +
    12*z^1*T (Dr9001 H) +
    108*z^0*T (Dr8101 H) +
    -36*z^0*T (Dr8020 H)) := by
    rw [expand0000000003 α β hi,expand0000000013 α β hi,expand0000000002 α β hi,expand0000000011 α β hi,expand0000000012 α β hi,expand0000000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀)))))))))) _)) (dvdRight (Pr9010 h₀) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr8110 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop16x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz4 : ((Dr7301 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr5600 H) + 45 * (Dr6410 H) + 180 * (Dr7220 H) + 40 * (Dr8030 H) + 180 * (Dr7301 H) + 360 * (Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr5600 H) + 45 * (Dr6410 H) + 180 * (Dr7220 H) + 40 * (Dr8030 H) + 180 * (Dr7301 H) + 360 * (Dr8111 H))) =
    (1*z^8) * T (iter 0 2 ((Dr3600 H))) +
    (30*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (60*z^8) * T (iter 0 0 ((Dr7220 H))) +
    (60*z^8) * T (iter 0 0 ((Dr7301 H))) +
    (5*z^8) * T (iter 0 6 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop16x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr9030 H))=0) (hz4 : ((Dr7301 H))=0) (hz5 : ((Dr9111 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr6600 H) + 45 * (Dr7410 H) + 180 * (Dr8220 H) + 40 * (Dr9030 H) + 180 * (Dr8301 H) + 360 * (Dr9111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr6600 H) + 45 * (Dr7410 H) + 180 * (Dr8220 H) + 40 * (Dr9030 H) + 180 * (Dr8301 H) + 360 * (Dr9111 H))) =
    (1*z^8) * T (iter 0 3 ((Dr3600 H))) +
    (45*z^8) * T (iter 0 2 ((Dr5410 H))) +
    (180*z^8) * T (iter 0 1 ((Dr7220 H))) +
    (40*z^8) * T (iter 0 0 ((Dr9030 H))) +
    (180*z^8) * T (iter 0 1 ((Dr7301 H))) +
    (360*z^8) * T (iter 0 0 ((Dr9111 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideTopDrop17x0 (hi : Raw.index H≤6) (hz13 : (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))=0) (hz14 : ((D1122 H))=0) (hz15 : ((D0222 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T ((D1113 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=4)
  apply strip_unit (small_unit (n:=18) (by decide) (by decide))
  have eq : (18:Form k) * (z^4 * T ((D1113 H))) =
    (1*z^4) * T (iter 0 0 (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))) +
    (-6*z^4) * T (iter 0 0 ((D1122 H))) +
    (7*z^4) * T (iter 0 0 ((D0222 H))) +
    (3*z^0) * (D0033 (T H)) +
    (1*z^0) * (D1113 (T H)) +
    (-1*z^3) * (D0003 (T H)) +
    (-3*z^1) * (D0113 (T H)) +
    (-3*z^1) * (D0023 (T H)) +
    (3*z^0) * (D0123 (T H)) +
    (-1*z^1) * (D1112 (T H)) +
    (1*z^3) * (D0111 (T H)) +
    (1*z^4) * (D0002 (T H)) + z^9 * (-1*z^1*T (D0000 H) +
    -1*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0033 α β hi,expand1113 α β hi,expand0003 α β hi,expand0113 α β hi,expand0023 α β hi,expand0123 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (P0033 h₀) _)) (dvdRight (P1113 h₀) _)) (dvdRight (P0003 h₀) _)) (dvdRight (P0113 h₀) _)) (dvdRight (P0023 h₀) _)) (dvdRight (P0123 h₀) _)) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P0002 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop17x3 (hi : Raw.index H≤6) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz14 : ((D1122 H))=0) (hz15 : ((D0222 H))=0) (hz16 : ((Dr0600 H) + 45 * (Dr1410 H) + 180 * (Dr2220 H) + 40 * (Dr3030 H) + 180 * (Dr2301 H) + 360 * (Dr3111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr3301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=60) (by decide) (by decide))
  have eq : (60:Form k) * (z^6 * T ((Dr3301 H))) =
    (-1*z^6) * T (iter 0 1 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (-5*z^6) * T (iter 0 2 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (30*z^6) * T (iter 0 3 ((D1122 H))) +
    (40*z^6) * T (iter 0 3 ((D0222 H))) +
    (1*z^6) * T (iter 0 1 ((Dr0600 H) + 45 * (Dr1410 H) + 180 * (Dr2220 H) + 40 * (Dr3030 H) + 180 * (Dr2301 H) + 360 * (Dr3111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop17x4 (hi : Raw.index H≤6) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz14 : ((D1122 H))=0) (hz15 : ((D0222 H))=0) (hz16 : ((Dr0600 H) + 45 * (Dr1410 H) + 180 * (Dr2220 H) + 40 * (Dr3030 H) + 180 * (Dr2301 H) + 360 * (Dr3111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr4301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=60) (by decide) (by decide))
  have eq : (60:Form k) * (z^6 * T ((Dr4301 H))) =
    (-1*z^6) * T (iter 0 2 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (-5*z^6) * T (iter 0 3 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (30*z^6) * T (iter 0 4 ((D1122 H))) +
    (40*z^6) * T (iter 0 4 ((D0222 H))) +
    (1*z^6) * T (iter 0 2 ((Dr0600 H) + 45 * (Dr1410 H) + 180 * (Dr2220 H) + 40 * (Dr3030 H) + 180 * (Dr2301 H) + 360 * (Dr3111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop17x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz7 : ((Dr4410 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz16 : ((Dr0600 H) + 45 * (Dr1410 H) + 180 * (Dr2220 H) + 40 * (Dr3030 H) + 180 * (Dr2301 H) + 360 * (Dr3111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr5301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=180) (by decide) (by decide))
  have eq : (180:Form k) * (z^6 * T ((Dr5301 H))) =
    (17*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (60*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (-10*z^6) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (-15*z^6) * T (iter 0 4 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (3*z^6) * T (iter 0 3 ((Dr0600 H) + 45 * (Dr1410 H) + 180 * (Dr2220 H) + 40 * (Dr3030 H) + 180 * (Dr2301 H) + 360 * (Dr3111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop17x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz9 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz16 : ((Dr0600 H) + 45 * (Dr1410 H) + 180 * (Dr2220 H) + 40 * (Dr3030 H) + 180 * (Dr2301 H) + 360 * (Dr3111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr6301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=180) (by decide) (by decide))
  have eq : (180:Form k) * (z^6 * T ((Dr6301 H))) =
    (17*z^6) * T (iter 0 1 ((Dr3600 H))) +
    (60*z^6) * T (iter 0 0 ((Dr5410 H))) +
    (-10*z^6) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (-15*z^6) * T (iter 0 5 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (3*z^6) * T (iter 0 4 ((Dr0600 H) + 45 * (Dr1410 H) + 180 * (Dr2220 H) + 40 * (Dr3030 H) + 180 * (Dr2301 H) + 360 * (Dr3111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop17x7 (hi : Raw.index H≤6) (hz4 : ((Dr7301 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr7301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7301 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7301 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop17x8 (hi : Raw.index H≤6) (hz4 : ((Dr7301 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr8301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr8301 H))) =
    (1*z^6) * T (iter 0 1 ((Dr7301 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop18x0 (hi : Raw.index H≤6) (hz13 : (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))=0) (hz14 : ((D1122 H))=0) (hz15 : ((D0222 H))=0) (hz17 : ((D1113 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-3) ∣ T ((D0033 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=3)
  apply strip_unit (small_unit (n:=216) (by decide) (by decide))
  have eq : (216:Form k) * (z^3 * T ((D0033 H))) =
    (-8*z^3) * T (iter 0 0 (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))) +
    (24*z^3) * T (iter 0 0 ((D1122 H))) +
    (-24*z^3) * T (iter 0 0 ((D0222 H))) +
    (72*z^3) * T (iter 0 0 ((D1113 H))) +
    (-4*z^2) * (D0003 (T H)) +
    (3*z^1) * (D1111 (T H)) +
    (-12*z^0) * (D0113 (T H)) +
    (-12*z^0) * (D0023 (T H)) +
    (24*z^1) * (D0013 (T H)) +
    (-4*z^0) * (D1112 (T H)) +
    (-12*z^2) * (D0111 (T H)) +
    (4*z^3) * (D0002 (T H)) +
    (18*z^1) * (D0022 (T H)) +
    (6*z^3) * (D0011 (T H)) +
    (-12*z^0) * (D0122 (T H)) +
    (36*z^1) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-36*z^2) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) + z^9 * (1*z^0*T (D0000 H)) := by
    rw [expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi,expand0012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz17];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (P0003 h₀) _)) (dvdRight (P1111 h₀) _)) (dvdRight (P0113 h₀) _)) (dvdRight (P0023 h₀) _)) (dvdRight (P0013 h₀) _)) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P0002 h₀) _)) (dvdRight (P0022 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀)))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTopDrop19x0 (hi : Raw.index H≤6) (hz12 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz13 : (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))=0) (hz14 : ((D1122 H))=0) (hz15 : ((D0222 H))=0) (hz17 : ((D1113 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T ((pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=1080) (by decide) (by decide))
  have eq : (1080:Form k) * (z^4 * T ((pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) =
    (-10*z^4) * T (iter 0 0 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (-40*z^4) * T (iter 0 1 (6 * (D1122 H) + (D0222 H) + 12 * (D1113 H) + 36 * (D0123 H))) +
    (120*z^4) * T (iter 0 1 ((D1122 H))) +
    (-120*z^4) * T (iter 0 1 ((D0222 H))) +
    (360*z^4) * T (iter 0 1 ((D1113 H))) +
    (-45*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    (-3*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (-60*z^0) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
    (180*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    (-90*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (60*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (60*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    (-15*z^4) * (Dr4100 (T H)) +
    (120*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    (-180*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (120*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    (-60*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    (-360*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    (-90*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) +
    (360*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) + z^10 * (3*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand00122 α β hi,expand00112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz17];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀))))) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1310 h₀) _)) (dvdRight (Pr3110 h₀) _)) (dvdRight (Pr2120 h₀) _)) (dvdRight (Pr2210 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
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

theorem Trace.widePair (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤12) (hs : topSlope H≤14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1635910)
    (hq10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < 1849776)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 3) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 2 (pd 3 (pd 3 H)))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 10 - 4) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 3 (pd 3 (pd 3 H)))) := by
  have hz0 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 H)))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 H))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 H)
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 2 H)))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 2 H))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 2 H)
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 2 (pd 2 H)))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 2 (pd 2 H))
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 (pd 2 H)
    have ht10 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 2 (pd 2 (pd 2 H)))
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 (pd 2 (pd 2 H))
    have ht10 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 (pd 2 H)
    have ht11 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 3 H)))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 3 H))
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 3 H)
    have ht10 := weightedTotalDegree_pderiv_le_sub Bevel.slope 3 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 2 (pd 3 H)))
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 2 (pd 3 H))
    have ht10 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 (pd 3 H)
    have ht11 := weightedTotalDegree_pderiv_le_sub Bevel.slope 3 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) 11 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=9) ((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 8 0 (by decide) (μ:=μ)
      (fun i => wideTopDrop6x0 _ _ hu.le hz0 hz1 hz2 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop6x0 _ _ hu.le hz0 hz1 hz2 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop6x1 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideTopDrop7x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop7x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop7x1 _ _ hu.le hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop7x2 _ _ hu.le hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop7x3 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 21).plus ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0)).times 4))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideTopDrop8x0 _ _ hu.le hz0 hz7 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop8x0 _ _ hu.le hz0 hz7 (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((21) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop8x1 _ _ hu.le hz0 hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop8x2 _ _ hu.le hz2 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop8x3 _ _ hu.le hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0)).times 2).plus ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)).times 15)).plus ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 18))
    have hv := τ.collectWide g hh hu hx hn 10 7 1 (by decide) (μ:=μ)
      (fun i => wideTopDrop9x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop9x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (15) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (18) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop9x2 _ _ hu.le hz0 hz1 hz2 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop9x3 _ _ hu.le hz0 hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 30)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0)).times 10))
    have hv := τ.collectWide g hh hu hx hn 10 6 1 (by decide) (μ:=μ)
      (fun i => wideTopDrop10x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop10x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 6≤t
        · have he : iter 0 6 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop10x2 _ _ hu.le hz0 hz7 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop10x3 _ _ hu.le hz0 hz1 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop10x4 _ _ hu.le hz0 hz1 hz2 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop10x5 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz11 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) 6 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0)).times 30)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0)).times 90)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0)).times 40))
    have hv := τ.collectWide g hh hu hx hn 9 5 2 (by decide) (μ:=μ)
      (fun i => wideTopDrop11x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop11x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop11x3 _ _ hu.le hz0 hz7 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop11x4 _ _ hu.le hz0 hz1 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop11x5 _ _ hu.le hz0 hz1 hz2 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop11x6 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz12 : ((3) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (8) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((3) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (8) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1)).times 3).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0)).times 24)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0)).times 8)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 3).step 1).step 1).step 1).step 0)).times 24)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 3).step 2).step 1).step 0).step 0)).times 72))
    have hv := τ.collectWide g hh hu hx hn 9 4 4 (by decide) (μ:=μ)
      (fun i => wideTopDrop12x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤4
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop12x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((3) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (8) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 5≤t := by omega
        have hhi : t≤7 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop12x5 _ _ hu.le hz0 hz1 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop12x6 _ _ hu.le hz0 hz1 hz2 hz4 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop12x7 _ _ hu.le hz1 hz2 hz3 hz4 hz5 (hp i).divides)
    have ht := τ.tight
    omega
  have hz13 : ((6) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (12) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (36) * (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((6) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (12) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (36) * (pd 0 (pd 1 (pd 2 (pd 3 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((((HugeStep.base (n:=2) (((((HugeStep.start hu hb).step 2).step 2).step 1).step 1)).times 6).plus (HugeStep.base (n:=2) (((((HugeStep.start hu hb).step 2).step 2).step 2).step 0))).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu hb).step 3).step 1).step 1).step 1)).times 12)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu hb).step 3).step 2).step 1).step 0)).times 36))
    have hv := τ.collectWide g hh hu hx hn 9 4 2 (by decide) (μ:=μ)
      (fun i => wideTopDrop13x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop13x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 9≤t
        · have he : iter 0 9 ((6) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (12) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (36) * (pd 0 (pd 1 (pd 2 (pd 3 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop13x3 _ _ hu.le hz10 hz11 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop13x4 _ _ hu.le hz10 hz11 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop13x5 _ _ hu.le hz0 hz7 hz8 hz9 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop13x6 _ _ hu.le hz0 hz1 hz8 hz9 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop13x7 _ _ hu.le hz1 hz2 hz6 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop13x8 _ _ hu.le hz2 hz3 hz4 hz5 (hp i).divides)
    have ht := τ.tight
    omega
  have hz14 : ((pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 2 (pd 2 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=2) (((((HugeStep.start hu hb).step 2).step 2).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 10 4 3 (by decide) (μ:=μ)
      (fun i => wideTopDrop14x0 _ _ hu.le hz13 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop14x0 _ _ hu.le hz13 (hp i).divides) t)
        by_cases hupp : 9≤t
        · have he : iter 0 9 ((pd 1 (pd 1 (pd 2 (pd 2 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop14x4 _ _ hu.le hz10 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop14x5 _ _ hu.le hz0 hz7 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop14x6 _ _ hu.le hz0 hz1 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop14x7 _ _ hu.le hz2 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop14x8 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz15 : ((pd 0 (pd 2 (pd 2 (pd 2 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 2 (pd 2 (pd 2 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=2) (((((HugeStep.start hu hb).step 2).step 2).step 2).step 0))
    have hv := τ.collectWide g hh hu hx hn 10 4 3 (by decide) (μ:=μ)
      (fun i => wideTopDrop15x0 _ _ hu.le hz13 hz14 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop15x0 _ _ hu.le hz13 hz14 (hp i).divides) t)
        by_cases hupp : 9≤t
        · have he : iter 0 9 ((pd 0 (pd 2 (pd 2 (pd 2 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop15x4 _ _ hu.le hz10 hz11 hz14 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop15x5 _ _ hu.le hz0 hz7 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop15x6 _ _ hu.le hz0 hz1 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop15x7 _ _ hu.le hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop15x8 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz16 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (180) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) + (180) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (360) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (180) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) + (180) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (360) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) 6 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0)).times 45)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0)).times 180)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0)).times 40)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0)).times 180)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0)).times 360))
    have hv := τ.collectWide g hh hu hx hn 10 5 3 (by decide) (μ:=μ)
      (fun i => wideTopDrop16x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop16x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (180) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) + (180) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (360) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop16x4 _ _ hu.le hz0 hz1 hz8 hz9 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop16x5 _ _ hu.le hz0 hz1 hz2 hz4 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop16x6 _ _ hu.le hz0 hz1 hz2 hz3 hz4 hz5 (hp i).divides)
    have ht := τ.tight
    omega
  have hz17 : ((pd 1 (pd 1 (pd 1 (pd 3 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 3 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=2) (((((HugeStep.start hu hb).step 3).step 1).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 9 4 2 (by decide) (μ:=μ)
      (fun i => wideTopDrop17x0 _ _ hu.le hz13 hz14 hz15 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTopDrop17x0 _ _ hu.le hz13 hz14 hz15 (hp i).divides) t)
        by_cases hupp : 9≤t
        · have he : iter 0 9 ((pd 1 (pd 1 (pd 1 (pd 3 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop17x3 _ _ hu.le hz11 hz12 hz14 hz15 hz16 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop17x4 _ _ hu.le hz11 hz12 hz14 hz15 hz16 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop17x5 _ _ hu.le hz0 hz7 hz9 hz12 hz16 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop17x6 _ _ hu.le hz0 hz1 hz9 hz12 hz16 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop17x7 _ _ hu.le hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTopDrop17x8 _ _ hu.le hz4 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => wideTopDrop18x0 _ _ hu.le hz13 hz14 hz15 hz17 (hp i).divides,fun i => wideTopDrop19x0 _ _ hu.le hz12 hz13 hz14 hz15 hz17 (hp i).divides⟩

end Aster71.Swell
end
end SpotBalance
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
local notation "dvdRight" => dvd_mul_of_dvd_right
local notation "dvdLeft" => dvd_mul_of_dvd_left
local notation "dvdAdd" => dvd_add
local notation "divPart" => partial_local
local notation "powDvd" => pow_dvd_pow
local notation "natLiteral" => Nat.cast_ofNat
local notation "Pr6000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q)))))
local notation "Pr7000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q))))))
local notation "Pr8000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q)))))))
local notation "Pr9001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))))
local notation "Pr8100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))))
local notation "Pr8200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))))
local notation "Pr8001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))))
local notation "Pr7100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))))
local notation "Pr7200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))))
local notation "Pr7300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))))
local notation "Pr7101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))))
local notation "Pr7001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))
local notation "Pr6100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))
local notation "Pr6200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))
local notation "Pr6300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))))
local notation "Pr6101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))))
local notation "Pr6001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))
local notation "Pr5100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))
local notation "Pr5200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))
local notation "Pr5300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr5400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))))
local notation "Pr5101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))
local notation "Pr5001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))
local notation "Pr4200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))
local notation "Pr4300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr4400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr4201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))))
local notation "Pr4101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))
local notation "Pr4002" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 (divPart 3 q)))))
local notation "Pr3400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr3201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))))
local notation "Pr2400" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr2500" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr1500" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr0600" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Dr6000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))
local notation "Dr7000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))
local notation "Dr8000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))
local notation "Dr9000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))
local notation "DrA000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))))
local notation "Dr9100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))))
local notation "Dr9030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))))
local notation "Dr9001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))))
local notation "Dr8100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))
local notation "Dr8200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))))
local notation "Dr8300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr8220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))))
local notation "Dr8110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))))
local notation "Dr8010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))
local notation "Dr8030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))))
local notation "Dr8001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))))
local notation "Dr7100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))
local notation "Dr7200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))
local notation "Dr7300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr7410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))))
local notation "Dr7210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr7220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))))
local notation "Dr7110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))
local notation "Dr7101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))))
local notation "Dr7010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))
local notation "Dr7030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))
local notation "Dr7001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))
local notation "Dr6100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))
local notation "Dr6200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))
local notation "Dr6300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr6400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr6600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr6410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr6210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr6220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))
local notation "Dr6110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))
local notation "Dr6101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))
local notation "Dr6010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))
local notation "Dr6030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))
local notation "Dr6001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))
local notation "Dr5100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))
local notation "Dr5200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))
local notation "Dr5300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr5400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr5600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr5410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr5220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr5101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))
local notation "Dr5010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))
local notation "Dr5030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))
local notation "Dr5001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))
local notation "Dr4200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))
local notation "Dr4300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr4400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr4600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr4101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))
local notation "Dr4002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q)))))
local notation "Dr3400" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr3600" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr3410" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr3220" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))
local notation "Dr3201" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q)))))
local notation "Dr3030" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))
local notation "Dr2400" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))
local notation "Dr2600" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr2410" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))
local notation "Dr2220" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))
local notation "Dr1500" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))
local notation "Dr1600" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr1410" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))
local notation "Dr0600" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))
local notation "D1122" q:max => pd 1 (pd 1 (pd 2 (pd 2 q)))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α

theorem wideMidDrop4x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^8 * T ((Dr8030 H))) =
    (28*z^8) * T (iter 0 2 ((Dr3600 H))) +
    (-420*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (336*z^8) * T (iter 0 0 ((Dr7220 H))) +
    (-1*z^0) * (Dr8300 (T H)) + z^9 * (1*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) +
    8*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))))) +
    28*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))) +
    56*z^2*T (Dr8300 H) +
    70*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    56*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    -6*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))))) +
    -48*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))) +
    -168*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
    -336*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) +
    12*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) +
    96*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
    rw [expand00000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀))))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop4x1 (hi : Raw.index H≤6) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr9030 H))) =
    (1*z^8) * T (iter 0 0 ((Dr9030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop5x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=3024) (by decide) (by decide))
  have eq : (3024:Form k) * (z^8 * T ((Dr6220 H))) =
    (-3066*z^8) * T (iter 0 1 ((Dr3600 H))) +
    (16380*z^8) * T (iter 0 0 ((Dr5410 H))) +
    (74*z^1) * (Dr9001 (T H)) +
    (-747*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))))) +
    (756*z^2) * (Dr8200 (T H)) +
    (-504*z^1) * (Dr7300 (T H)) +
    (126*z^0) * (Dr6400 (T H)) + z^10 * (295*z^4*T (DrA000 H) +
    2034*z^3*T (Dr9100 H) +
    5778*z^2*T (Dr8200 H) +
    8400*z^1*T (Dr7300 H) +
    5796*z^0*T (Dr6400 H) +
    -486*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
    -2880*z^1*T (Dr8110 H) +
    -5544*z^0*T (Dr7210 H)) := by
    rw [expand0000000003 α β hi,expand0000000013 α β hi,expand0000000011 α β hi,expand0000000111 α β hi,expand0000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀)))))))))) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop5x1 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr7220 H))) =
    (1*z^8) * T (iter 0 0 ((Dr7220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop5x2 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr8220 H))) =
    (1*z^8) * T (iter 0 1 ((Dr7220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop6x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1344) (by decide) (by decide))
  have eq : (1344:Form k) * (z^7 * T ((Dr5220 H))) =
    (420*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (93*z^1) * (Dr8001 (T H)) +
    (-96*z^0) * (Dr7101 (T H)) +
    (-160*z^3) * (Dr8100 (T H)) +
    (336*z^2) * (Dr7200 (T H)) +
    (-224*z^1) * (Dr6300 (T H)) +
    (56*z^0) * (Dr5400 (T H)) + z^9 * (-5*z^4*T (Dr9000 H) +
    -80*z^3*T (Dr8100 H) +
    -364*z^2*T (Dr7200 H) +
    -728*z^1*T (Dr6300 H) +
    -630*z^0*T (Dr5400 H) +
    -64*z^2*T (Dr8010 H) +
    -320*z^1*T (Dr7110 H) +
    -448*z^0*T (Dr6210 H)) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (Pr5400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop6x1 (hi : Raw.index H≤6) (hz5 : ((Dr6220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr6220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop6x2 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr7220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr7220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop6x3 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr8220 H))) =
    (1*z^7) * T (iter 0 1 ((Dr7220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop7x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz6 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=112) (by decide) (by decide))
  have eq : (112:Form k) * (z^7 * T ((Dr6030 H))) =
    (14*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (-504*z^7) * T (iter 0 0 ((Dr5220 H))) +
    (12*z^1) * (Dr8001 (T H)) +
    (-24*z^0) * (Dr7101 (T H)) +
    (-15*z^3) * (Dr8100 (T H)) +
    (36*z^2) * (Dr7200 (T H)) +
    (-14*z^1) * (Dr6300 (T H)) + z^9 * (5*z^4*T (Dr9000 H) +
    24*z^3*T (Dr8100 H) +
    42*z^2*T (Dr7200 H) +
    28*z^1*T (Dr6300 H) +
    -18*z^2*T (Dr8010 H) +
    -72*z^1*T (Dr7110 H) +
    -84*z^0*T (Dr6210 H) +
    24*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop7x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz5 : ((Dr6220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=64) (by decide) (by decide))
  have eq : (64:Form k) * (z^7 * T ((Dr7030 H))) =
    (140*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (-336*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (-336*z^7) * T (iter 0 0 ((Dr6220 H))) +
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
    12*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀)))))))))) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop7x2 (hi : Raw.index H≤6) (hz4 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr8030 H))) =
    (1*z^7) * T (iter 0 0 ((Dr8030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop7x3 (hi : Raw.index H≤6) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr9030 H))) =
    (1*z^7) * T (iter 0 0 ((Dr9030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop8x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr2600 H) + 5 * (Dr3410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^7 * T ((Dr2600 H) + 5 * (Dr3410 H))) =
    (2*z^2) * (Dr7001 (T H)) +
    (13*z^5) * (Dr8000 (T H)) +
    (-70*z^4) * (Dr7100 (T H)) +
    (140*z^3) * (Dr6200 (T H)) +
    (-14*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    (-140*z^2) * (Dr5300 (T H)) +
    (70*z^1) * (Dr4400 (T H)) + z^10 * (-1*z^3*T (Dr8000 H) +
    -6*z^2*T (Dr7100 H) +
    -14*z^1*T (Dr6200 H) +
    -14*z^0*T (Dr5300 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00011111 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr7001 h₀) _) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))))) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr4400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop8x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz6 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr3600 H) + 5 * (Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  have eq : (504:Form k) * (z^7 * T ((Dr3600 H) + 5 * (Dr4410 H))) =
    (168*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (-3024*z^7) * T (iter 0 0 ((Dr5220 H))) +
    (54*z^1) * (Dr8001 (T H)) +
    (85*z^4) * (Dr9000 (T H)) +
    (-72*z^0) * (Dr7101 (T H)) +
    (-450*z^3) * (Dr8100 (T H)) +
    (756*z^2) * (Dr7200 (T H)) +
    (-504*z^1) * (Dr6300 (T H)) +
    (126*z^0) * (Dr5400 (T H)) + z^10 * (5*z^3*T (Dr9000 H) +
    9*z^2*T (Dr8100 H) +
    -36*z^1*T (Dr7200 H) +
    -84*z^0*T (Dr6300 H) +
    -36*z^1*T (Dr8010 H) +
    -144*z^0*T (Dr7110 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 h₀))))))))) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (Pr5400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop8x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr4600 H) + 5 * (Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr4600 H) + 5 * (Dr5410 H))) =
    (1*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (5*z^7) * T (iter 0 0 ((Dr5410 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop8x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr5600 H) + 5 * (Dr6410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5600 H) + 5 * (Dr6410 H))) =
    (1*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (5*z^7) * T (iter 0 1 ((Dr5410 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop8x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr6600 H) + 5 * (Dr7410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6600 H) + 5 * (Dr7410 H))) =
    (1*z^7) * T (iter 0 3 ((Dr3600 H))) +
    (5*z^7) * T (iter 0 2 ((Dr5410 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop9x0 (hi : Raw.index H≤6) (hz8 : ((Dr2600 H) + 5 * (Dr3410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^7 * T ((Dr5030 H))) =
    (14*z^7) * T (iter 0 0 ((Dr2600 H) + 5 * (Dr3410 H))) +
    (8*z^2) * (Dr7001 (T H)) +
    (-4*z^5) * (Dr8000 (T H)) +
    (-28*z^1) * (Dr6101 (T H)) +
    (10*z^4) * (Dr7100 (T H)) +
    (21*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
    (-7*z^2) * (Dr5300 (T H)) + z^10 * (4*z^2*T (Dr7100 H) +
    14*z^1*T (Dr6200 H) +
    14*z^0*T (Dr5300 H) +
    6*z^1*T (Dr7010 H) +
    14*z^0*T (Dr6110 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000113 α β hi,expand00000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀)))))))) _)) (dvdRight (Pr5300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop9x1 (hi : Raw.index H≤6) (hz7 : ((Dr6030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6030 H))) =
    (1*z^7) * T (iter 0 0 ((Dr6030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop9x2 (hi : Raw.index H≤6) (hz7 : ((Dr6030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr7030 H))) =
    (1*z^7) * T (iter 0 1 ((Dr6030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop9x3 (hi : Raw.index H≤6) (hz4 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr8030 H))) =
    (1*z^7) * T (iter 0 0 ((Dr8030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop9x4 (hi : Raw.index H≤6) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr9030 H))) =
    (1*z^7) * T (iter 0 0 ((Dr9030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop10x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) =
    (28*z^2) * (Dr6001 (T H)) +
    (16*z^5) * (Dr7000 (T H)) +
    (-42*z^1) * (Dr5101 (T H)) +
    (-112*z^4) * (Dr6100 (T H)) +
    (210*z^3) * (Dr5200 (T H)) +
    (35*z^1) * (Dr3400 (T H)) +
    (-140*z^2) * (Dr4300 (T H)) + z^9 * (5*z^3*T (Dr7000 H) +
    7*z^2*T (Dr6100 H) +
    -21*z^1*T (Dr5200 H) +
    -35*z^0*T (Dr4300 H) +
    -28*z^1*T (Dr6010 H) +
    -84*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr6001 h₀) _) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr4300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop10x1 (hi : Raw.index H≤6) (hz8 : ((Dr2600 H) + 5 * (Dr3410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr2600 H) + 15 * (Dr3410 H) + 30 * (Dr4220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^6 * T ((Dr2600 H) + 15 * (Dr3410 H) + 30 * (Dr4220 H))) =
    (-56*z^6) * T (iter 0 0 ((Dr2600 H) + 5 * (Dr3410 H))) +
    (40*z^1) * (Dr7001 (T H)) +
    (41*z^4) * (Dr8000 (T H)) +
    (-56*z^0) * (Dr6101 (T H)) +
    (-240*z^3) * (Dr7100 (T H)) +
    (420*z^2) * (Dr6200 (T H)) +
    (-280*z^1) * (Dr5300 (T H)) +
    (70*z^0) * (Dr4400 (T H)) + z^9 * (5*z^3*T (Dr8000 H) +
    8*z^2*T (Dr7100 H) +
    -28*z^1*T (Dr6200 H) +
    -56*z^0*T (Dr5300 H) +
    -32*z^1*T (Dr7010 H) +
    -112*z^0*T (Dr6110 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr4400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop10x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz6 : ((Dr5220 H))=0) (hz8 : ((Dr2600 H) + 5 * (Dr3410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H))) =
    (-2*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (30*z^6) * T (iter 0 0 ((Dr5220 H))) +
    (3*z^6) * T (iter 0 1 ((Dr2600 H) + 5 * (Dr3410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop10x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz5 : ((Dr6220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H))) =
    (1*z^6) * T (iter 0 1 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 0 ((Dr5410 H))) +
    (30*z^6) * T (iter 0 0 ((Dr6220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop10x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H))) =
    (1*z^6) * T (iter 0 2 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 1 ((Dr5410 H))) +
    (30*z^6) * T (iter 0 0 ((Dr7220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop10x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H))) =
    (1*z^6) * T (iter 0 3 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 2 ((Dr5410 H))) +
    (30*z^6) * T (iter 0 1 ((Dr7220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop11x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^5 * T ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) =
    (30*z^2) * (Dr5001 (T H)) +
    (4*z^5) * (Dr6000 (T H)) +
    (-90*z^1) * (Dr4101 (T H)) +
    (-6*z^0) * (Dr1500 (T H)) +
    (60*z^0) * (Dr3201 (T H)) +
    (-54*z^4) * (Dr5100 (T H)) +
    (45*z^1) * (Dr2400 (T H)) +
    (150*z^3) * (Dr4200 (T H)) +
    (-140*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^9 * (1*z^2*T (Dr6000 H) +
    12*z^1*T (Dr5100 H) +
    15*z^0*T (Dr4200 H) +
    12*z^0*T (Dr5010 H)) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr5001 h₀) _) (dvdRight (Pr6000 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (Pr4200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop11x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz6 : ((Dr5220 H))=0) (hz7 : ((Dr6030 H))=0) (hz8 : ((Dr2600 H) + 5 * (Dr3410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr3600 H) + 30 * (Dr4410 H) + 90 * (Dr5220 H) + 40 * (Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr3600 H) + 30 * (Dr4410 H) + 90 * (Dr5220 H) + 40 * (Dr6030 H))) =
    (-5*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (90*z^7) * T (iter 0 0 ((Dr5220 H))) +
    (40*z^7) * T (iter 0 0 ((Dr6030 H))) +
    (6*z^7) * T (iter 0 1 ((Dr2600 H) + 5 * (Dr3410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop11x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz5 : ((Dr6220 H))=0) (hz7 : ((Dr6030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr4600 H) + 30 * (Dr5410 H) + 90 * (Dr6220 H) + 40 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr4600 H) + 30 * (Dr5410 H) + 90 * (Dr6220 H) + 40 * (Dr7030 H))) =
    (1*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (30*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (90*z^7) * T (iter 0 0 ((Dr6220 H))) +
    (40*z^7) * T (iter 0 1 ((Dr6030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop11x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz4 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5600 H) + 30 * (Dr6410 H) + 90 * (Dr7220 H) + 40 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5600 H) + 30 * (Dr6410 H) + 90 * (Dr7220 H) + 40 * (Dr8030 H))) =
    (1*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (30*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (90*z^7) * T (iter 0 0 ((Dr7220 H))) +
    (40*z^7) * T (iter 0 0 ((Dr8030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop11x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6600 H) + 30 * (Dr7410 H) + 90 * (Dr8220 H) + 40 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6600 H) + 30 * (Dr7410 H) + 90 * (Dr8220 H) + 40 * (Dr9030 H))) =
    (1*z^7) * T (iter 0 3 ((Dr3600 H))) +
    (30*z^7) * T (iter 0 2 ((Dr5410 H))) +
    (90*z^7) * T (iter 0 1 ((Dr7220 H))) +
    (40*z^7) * T (iter 0 0 ((Dr9030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop12x0 (hi : Raw.index H≤6) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (2 * (Dr0600 H) + 15 * (Dr1410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T (2 * (Dr0600 H) + 15 * (Dr1410 H))) =
    (32*z^6) * T (iter 0 0 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (-105*z^0) * (Dr4002 (T H)) +
    (-156*z^3) * (Dr5001 (T H)) +
    (35*z^0) * (Dr0600 (T H)) +
    (24*z^6) * (Dr6000 (T H)) +
    (720*z^2) * (Dr4101 (T H)) +
    (-204*z^1) * (Dr1500 (T H)) +
    (-480*z^1) * (Dr3201 (T H)) +
    (12*z^5) * (Dr5100 (T H)) +
    (375*z^2) * (Dr2400 (T H)) +
    (-255*z^4) * (Dr4200 (T H)) + z^10 * (34*z^2*T (Dr6000 H) +
    30*z^1*T (Dr5100 H) +
    -15*z^0*T (Dr4200 H) +
    -96*z^0*T (Dr5010 H)) := by
    rw [expand000033 α β hi,expand000003 α β hi,expand111111 α β hi,expand000000 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr4002 h₀) _)) (dvdRight (Pr5001 h₀) _)) (dvdRight (Pr0600 h₀) _)) (dvdRight (Pr6000 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (Pr4200 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop12x1 (hi : Raw.index H≤6) (hz10 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (2 * (Dr1600 H) + 15 * (Dr2410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=7) (by decide) (by decide))
  have eq : (7:Form k) * (z^6 * T (2 * (Dr1600 H) + 15 * (Dr2410 H))) =
    (-7*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-7*z^6) * T (iter 0 1 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (63*z^2) * (Dr6001 (T H)) +
    (20*z^5) * (Dr7000 (T H)) +
    (-168*z^1) * (Dr5101 (T H)) +
    (-175*z^4) * (Dr6100 (T H)) +
    (105*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    (-21*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (420*z^3) * (Dr5200 (T H)) +
    (140*z^1) * (Dr3400 (T H)) +
    (-385*z^2) * (Dr4300 (T H)) + z^10 * (1*z^2*T (Dr7000 H) +
    14*z^1*T (Dr6100 H) +
    21*z^0*T (Dr5200 H) +
    14*z^0*T (Dr6010 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr4300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop12x2 (hi : Raw.index H≤6) (hz9 : ((Dr5030 H))=0) (hz10 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (2 * (Dr2600 H) + 15 * (Dr3410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (2 * (Dr2600 H) + 15 * (Dr3410 H))) =
    (40*z^6) * T (iter 0 0 ((Dr5030 H))) +
    (3*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-1*z^6) * T (iter 0 2 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop12x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr2600 H) + 5 * (Dr3410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (2 * (Dr3600 H) + 15 * (Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (2 * (Dr3600 H) + 15 * (Dr4410 H))) =
    (-1*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (3*z^6) * T (iter 0 1 ((Dr2600 H) + 5 * (Dr3410 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop12x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (2 * (Dr4600 H) + 15 * (Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (2 * (Dr4600 H) + 15 * (Dr5410 H))) =
    (2*z^6) * T (iter 0 1 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 0 ((Dr5410 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop12x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (2 * (Dr5600 H) + 15 * (Dr6410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (2 * (Dr5600 H) + 15 * (Dr6410 H))) =
    (2*z^6) * T (iter 0 2 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 1 ((Dr5410 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop12x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (2 * (Dr6600 H) + 15 * (Dr7410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (2 * (Dr6600 H) + 15 * (Dr7410 H))) =
    (2*z^6) * T (iter 0 3 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 2 ((Dr5410 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop13x0 (hi : Raw.index H≤6) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0) (hz12 : (2 * (Dr0600 H) + 15 * (Dr1410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (-(Dr0600 H) + 30 * (Dr2220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=34) (by decide) (by decide))
  have eq : (34:Form k) * (z^6 * T (-(Dr0600 H) + 30 * (Dr2220 H))) =
    (2*z^6) * T (iter 0 0 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (-6*z^6) * T (iter 0 0 (2 * (Dr0600 H) + 15 * (Dr1410 H))) +
    (105*z^0) * (Dr4002 (T H)) +
    (54*z^3) * (Dr5001 (T H)) +
    (-18*z^0) * (Dr0600 (T H)) +
    (-24*z^6) * (Dr6000 (T H)) +
    (-465*z^2) * (Dr4101 (T H)) +
    (-170*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (102*z^1) * (Dr1500 (T H)) +
    (480*z^1) * (Dr3201 (T H)) +
    (90*z^5) * (Dr5100 (T H)) +
    (-120*z^2) * (Dr2400 (T H)) + z^10 * (-34*z^2*T (Dr6000 H) +
    -98*z^1*T (Dr5100 H) +
    -70*z^0*T (Dr4200 H) +
    -6*z^0*T (Dr5010 H)) := by
    rw [expand000033 α β hi,expand000003 α β hi,expand111111 α β hi,expand000000 α β hi,expand000013 α β hi,expand001113 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr4002 h₀) _)) (dvdRight (Pr5001 h₀) _)) (dvdRight (Pr0600 h₀) _)) (dvdRight (Pr6000 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 3 h₀)))))) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop13x1 (hi : Raw.index H≤6) (hz10 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz12 : (2 * (Dr0600 H) + 15 * (Dr1410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (-(Dr1600 H) + 30 * (Dr3220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (-(Dr1600 H) + 30 * (Dr3220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-1*z^6) * T (iter 0 1 (2 * (Dr0600 H) + 15 * (Dr1410 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop13x2 (hi : Raw.index H≤6) (hz9 : ((Dr5030 H))=0) (hz10 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (-(Dr2600 H) + 30 * (Dr4220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (-(Dr2600 H) + 30 * (Dr4220 H))) =
    (-40*z^6) * T (iter 0 0 ((Dr5030 H))) +
    (-2*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (1*z^6) * T (iter 0 2 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop13x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz6 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (-(Dr3600 H) + 30 * (Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (-(Dr3600 H) + 30 * (Dr5220 H))) =
    (-1*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (30*z^6) * T (iter 0 0 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop13x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz5 : ((Dr6220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (-(Dr4600 H) + 30 * (Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (-(Dr4600 H) + 30 * (Dr6220 H))) =
    (-1*z^6) * T (iter 0 1 ((Dr3600 H))) +
    (30*z^6) * T (iter 0 0 ((Dr6220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop13x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (-(Dr5600 H) + 30 * (Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (-(Dr5600 H) + 30 * (Dr7220 H))) =
    (-1*z^6) * T (iter 0 2 ((Dr3600 H))) +
    (30*z^6) * T (iter 0 0 ((Dr7220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop13x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (-(Dr6600 H) + 30 * (Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (-(Dr6600 H) + 30 * (Dr8220 H))) =
    (-1*z^6) * T (iter 0 3 ((Dr3600 H))) +
    (30*z^6) * T (iter 0 1 ((Dr7220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop14x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T ((D1122 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^4 * T ((D1122 H))) =
    (-6*z^0) * (pd 0 (pd 0 (pd 3 (pd 3 (T H))))) +
    (-4*z^0) * (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) +
    (3*z^2) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    (24*z^1) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    (24*z^1) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    (-12*z^2) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    (-4*z^0) * (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) +
    (-24*z^0) * (pd 0 (pd 1 (pd 2 (pd 3 (T H))))) +
    (-8*z^3) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    (-12*z^2) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    (6*z^4) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    (24*z^1) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    (-12*z^2) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) + z^10 * (1*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 H))))) := by
    rw [expand0033 α β hi,expand1113 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand0222 α β hi,expand0123 α β hi,expand0111 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 0 (divPart 3 (divPart 3 h₀)))) _) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 3 h₀)))) _)) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀)))) _)) (dvdRight (divPart 0 (divPart 2 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 2 (divPart 3 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀)))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop14x4 (hi : Raw.index H≤6) (hz8 : ((Dr2600 H) + 5 * (Dr3410 H))=0) (hz9 : ((Dr5030 H))=0) (hz10 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr4220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=30) (by decide) (by decide))
  have eq : (30:Form k) * (z^7 * T ((Dr4220 H))) =
    (3*z^7) * T (iter 0 0 ((Dr2600 H) + 5 * (Dr3410 H))) +
    (-80*z^7) * T (iter 0 0 ((Dr5030 H))) +
    (-5*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (2*z^7) * T (iter 0 2 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop14x5 (hi : Raw.index H≤6) (hz6 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop14x6 (hi : Raw.index H≤6) (hz5 : ((Dr6220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr6220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop14x7 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr7220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr7220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop14x8 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr8220 H))) =
    (1*z^7) * T (iter 0 1 ((Dr7220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideMidDrop15x0 (hi : Raw.index H≤6) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0) (hz12 : (2 * (Dr0600 H) + 15 * (Dr1410 H))=0) (hz13 : (-(Dr0600 H) + 30 * (Dr2220 H))=0) (hz14 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr4002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=3780) (by decide) (by decide))
  have eq : (3780:Form k) * (z^5 * T ((Dr4002 H))) =
    (12*z^5) * T (iter 0 0 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (-28*z^5) * T (iter 0 0 (2 * (Dr0600 H) + 15 * (Dr1410 H))) +
    (-35*z^5) * T (iter 0 0 (-(Dr0600 H) + 30 * (Dr2220 H))) +
    (1050*z^5) * T (iter 0 2 ((D1122 H))) +
    (-6*z^2) * (Dr5001 (T H)) +
    (9*z^5) * (Dr6000 (T H)) +
    (-210*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
    (270*z^1) * (Dr4101 (T H)) +
    (-24*z^0) * (Dr1500 (T H)) +
    (-180*z^0) * (Dr3201 (T H)) +
    (-48*z^4) * (Dr5100 (T H)) +
    (75*z^1) * (Dr2400 (T H)) +
    (105*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    (-30*z^3) * (Dr4200 (T H)) + z^9 * (39*z^2*T (Dr6000 H) +
    90*z^1*T (Dr5100 H) +
    60*z^0*T (Dr4200 H) +
    -36*z^0*T (Dr5010 H)) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000023 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000022 α β hi,expand000011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr5001 h₀) _)) (dvdRight (Pr6000 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀)))))) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀)))))) _)) (dvdRight (Pr4200 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideMidDrop16x0 (hi : Raw.index H≤6) (hz10 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz11 : ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))=0) (hz12 : (2 * (Dr0600 H) + 15 * (Dr1410 H))=0) (hz14 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=8316) (by decide) (by decide))
  have eq : (8316:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
    (-35*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (42*z^6) * T (iter 0 1 ((Dr0600 H) + 30 * (Dr1410 H) + 90 * (Dr2220 H) + 40 * (Dr3030 H))) +
    (-35*z^6) * T (iter 0 1 (2 * (Dr0600 H) + 15 * (Dr1410 H))) +
    (2310*z^6) * T (iter 0 3 ((D1122 H))) +
    (-147*z^2) * (Dr6001 (T H)) +
    (45*z^5) * (Dr7000 (T H)) +
    (-462*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    (1008*z^1) * (Dr5101 (T H)) +
    (-105*z^4) * (Dr6100 (T H)) +
    (-630*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    (-105*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (231*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    (-210*z^3) * (Dr5200 (T H)) +
    (315*z^1) * (Dr3400 (T H)) + z^10 * (60*z^2*T (Dr7000 H) +
    147*z^1*T (Dr6100 H) +
    105*z^0*T (Dr5200 H) +
    -84*z^0*T (Dr6010 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000023 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000022 α β hi,expand0000011 α β hi,expand0001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀))))))) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀))))))) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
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

theorem Trace.wideMid (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤12) (hs : topSlope H≤14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1673444)
    (hq10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < 1841044)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 5) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 4 (pd 3 (pd 3 H)))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 10 - 6) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 5 (pd 3 (pd 3 H)))) := by
  have hz0 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 H)))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 H))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 H)
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 2 H)))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 2 H))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 2 H)
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 2 (pd 2 H)))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 2 (pd 2 H))
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 (pd 2 H)
    have ht10 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 2 (pd 2 (pd 2 H)))
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 (pd 2 (pd 2 H))
    have ht10 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 (pd 2 H)
    have ht11 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) 11 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=9) ((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 8 0 (by decide) (μ:=μ)
      (fun i => wideMidDrop4x0 _ _ hu.le hz0 hz1 hz2 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop4x0 _ _ hu.le hz0 hz1 hz2 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop4x1 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 10 8 0 (by decide) (μ:=μ)
      (fun i => wideMidDrop5x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop5x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop5x1 _ _ hu.le hz2 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop5x2 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideMidDrop6x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop6x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop6x1 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop6x2 _ _ hu.le hz2 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop6x3 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideMidDrop7x0 _ _ hu.le hz0 hz6 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop7x0 _ _ hu.le hz0 hz6 (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop7x1 _ _ hu.le hz0 hz1 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop7x2 _ _ hu.le hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop7x3 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((HugeStep.base (n:=6) (((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0)).plus ((HugeStep.base (n:=6) (((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0)).times 5))
    have hv := τ.collectWide g hh hu hx hn 10 7 0 (by decide) (μ:=μ)
      (fun i => wideMidDrop8x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop8x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (5) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop8x1 _ _ hu.le hz0 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop8x2 _ _ hu.le hz0 hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop8x3 _ _ hu.le hz0 hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop8x4 _ _ hu.le hz0 hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 10 7 0 (by decide) (μ:=μ)
      (fun i => wideMidDrop9x0 _ _ hu.le hz8 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop9x0 _ _ hu.le hz8 (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop9x1 _ _ hu.le hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop9x2 _ _ hu.le hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop9x3 _ _ hu.le hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop9x4 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 30))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => wideMidDrop10x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop10x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 6≤t
        · have he : iter 0 6 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop10x1 _ _ hu.le hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop10x2 _ _ hu.le hz0 hz6 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop10x3 _ _ hu.le hz0 hz1 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop10x4 _ _ hu.le hz0 hz1 hz2 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop10x5 _ _ hu.le hz0 hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz11 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) 6 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0)).times 30)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0)).times 90)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0)).times 40))
    have hv := τ.collectWide g hh hu hx hn 9 5 2 (by decide) (μ:=μ)
      (fun i => wideMidDrop11x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop11x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop11x3 _ _ hu.le hz0 hz6 hz7 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop11x4 _ _ hu.le hz0 hz1 hz5 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop11x5 _ _ hu.le hz0 hz1 hz2 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop11x6 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz12 : ((2) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))=0 := by
    by_contra hn
    have hx : QBase H ((2) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) 6 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1)).times 2).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0)).times 15))
    have hv := τ.collectWide g hh hu hx hn 10 6 0 (by decide) (μ:=μ)
      (fun i => wideMidDrop12x0 _ _ hu.le hz11 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop12x0 _ _ hu.le hz11 (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((2) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop12x1 _ _ hu.le hz10 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop12x2 _ _ hu.le hz9 hz10 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop12x3 _ _ hu.le hz0 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop12x4 _ _ hu.le hz0 hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop12x5 _ _ hu.le hz0 hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop12x6 _ _ hu.le hz0 hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz13 : (-(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))=0 := by
    by_contra hn
    have hx : QBase H (-(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) 6 := by
      convert (((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1)).minus).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0)).times 30)) using 1 <;> push_cast <;> ring
    have hv := τ.collectWide g hh hu hx hn 10 6 0 (by decide) (μ:=μ)
      (fun i => wideMidDrop13x0 _ _ hu.le hz11 hz12 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop13x0 _ _ hu.le hz11 hz12 (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 (-(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop13x1 _ _ hu.le hz10 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop13x2 _ _ hu.le hz9 hz10 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop13x3 _ _ hu.le hz0 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop13x4 _ _ hu.le hz0 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop13x5 _ _ hu.le hz0 hz2 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop13x6 _ _ hu.le hz0 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz14 : ((pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 2 (pd 2 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=2) (((((HugeStep.start hu hb).step 2).step 2).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 10 4 3 (by decide) (μ:=μ)
      (fun i => wideMidDrop14x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideMidDrop14x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 9≤t
        · have he : iter 0 9 ((pd 1 (pd 1 (pd 2 (pd 2 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop14x4 _ _ hu.le hz8 hz9 hz10 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop14x5 _ _ hu.le hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop14x6 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop14x7 _ _ hu.le hz2 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideMidDrop14x8 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => wideMidDrop15x0 _ _ hu.le hz11 hz12 hz13 hz14 (hp i).divides,fun i => wideMidDrop16x0 _ _ hu.le hz10 hz11 hz12 hz14 (hp i).divides⟩

end Aster71.Swell
end
end SpotBalance
end
