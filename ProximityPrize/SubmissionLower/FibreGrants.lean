import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.WideLow
import ProximityPrize.SubmissionLower.FibreTables
import ProximityPrize.SubmissionLower.WideMid

set_option linter.all false
set_option Elab.async false

section UnitFibreGrants
section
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
local notation "Pr9001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))))
local notation "Pr8100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))))
local notation "Pr8200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))))
local notation "Pr8101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))))))
local notation "Pr8001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))))
local notation "Pr7300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))))
local notation "Pr7101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))))
local notation "Pr5100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))
local notation "Pr5001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))
local notation "Pr4200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))
local notation "Pr4101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))
local notation "Pr3300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr3201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))))
local notation "Pr2400" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr1500" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Dr6000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))
local notation "Dr8000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))
local notation "Dr9000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))
local notation "DrA000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))))
local notation "DrA100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))))
local notation "Dr9100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))))
local notation "Dr9200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))))
local notation "Dr9010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))))
local notation "Dr9030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))))
local notation "Dr9001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))))
local notation "Dr8100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))
local notation "Dr8200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))))
local notation "Dr8300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr8220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))))
local notation "Dr8110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))))
local notation "Dr8101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))))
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
local notation "Dr7030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))
local notation "Dr7002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q))))))))
local notation "Dr6200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))
local notation "Dr6300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr6400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr6600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr6410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr6220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))
local notation "Dr6030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))
local notation "Dr5100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))
local notation "Dr5300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr5400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr5600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr5410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr5220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr5030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))
local notation "Dr4200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))
local notation "Dr4600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr4030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))
local notation "Dr4002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q)))))
local notation "Dr3600" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr3410" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr3220" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))
local notation "Dr3030" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))
local notation "Dr2600" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr2410" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))
local notation "Dr2220" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))
local notation "Dr2030" q:max => pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))
local notation "Dr1600" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr1410" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))
local notation "Dr1220" q:max => pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))
local notation "Dr0600" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))
local notation "Dr0410" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))
local notation "D222" q:max => pd 2 (pd 2 (pd 2 q))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α

theorem wideHighDrop4x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=3024) (by decide) (by decide))
  have eq : (3024:Form k) * (z^8 * T ((Dr6220 H))) =
    (-3066*z^8) * T (iter 0 1 ((Dr3600 H))) +
    (16380*z^8) * T (iter 0 0 ((Dr5410 H))) +
    (74*z^1) * (Dr9001 (T H)) +
    (-747*z^0) * (Dr8101 (T H)) +
    (756*z^2) * (Dr8200 (T H)) +
    (-504*z^1) * (Dr7300 (T H)) +
    (126*z^0) * (Dr6400 (T H)) + z^10 * (295*z^4*T (DrA000 H) +
    2034*z^3*T (Dr9100 H) +
    5778*z^2*T (Dr8200 H) +
    8400*z^1*T (Dr7300 H) +
    5796*z^0*T (Dr6400 H) +
    -486*z^2*T (Dr9010 H) +
    -2880*z^1*T (Dr8110 H) +
    -5544*z^0*T (Dr7210 H)) := by
    rw [expand0000000003 α β hi,expand0000000013 α β hi,expand0000000011 α β hi,expand0000000111 α β hi,expand0000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (Pr8101 h₀) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop4x1 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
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
theorem wideHighDrop4x2 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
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
theorem wideHighDrop5x0 (hi : Raw.index H≤6)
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
theorem wideHighDrop5x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz4 : ((Dr6220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=32) (by decide) (by decide))
  have eq : (32:Form k) * (z^8 * T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H))) =
    (-528*z^8) * T (iter 0 1 ((Dr3600 H))) +
    (2580*z^8) * T (iter 0 0 ((Dr5410 H))) +
    (-720*z^8) * T (iter 0 0 ((Dr6220 H))) +
    (20*z^1) * (Dr9001 (T H)) +
    (-135*z^0) * (Dr8101 (T H)) +
    (105*z^2) * (Dr8200 (T H)) +
    (-40*z^1) * (Dr7300 (T H)) + z^10 * (50*z^4*T (DrA000 H) +
    340*z^3*T (Dr9100 H) +
    960*z^2*T (Dr8200 H) +
    1400*z^1*T (Dr7300 H) +
    980*z^0*T (Dr6400 H) +
    -90*z^2*T (Dr9010 H) +
    -480*z^1*T (Dr8110 H) +
    -840*z^0*T (Dr7210 H) +
    60*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000013 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (Pr8101 h₀) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop5x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^8 * T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H))) =
    (1716*z^8) * T (iter 0 2 ((Dr3600 H))) +
    (-1980*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (-1080*z^8) * T (iter 0 0 ((Dr7220 H))) +
    (55*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))))))) +
    (-105*z^2) * (DrA100 (T H)) +
    (120*z^1) * (Dr9200 (T H)) +
    (-45*z^0) * (Dr8300 (T H)) + z^10 * (-25*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))) +
    -220*z^3*T (DrA100 H) +
    -810*z^2*T (Dr9200 H) +
    -1560*z^1*T (Dr8300 H) +
    -1470*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) +
    60*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))) +
    270*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))) +
    60*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))))) := by
    rw [expand00000000003 α β hi,expand00000000001 α β hi,expand00000000011 α β hi,expand00000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀))))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀))))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀))))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀))))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop5x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H) + 10 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H) + 10 * (Dr9030 H))) =
    (1*z^8) * T (iter 0 3 ((Dr3600 H))) +
    (15*z^8) * T (iter 0 2 ((Dr5410 H))) +
    (30*z^8) * T (iter 0 1 ((Dr7220 H))) +
    (10*z^8) * T (iter 0 0 ((Dr9030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop6x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr0600 H) + 15 * (Dr1410 H) + 30 * (Dr2220 H) + 10 * (Dr3030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=16) (by decide) (by decide))
  have eq : (16:Form k) * (z^6 * T ((Dr0600 H) + 15 * (Dr1410 H) + 30 * (Dr2220 H) + 10 * (Dr3030 H))) =
    (-15*z^0) * (Dr4002 (T H)) +
    (60*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (7*z^0) * (Dr0600 (T H)) +
    (16*z^6) * (Dr6000 (T H)) +
    (-150*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (-20*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (-60*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (120*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (-156*z^5) * (Dr5100 (T H)) +
    (225*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (405*z^4) * (Dr4200 (T H)) +
    (-440*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^10 * (8*z^2*T (Dr6000 H) +
    34*z^1*T (Dr5100 H) +
    35*z^0*T (Dr4200 H) +
    12*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000033 α β hi,expand000003 α β hi,expand111111 α β hi,expand000000 α β hi,expand000013 α β hi,expand001113 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 (divPart 3 h₀)))))) _) (dvdRight (Pr5001 h₀) _)) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))) _)) (dvdRight (Pr6000 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 3 h₀)))))) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (Pr4200 h₀) _)) (dvdRight (Pr3300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop6x1 (hi : Raw.index H≤6) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop6x2 (hi : Raw.index H≤6) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr2600 H) + 15 * (Dr3410 H) + 30 * (Dr4220 H) + 10 * (Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr2600 H) + 15 * (Dr3410 H) + 30 * (Dr4220 H) + 10 * (Dr5030 H))) =
    (1*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop6x3 (hi : Raw.index H≤6) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H) + 10 * (Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H) + 10 * (Dr6030 H))) =
    (1*z^6) * T (iter 0 2 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop6x4 (hi : Raw.index H≤6) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H))) =
    (1*z^6) * T (iter 0 3 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop6x5 (hi : Raw.index H≤6) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H))) =
    (1*z^6) * T (iter 0 4 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop6x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H) + 10 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H) + 10 * (Dr9030 H))) =
    (1*z^6) * T (iter 0 3 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 2 ((Dr5410 H))) +
    (30*z^6) * T (iter 0 1 ((Dr7220 H))) +
    (10*z^6) * T (iter 0 0 ((Dr9030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop7x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (2 * (Dr0410 H) + 6 * (Dr1220 H) + 3 * (Dr2030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=5)
  apply strip_unit (small_unit (n:=480) (by decide) (by decide))
  have eq : (480:Form k) * (z^5 * T (2 * (Dr0410 H) + 6 * (Dr1220 H) + 3 * (Dr2030 H))) =
    (390*z^0) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) +
    (360*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    (-192*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (-700*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (-120*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
    (-2100*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    (2040*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (120*z^0) * (Dr0410 (T H)) +
    (1035*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (120*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    (-480*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) +
    (200*z^0) * (Dr2030 (T H)) +
    (120*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H)))))) +
    (-270*z^2) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    (-2360*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (1920*z^4) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    (180*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    (180*z^3) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    (-330*z^0) * (Dr1220 (T H)) + z^10 * (-113*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    -185*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00123 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand01122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 3 (divPart 3 h₀))))) _) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀))))) _)) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀))))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 3 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀))))) _)) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 2 h₀))))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 2 (divPart 2 (divPart 2 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 3 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀))))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 2 h₀))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 2 (divPart 2 h₀))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop7x3 (hi : Raw.index H≤6) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (2 * (Dr3410 H) + 6 * (Dr4220 H) + 3 * (Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1120) (by decide) (by decide))
  have eq : (1120:Form k) * (z^7 * T (2 * (Dr3410 H) + 6 * (Dr4220 H) + 3 * (Dr5030 H))) =
    (252*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (101*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
    (-74*z^5) * (Dr8000 (T H)) +
    (-392*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
    (235*z^4) * (Dr7100 (T H)) +
    (315*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))))) +
    (-140*z^3) * (Dr6200 (T H)) +
    (-7*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
    (-35*z^2) * (Dr5300 (T H)) + z^10 * (-3*z^3*T (Dr8000 H) +
    53*z^2*T (Dr7100 H) +
    217*z^1*T (Dr6200 H) +
    231*z^0*T (Dr5300 H) +
    106*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
    266*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000113 α β hi,expand00000011 α β hi,expand00011111 α β hi,expand00000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop7x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (2 * (Dr4410 H) + 6 * (Dr5220 H) + 3 * (Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=5040) (by decide) (by decide))
  have eq : (5040:Form k) * (z^7 * T (2 * (Dr4410 H) + 6 * (Dr5220 H) + 3 * (Dr6030 H))) =
    (168*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (1512*z^7) * T (iter 0 2 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-270*z^1) * (Dr8001 (T H)) +
    (-425*z^4) * (Dr9000 (T H)) +
    (360*z^0) * (Dr7101 (T H)) +
    (2250*z^3) * (Dr8100 (T H)) +
    (-3780*z^2) * (Dr7200 (T H)) +
    (2520*z^1) * (Dr6300 (T H)) +
    (-630*z^0) * (Dr5400 (T H)) + z^10 * (-25*z^3*T (Dr9000 H) +
    -45*z^2*T (Dr8100 H) +
    180*z^1*T (Dr7200 H) +
    420*z^0*T (Dr6300 H) +
    180*z^1*T (Dr8010 H) +
    720*z^0*T (Dr7110 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 h₀))))))))) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop7x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz4 : ((Dr6220 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (2 * (Dr5410 H) + 6 * (Dr6220 H) + 3 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^7 * T (2 * (Dr5410 H) + 6 * (Dr6220 H) + 3 * (Dr7030 H))) =
    (-3*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (-25*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (-30*z^7) * T (iter 0 0 ((Dr6220 H))) +
    (3*z^7) * T (iter 0 3 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop7x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (2 * (Dr6410 H) + 6 * (Dr7220 H) + 3 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^7 * T (2 * (Dr6410 H) + 6 * (Dr7220 H) + 3 * (Dr8030 H))) =
    (-3*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (-25*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (-30*z^7) * T (iter 0 0 ((Dr7220 H))) +
    (3*z^7) * T (iter 0 4 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop7x7 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (2 * (Dr7410 H) + 6 * (Dr8220 H) + 3 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T (2 * (Dr7410 H) + 6 * (Dr8220 H) + 3 * (Dr9030 H))) =
    (2*z^7) * T (iter 0 2 ((Dr5410 H))) +
    (6*z^7) * T (iter 0 1 ((Dr7220 H))) +
    (3*z^7) * T (iter 0 0 ((Dr9030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop8x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T ((D222 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T ((D222 H))) =
    (1*z^0) * (D222 (T H)) +
    (-1*z^3) * (pd 1 (pd 1 (pd 1 (T H)))) +
    (-3*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    (3*z^2) * (pd 1 (pd 1 (pd 2 (T H)))) + z^10 * (0) := by
    rw [expand222 α β hi,expand111 α β hi,expand122 α β hi,expand112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 2 (divPart 2 (divPart 2 h₀))) _) (dvdRight (divPart 1 (divPart 1 (divPart 1 h₀))) _)) (dvdRight (divPart 1 (divPart 2 (divPart 2 h₀))) _)) (dvdRight (divPart 1 (divPart 1 (divPart 2 h₀))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop8x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz7 : (2 * (Dr0410 H) + 6 * (Dr1220 H) + 3 * (Dr2030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=140) (by decide) (by decide))
  have eq : (140:Form k) * (z^8 * T ((Dr6030 H))) =
    (56*z^8) * T (iter 0 0 ((Dr3600 H))) +
    (-28*z^8) * T (iter 0 2 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (140*z^8) * T (iter 0 4 (2 * (Dr0410 H) + 6 * (Dr1220 H) + 3 * (Dr2030 H))) +
    (2*z^2) * (Dr8001 (T H)) +
    (8*z^1) * (Dr7101 (T H)) +
    (-5*z^4) * (Dr8100 (T H)) + z^10 * (-5*z^4*T (Dr9000 H) +
    -32*z^3*T (Dr8100 H) +
    -84*z^2*T (Dr7200 H) +
    -112*z^1*T (Dr6300 H) +
    -70*z^0*T (Dr5400 H) +
    6*z^2*T (Dr8010 H) +
    32*z^1*T (Dr7110 H) +
    56*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop8x7 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz4 : ((Dr6220 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^8 * T ((Dr7030 H))) =
    (-1*z^8) * T (iter 0 1 ((Dr3600 H))) +
    (-15*z^8) * T (iter 0 0 ((Dr5410 H))) +
    (-30*z^8) * T (iter 0 0 ((Dr6220 H))) +
    (1*z^8) * T (iter 0 3 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop8x8 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^8 * T ((Dr8030 H))) =
    (-1*z^8) * T (iter 0 2 ((Dr3600 H))) +
    (-15*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (-30*z^8) * T (iter 0 0 ((Dr7220 H))) +
    (1*z^8) * T (iter 0 4 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop8x9 (hi : Raw.index H≤6) (hz3 : ((Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr9030 H))) =
    (1*z^8) * T (iter 0 0 ((Dr9030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideHighDrop9x0 (hi : Raw.index H≤6) (hz6 : ((Dr0600 H) + 15 * (Dr1410 H) + 30 * (Dr2220 H) + 10 * (Dr3030 H))=0) (hz7 : (2 * (Dr0410 H) + 6 * (Dr1220 H) + 3 * (Dr2030 H))=0) (hz8 : ((D222 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr4002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=720) (by decide) (by decide))
  have eq : (720:Form k) * (z^5 * T ((Dr4002 H))) =
    (-16*z^5) * T (iter 0 0 ((Dr0600 H) + 15 * (Dr1410 H) + 30 * (Dr2220 H) + 10 * (Dr3030 H))) +
    (-100*z^5) * T (iter 0 1 (2 * (Dr0410 H) + 6 * (Dr1220 H) + 3 * (Dr2030 H))) +
    (-20*z^5) * T (iter 0 3 ((D222 H))) +
    (106*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (16*z^5) * (Dr6000 (T H)) +
    (-40*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
    (-270*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (-26*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (180*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (-202*z^4) * (Dr5100 (T H)) +
    (175*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (20*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    (530*z^3) * (Dr4200 (T H)) +
    (-500*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^9 * (11*z^2*T (Dr6000 H) +
    60*z^1*T (Dr5100 H) +
    65*z^0*T (Dr4200 H) +
    36*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000023 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000022 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr5001 h₀) _)) (dvdRight (Pr6000 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀)))))) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀)))))) _)) (dvdRight (Pr4200 h₀) _)) (dvdRight (Pr3300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideHighDrop10x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr7002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=288) (by decide) (by decide))
  have eq : (288:Form k) * (z^8 * T ((Dr7002 H))) =
    (-28*z^8) * T (iter 0 0 ((Dr3600 H))) +
    (3*z^2) * (Dr8001 (T H)) +
    (-16*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))))) +
    (8*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))))) + z^10 * (5*z^4*T (Dr9000 H) +
    32*z^3*T (Dr8100 H) +
    84*z^2*T (Dr7200 H) +
    112*z^1*T (Dr6300 H) +
    70*z^0*T (Dr5400 H)) := by
    rw [expand000000003 α β hi,expand000000023 α β hi,expand000000022 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr8001 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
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

theorem Trace.wideHigh (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤12) (hs : topSlope H≤14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < 1803510)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 5) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 4 (pd 3 (pd 3 H)))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 10 - 8) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 7 (pd 3 (pd 3 H)))) := by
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
  have hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 10 8 0 (by decide) (μ:=μ)
      (fun i => wideHighDrop4x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideHighDrop4x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop4x1 _ _ hu.le hz2 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop4x2 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz5 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 30)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0)).times 10))
    have hv := τ.collectWide g hh hu hx hn 10 6 2 (by decide) (μ:=μ)
      (fun i => wideHighDrop5x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideHighDrop5x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 6≤t
        · have he : iter 0 6 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop5x3 _ _ hu.le hz0 hz1 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop5x4 _ _ hu.le hz0 hz1 hz2 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop5x5 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) 6 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0)).times 15)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0)).times 30)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0)).times 10))
    have hv := τ.collectWide g hh hu hx hn 10 6 0 (by decide) (μ:=μ)
      (fun i => wideHighDrop6x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideHighDrop6x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (15) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (30) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (10) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop6x1 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop6x2 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop6x3 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop6x4 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop6x5 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop6x6 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((2) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (3) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((2) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (3) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1)).times 2).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0)).times 6)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0)).times 3))
    have hv := τ.collectWide g hh hu hx hn 10 5 2 (by decide) (μ:=μ)
      (fun i => wideHighDrop7x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideHighDrop7x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((2) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (6) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (3) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤7 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop7x3 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop7x4 _ _ hu.le hz0 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop7x5 _ _ hu.le hz0 hz1 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop7x6 _ _ hu.le hz0 hz1 hz2 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop7x7 _ _ hu.le hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((pd 2 (pd 2 (pd 2 H))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 2 (pd 2 (pd 2 H)))) 3 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=1) ((((HugeStep.start hu hb).step 2).step 2).step 2))
    have hv := τ.collectWide g hh hu hx hn 10 3 5 (by decide) (μ:=μ)
      (fun i => wideHighDrop8x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤5
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideHighDrop8x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 10≤t
        · have he : iter 0 10 ((pd 2 (pd 2 (pd 2 H)))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,HugeStep.stop (((((((((((((HugeStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 6≤t := by omega
        have hhi : t≤9 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop8x6 _ _ hu.le hz0 hz5 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop8x7 _ _ hu.le hz0 hz1 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop8x8 _ _ hu.le hz0 hz1 hz2 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideHighDrop8x9 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => wideHighDrop9x0 _ _ hu.le hz6 hz7 hz8 (hp i).divides,fun i => wideHighDrop10x0 _ _ hu.le hz0 (hp i).divides⟩

end Aster71.Swell
end
end SpotBalance
end

section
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
local notation "Pr7200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))))
local notation "Pr7300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))))
local notation "Pr7101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))))
local notation "Pr7001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))
local notation "Pr6100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))
local notation "Pr6200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))
local notation "Pr6300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))))
local notation "Pr6101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))))
local notation "Pr6001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))
local notation "Pr5200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))
local notation "Pr5300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr5101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))
local notation "Pr4100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))
local notation "Pr4201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))))
local notation "Pr4010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q))))
local notation "Pr4001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))
local notation "Pr3200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))
local notation "Pr3400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr3101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))
local notation "Pr3020" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 q))))
local notation "Pr2300" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr2500" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr2201" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))
local notation "Pr2120" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 2 q))))
local notation "Pr1400" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr1310" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 2 q))))
local notation "P012" q:max => divPart 0 (divPart 1 (divPart 2 q))
local notation "P013" q:max => divPart 0 (divPart 1 (divPart 3 q))
local notation "P023" q:max => divPart 0 (divPart 2 (divPart 3 q))
local notation "P111" q:max => divPart 1 (divPart 1 (divPart 1 q))
local notation "Pr0500" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "P112" q:max => divPart 1 (divPart 1 (divPart 2 q))
local notation "P122" q:max => divPart 1 (divPart 2 (divPart 2 q))
local notation "P222" q:max => divPart 2 (divPart 2 (divPart 2 q))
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
local notation "Dr4100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))
local notation "Dr4300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr4400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))
local notation "Dr4220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr4030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))
local notation "Dr3200" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))
local notation "Dr3410" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr1301" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))
local notation "Dr1220" q:max => pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))
local notation "D0123" q:max => pd 0 (pd 1 (pd 2 (pd 3 q)))
local notation "D0222" q:max => pd 0 (pd 2 (pd 2 (pd 2 q)))
local notation "Dr0410" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))
local notation "D1113" q:max => pd 1 (pd 1 (pd 1 (pd 3 q)))
local notation "D1122" q:max => pd 1 (pd 1 (pd 2 (pd 2 q)))
local notation "D123" q:max => pd 1 (pd 2 (pd 3 q))
local notation "D222" q:max => pd 2 (pd 2 (pd 2 q))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α

theorem wideTenDrop0x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=252) (by decide) (by decide))
  have eq : (252:Form k) * (z^7 * T ((Dr5410 H))) =
    (1*z^0) * (Dr9001 (T H)) +
    (-1*z^2) * (Dr9100 (T H)) + z^8 * (-2*z^3*T (Dr9010 H) +
    -18*z^2*T (Dr8110 H) +
    -72*z^1*T (Dr7210 H) +
    -168*z^0*T (Dr6310 H)) := by
    rw [expand0000000003 α β hi,expand0000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdRight (Pr9001 h₀) _) (dvdRight (Pr9100 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop1x0 (hi : Raw.index H≤6) (hz0 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=96) (by decide) (by decide))
  have eq : (96:Form k) * (z^7 * T ((Dr7030 H))) =
    (5040*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (-8*z^0) * (Dr9001 (T H)) +
    (27*z^1) * (Dr8200 (T H)) +
    (-12*z^0) * (Dr7300 (T H)) + z^8 * (-7*z^5*T (DrA000 H) +
    -60*z^4*T (Dr9100 H) +
    -216*z^3*T (Dr8200 H) +
    -420*z^2*T (Dr7300 H) +
    -462*z^1*T (Dr6400 H) +
    -252*z^0*T (Dr5500 H) +
    36*z^3*T (Dr9010 H) +
    360*z^2*T (Dr8110 H) +
    1512*z^1*T (Dr7210 H) +
    3528*z^0*T (Dr6310 H) +
    36*z^1*T (Dr8020 H) +
    144*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr9001 h₀) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop2x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr6301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  have eq : (504:Form k) * (z^7 * T ((Dr6301 H))) =
    (-1*z^0) * (Dr9001 (T H)) +
    (1*z^1) * (Dr9010 (T H)) + z^8 * (-6*z^2*T (Dr9001 H) +
    -54*z^1*T (Dr8101 H) +
    -216*z^0*T (Dr7201 H)) := by
    rw [expand0000000003 α β hi,expand0000000002 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdRight (Pr9001 h₀) _) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop3x0 (hi : Raw.index H≤6) (hz0 : ((Dr5410 H))=0) (hz2 : ((Dr6301 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=288) (by decide) (by decide))
  have eq : (288:Form k) * (z^7 * T ((Dr7111 H))) =
    (-420*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (1008*z^7) * T (iter 0 0 ((Dr6301 H))) +
    (1*z^0) * (Dr9001 (T H)) +
    (-3*z^0) * (Dr8110 (T H)) + z^8 * (2*z^5*T (DrA000 H) +
    15*z^4*T (Dr9100 H) +
    48*z^3*T (Dr8200 H) +
    84*z^2*T (Dr7300 H) +
    84*z^1*T (Dr6400 H) +
    42*z^0*T (Dr5500 H) +
    -6*z^3*T (Dr9010 H) +
    -48*z^2*T (Dr8110 H) +
    -168*z^1*T (Dr7210 H) +
    -336*z^0*T (Dr6310 H) +
    18*z^2*T (Dr9001 H) +
    144*z^1*T (Dr8101 H) +
    504*z^0*T (Dr7201 H) +
    -36*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))))) := by
    rw [expand0000000003 α β hi,expand0000000012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop4x0 (hi : Raw.index H≤6)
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
theorem wideTenDrop4x1 (hi : Raw.index H≤6) (hz0 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5410 H))) =
    (1*z^7) * T (iter 0 0 ((Dr5410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop5x0 (hi : Raw.index H≤6) (hz4 : ((Dr4410 H))=0)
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
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop5x1 (hi : Raw.index H≤6) (hz0 : ((Dr5410 H))=0) (hz1 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
  have eq : (1008:Form k) * (z^7 * T ((Dr6220 H))) =
    (-1008*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (-192*z^7) * T (iter 0 0 ((Dr7030 H))) +
    (10*z^0) * (Dr9001 (T H)) +
    (10*z^3) * (DrA000 (T H)) +
    (-54*z^2) * (Dr9100 (T H)) +
    (63*z^1) * (Dr8200 (T H)) +
    (-24*z^0) * (Dr7300 (T H)) + z^9 * (-5*z^4*T (DrA000 H) +
    -40*z^3*T (Dr9100 H) +
    -126*z^2*T (Dr8200 H) +
    -192*z^1*T (Dr7300 H) +
    -126*z^0*T (Dr6400 H) +
    36*z^1*T (Dr8110 H) +
    144*z^0*T (Dr7210 H) +
    36*z^0*T (Dr8020 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 h₀)))))))))) _)) (dvdRight (Pr9100 h₀) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop6x0 (hi : Raw.index H≤6) (hz4 : ((Dr4410 H))=0) (hz5 : ((Dr5220 H))=0)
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
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8010 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop6x1 (hi : Raw.index H≤6) (hz2 : ((Dr6301 H))=0) (hz3 : ((Dr7111 H))=0)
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
  exact dvdAdd (dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop7x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr3410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=280) (by decide) (by decide))
  have eq : (280:Form k) * (z^6 * T ((Dr3410 H))) =
    (3*z^4) * (Dr8000 (T H)) +
    (28*z^0) * (Dr6101 (T H)) +
    (-16*z^3) * (Dr7100 (T H)) + z^8 * (-15*z^4*T (Dr8000 H) +
    -80*z^3*T (Dr7100 H) +
    -168*z^2*T (Dr6200 H) +
    -168*z^1*T (Dr5300 H) +
    -70*z^0*T (Dr4400 H) +
    24*z^2*T (Dr7010 H) +
    112*z^1*T (Dr6110 H) +
    168*z^0*T (Dr5210 H)) := by
    rw [expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr8000 h₀) _) (dvdRight (Pr6101 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀)))))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop7x1 (hi : Raw.index H≤6) (hz4 : ((Dr4410 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4410 H))) =
    (1*z^6) * T (iter 0 0 ((Dr4410 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop7x2 (hi : Raw.index H≤6) (hz0 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5410 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5410 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop8x0 (hi : Raw.index H≤6) (hz7 : ((Dr3410 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=224) (by decide) (by decide))
  have eq : (224:Form k) * (z^6 * T ((Dr5030 H))) =
    (-1120*z^6) * T (iter 0 0 ((Dr3410 H))) +
    (-16*z^1) * (Dr7001 (T H)) +
    (4*z^4) * (Dr8000 (T H)) +
    (140*z^0) * (Dr6101 (T H)) +
    (-140*z^2) * (Dr6200 (T H)) +
    (112*z^1) * (Dr5300 (T H)) +
    (-35*z^0) * (Dr4400 (T H)) + z^8 * (-65*z^4*T (Dr8000 H) +
    -340*z^3*T (Dr7100 H) +
    -686*z^2*T (Dr6200 H) +
    -644*z^1*T (Dr5300 H) +
    -245*z^0*T (Dr4400 H) +
    112*z^2*T (Dr7010 H) +
    560*z^1*T (Dr6110 H) +
    840*z^0*T (Dr5210 H) +
    56*z^0*T (Dr6020 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop8x1 (hi : Raw.index H≤6) (hz4 : ((Dr4410 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=672) (by decide) (by decide))
  have eq : (672:Form k) * (z^6 * T ((Dr6030 H))) =
    (-2520*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (-3024*z^6) * T (iter 0 0 ((Dr5220 H))) +
    (45*z^0) * (Dr8001 (T H)) +
    (28*z^3) * (Dr9000 (T H)) +
    (-180*z^2) * (Dr8100 (T H)) +
    (216*z^1) * (Dr7200 (T H)) +
    (-84*z^0) * (Dr6300 (T H)) + z^8 * (-25*z^4*T (Dr9000 H) +
    -180*z^3*T (Dr8100 H) +
    -504*z^2*T (Dr7200 H) +
    -672*z^1*T (Dr6300 H) +
    -378*z^0*T (Dr5400 H) +
    144*z^1*T (Dr7110 H) +
    504*z^0*T (Dr6210 H) +
    144*z^0*T (Dr7020 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop8x2 (hi : Raw.index H≤6) (hz1 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop9x0 (hi : Raw.index H≤6)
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
theorem wideTenDrop9x1 (hi : Raw.index H≤6) (hz8 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop9x2 (hi : Raw.index H≤6) (hz8 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr6030 H))) =
    (1*z^6) * T (iter 0 1 ((Dr5030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop9x3 (hi : Raw.index H≤6) (hz1 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop10x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) =
    (-4*z^2) * (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
    (3*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    (-6*z^0) * (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
    (12*z^1) * (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
    (-4*z^0) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-10*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    (4*z^3) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    (6*z^1) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    (6*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    (-6*z^0) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    (24*z^1) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-24*z^2) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) + z^8 * (-1*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
    -2*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0013 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi,expand0012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀)))) _) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀)))) _)) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀)))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop10x5 (hi : Raw.index H≤6) (hz5 : ((Dr5220 H))=0) (hz6 : ((Dr5301 H) + (Dr6111 H))=0) (hz8 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (3 * (Dr5220 H) + 2 * (Dr6030 H) + 3 * (Dr5301 H) + 18 * (Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=112) (by decide) (by decide))
  have eq : (112:Form k) * (z^7 * T (3 * (Dr5220 H) + 2 * (Dr6030 H) + 3 * (Dr5301 H) + 18 * (Dr6111 H))) =
    (336*z^7) * T (iter 0 0 ((Dr5220 H))) +
    (2016*z^7) * T (iter 0 0 ((Dr5301 H) + (Dr6111 H))) +
    (224*z^7) * T (iter 0 1 ((Dr5030 H))) +
    (5*z^1) * (Dr8001 (T H)) +
    (-5*z^2) * (Dr8010 (T H)) + z^8 * (30*z^2*T (Dr8001 H) +
    240*z^1*T (Dr7101 H) +
    840*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))) := by
    rw [expand000000003 α β hi,expand000000002 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr8010 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop10x6 (hi : Raw.index H≤6) (hz1 : ((Dr7030 H))=0) (hz2 : ((Dr6301 H))=0) (hz3 : ((Dr7111 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (3 * (Dr6220 H) + 2 * (Dr7030 H) + 3 * (Dr6301 H) + 18 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T (3 * (Dr6220 H) + 2 * (Dr7030 H) + 3 * (Dr6301 H) + 18 * (Dr7111 H))) =
    (2*z^7) * T (iter 0 0 ((Dr7030 H))) +
    (3*z^7) * T (iter 0 0 ((Dr6301 H))) +
    (18*z^7) * T (iter 0 0 ((Dr7111 H))) +
    (3*z^7) * T (iter 0 1 ((Dr5220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop11x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T ((D222 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T ((D222 H))) =
    (1*z^0) * (D222 (T H)) +
    (-1*z^3) * (pd 1 (pd 1 (pd 1 (T H)))) +
    (-3*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    (3*z^2) * (pd 1 (pd 1 (pd 2 (T H)))) + z^8 * (0) := by
    rw [expand222 α β hi,expand111 α β hi,expand122 α β hi,expand112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (P222 h₀) _) (dvdRight (P111 h₀) _)) (dvdRight (P122 h₀) _)) (dvdRight (P112 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop11x3 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=80) (by decide) (by decide))
  have eq : (80:Form k) * (z^5 * T ((pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) =
    (6*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (-30*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (-3*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (30*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (-6*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
    (15*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (30*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
    (-40*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^8 * (-2*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    3*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
    15*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
    10*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
    18*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
    30*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀)))))) _) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 h₀)))))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop11x4 (hi : Raw.index H≤6) (hz9 : ((Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((Dr4030 H))) =
    (1*z^5) * T (iter 0 0 ((Dr4030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop11x5 (hi : Raw.index H≤6) (hz8 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((Dr5030 H))) =
    (1*z^5) * T (iter 0 0 ((Dr5030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop11x6 (hi : Raw.index H≤6) (hz8 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((Dr6030 H))) =
    (1*z^5) * T (iter 0 1 ((Dr5030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop11x7 (hi : Raw.index H≤6) (hz1 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((Dr7030 H))) =
    (1*z^5) * T (iter 0 0 ((Dr7030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop12x0 (hi : Raw.index H≤6) (hz10 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr0410 H) + 4 * (Dr1220 H) + 4 * (Dr1301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=60) (by decide) (by decide))
  have eq : (60:Form k) * (z^4 * T ((Dr0410 H) + 4 * (Dr1220 H) + 4 * (Dr1301 H))) =
    (40*z^4) * T (iter 0 1 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (10*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    (-6*z^0) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (-60*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    (30*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (45*z^1) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (20*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    (-30*z^4) * (Dr4100 (T H)) +
    (-30*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    (-90*z^2) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (90*z^3) * (Dr3200 (T H)) +
    (-20*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    (30*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) + z^8 * (11*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
    35*z^1*T (Dr4100 H) +
    30*z^0*T (Dr3200 H)) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1310 h₀) _)) (dvdRight (Pr2120 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop12x3 (hi : Raw.index H≤6) (hz7 : ((Dr3410 H))=0) (hz8 : ((Dr5030 H))=0) (hz10 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr3410 H) + 4 * (Dr4220 H) + 4 * (Dr4301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=672) (by decide) (by decide))
  have eq : (672:Form k) * (z^6 * T ((Dr3410 H) + 4 * (Dr4220 H) + 4 * (Dr4301 H))) =
    (1512*z^6) * T (iter 0 0 ((Dr3410 H))) +
    (-896*z^6) * T (iter 0 0 ((Dr5030 H))) +
    (-224*z^6) * T (iter 0 4 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (-48*z^1) * (Dr7001 (T H)) +
    (-21*z^4) * (Dr8000 (T H)) +
    (-140*z^0) * (Dr6101 (T H)) +
    (160*z^2) * (Dr7010 (T H)) +
    (280*z^2) * (Dr6200 (T H)) +
    (-168*z^1) * (Dr5300 (T H)) +
    (-336*z^1) * (Dr6110 (T H)) +
    (168*z^0) * (Dr5210 (T H)) + z^8 * (105*z^4*T (Dr8000 H) +
    560*z^3*T (Dr7100 H) +
    1176*z^2*T (Dr6200 H) +
    1176*z^1*T (Dr5300 H) +
    490*z^0*T (Dr4400 H) +
    -168*z^2*T (Dr7010 H) +
    -672*z^1*T (Dr6110 H) +
    -840*z^0*T (Dr5210 H) +
    48*z^1*T (Dr7001 H) +
    336*z^0*T (Dr6101 H) +
    224*z^0*T (Dr6020 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000002 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00000012 α β hi,expand00000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀)))))))) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀)))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀)))))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop12x4 (hi : Raw.index H≤6) (hz4 : ((Dr4410 H))=0) (hz5 : ((Dr5220 H))=0) (hz6 : ((Dr5301 H) + (Dr6111 H))=0) (hz8 : ((Dr5030 H))=0) (hz10 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr4410 H) + 4 * (Dr5220 H) + 4 * (Dr5301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^6 * T ((Dr4410 H) + 4 * (Dr5220 H) + 4 * (Dr5301 H))) =
    (15*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (72*z^6) * T (iter 0 0 ((Dr5220 H))) +
    (72*z^6) * T (iter 0 0 ((Dr5301 H) + (Dr6111 H))) +
    (8*z^6) * T (iter 0 1 ((Dr5030 H))) +
    (-4*z^6) * T (iter 0 5 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop12x5 (hi : Raw.index H≤6) (hz0 : ((Dr5410 H))=0) (hz2 : ((Dr6301 H))=0) (hz5 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5410 H) + 4 * (Dr6220 H) + 4 * (Dr6301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5410 H) + 4 * (Dr6220 H) + 4 * (Dr6301 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5410 H))) +
    (4*z^6) * T (iter 0 0 ((Dr6301 H))) +
    (4*z^6) * T (iter 0 1 ((Dr5220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop13x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-3) ∣ T ((D123 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=3)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^3 * T ((D123 H))) =
    (-3*z^0) * (pd 0 (pd 3 (pd 3 (T H)))) +
    (-1*z^0) * (D222 (T H)) +
    (-3*z^0) * (D123 (T H)) +
    (3*z^1) * (pd 0 (pd 2 (pd 3 (T H)))) +
    (3*z^2) * (pd 0 (pd 1 (pd 3 (T H)))) +
    (3*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    (-3*z^3) * (pd 0 (pd 1 (pd 2 (T H)))) + z^9 * (1*z^0*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [expand033 α β hi,expand222 α β hi,expand123 α β hi,expand023 α β hi,expand013 α β hi,expand122 α β hi,expand012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 3 (divPart 3 h₀))) _) (dvdRight (P222 h₀) _)) (dvdRight (divPart 1 (divPart 2 (divPart 3 h₀))) _)) (dvdRight (P023 h₀) _)) (dvdRight (P013 h₀) _)) (dvdRight (P122 h₀) _)) (dvdRight (P012 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop13x4 (hi : Raw.index H≤6) (hz9 : ((Dr4030 H))=0) (hz12 : ((Dr0410 H) + 4 * (Dr1220 H) + 4 * (Dr1301 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=17640) (by decide) (by decide))
  have eq : (17640:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) =
    (560*z^6) * T (iter 0 0 ((Dr4030 H))) +
    (-2940*z^6) * T (iter 0 2 ((Dr0410 H) + 4 * (Dr1220 H) + 4 * (Dr1301 H))) +
    (-462*z^2) * (Dr6001 (T H)) +
    (-15*z^5) * (Dr7000 (T H)) +
    (588*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    (252*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    (980*z^3) * (Dr6010 (T H)) +
    (-413*z^4) * (Dr6100 (T H)) +
    (-210*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    (189*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (-735*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    (1050*z^3) * (Dr5200 (T H)) +
    (-455*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (-1470*z^2) * (Dr5110 (T H)) +
    (735*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) + z^9 * (-34*z^3*T (Dr7000 H) +
    -63*z^2*T (Dr6100 H) +
    -84*z^1*T (Dr5200 H) +
    -70*z^0*T (Dr4300 H) +
    -588*z^0*T (Dr6001 H) +
    -182*z^1*T (Dr6010 H) +
    -756*z^0*T (Dr5110 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000023 α β hi,expand0000013 α β hi,expand0000002 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000022 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000012 α β hi,expand0000122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀))))))) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀))))))) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀))))))) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 2 h₀))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop13x5 (hi : Raw.index H≤6) (hz7 : ((Dr3410 H))=0) (hz8 : ((Dr5030 H))=0) (hz10 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0) (hz12 : ((Dr0410 H) + 4 * (Dr1220 H) + 4 * (Dr1301 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr5111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=72) (by decide) (by decide))
  have eq : (72:Form k) * (z^6 * T ((Dr5111 H))) =
    (3*z^6) * T (iter 0 0 ((Dr3410 H))) +
    (-8*z^6) * T (iter 0 0 ((Dr5030 H))) +
    (4*z^6) * T (iter 0 4 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (-3*z^6) * T (iter 0 3 ((Dr0410 H) + 4 * (Dr1220 H) + 4 * (Dr1301 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop13x6 (hi : Raw.index H≤6) (hz5 : ((Dr5220 H))=0) (hz6 : ((Dr5301 H) + (Dr6111 H))=0) (hz8 : ((Dr5030 H))=0) (hz10 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^6 * T ((Dr6111 H))) =
    (-3*z^6) * T (iter 0 0 ((Dr5220 H))) +
    (-3*z^6) * T (iter 0 0 ((Dr5301 H) + (Dr6111 H))) +
    (-2*z^6) * T (iter 0 1 ((Dr5030 H))) +
    (1*z^6) * T (iter 0 5 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop13x7 (hi : Raw.index H≤6) (hz3 : ((Dr7111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7111 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideTenDrop14x0 (hi : Raw.index H≤6) (hz11 : ((D222 H))=0) (hz13 : ((D123 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-2) ∣ T ((pd 0 (pd 3 (pd 3 H)))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=2)
  apply strip_unit (small_unit (n:=108) (by decide) (by decide))
  have eq : (108:Form k) * (z^2 * T ((pd 0 (pd 3 (pd 3 H))))) =
    (-8*z^2) * T (iter 0 0 ((D222 H))) +
    (-72*z^2) * T (iter 0 0 ((D123 H))) +
    (-3*z^0) * (pd 1 (pd 1 (pd 3 (T H)))) +
    (-6*z^0) * (pd 0 (pd 2 (pd 3 (T H)))) +
    (6*z^1) * (pd 0 (pd 1 (pd 3 (T H)))) +
    (-1*z^2) * (pd 1 (pd 1 (pd 1 (T H)))) +
    (-3*z^0) * (pd 1 (pd 2 (pd 2 (T H)))) +
    (6*z^1) * (pd 1 (pd 1 (pd 2 (T H)))) +
    (6*z^1) * (pd 0 (pd 2 (pd 2 (T H)))) +
    (-6*z^2) * (pd 0 (pd 1 (pd 2 (T H)))) + z^8 * (1*z^0*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [expand113 α β hi,expand023 α β hi,expand013 α β hi,expand111 α β hi,expand122 α β hi,expand112 α β hi,expand022 α β hi,expand012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 1 (divPart 1 (divPart 3 h₀))) _)) (dvdRight (P023 h₀) _)) (dvdRight (P013 h₀) _)) (dvdRight (P111 h₀) _)) (dvdRight (P122 h₀) _)) (dvdRight (P112 h₀) _)) (dvdRight (divPart 0 (divPart 2 (divPart 2 h₀))) _)) (dvdRight (P012 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideTenDrop15x0 (hi : Raw.index H≤6) (hz10 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0) (hz11 : ((D222 H))=0) (hz12 : ((Dr0410 H) + 4 * (Dr1220 H) + 4 * (Dr1301 H))=0) (hz13 : ((D123 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T ((pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=1080) (by decide) (by decide))
  have eq : (1080:Form k) * (z^4 * T ((pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) =
    (-80*z^4) * T (iter 0 1 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (-80*z^4) * T (iter 0 2 ((D222 H))) +
    (-30*z^4) * T (iter 0 0 ((Dr0410 H) + 4 * (Dr1220 H) + 4 * (Dr1301 H))) +
    (-720*z^4) * T (iter 0 2 ((D123 H))) +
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
    (120*z^3) * (Dr3200 (T H)) +
    (-60*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    (-360*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    (-90*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) +
    (360*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) + z^10 * (3*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand00122 α β hi,expand00112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀))))) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1310 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))) _)) (dvdRight (Pr2120 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀))))) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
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

structure TenStep (H F : Form k) (n w : ℕ) : Prop where
  size : F.totalDegree≤10-n
  index : Raw.index F≤w
  height : ∀ d, F≠0 → altitude d F+n*d≤altitude d H

theorem TenStep.start (hu : Raw.index H=6) (hb : H.totalDegree≤10) : TenStep H H 0 6 :=
  ⟨hb,hu.le,fun d _ => by simp⟩

theorem TenStep.step {F : Form k} (h : TenStep H F n w) (i : Coord) : TenStep H (pd i F) (n+1) (w-i.val) := by
  refine ⟨(degree_step i h.size).trans (by omega), index_lo i h.index,?_⟩
  intro d hn
  have ht := h.height d (show F ≠ 0 from fun h => hn (by rw [h,map_zero]))
  have := partial_height i hn d
  rw [Nat.add_mul,one_mul];omega


theorem TenStep.stop {F : Form k} (h : TenStep H F 10 0) : pd 0 F = 0 := by
  have hd := (degreeOf_le_totalDegree F 0).trans h.size
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero]
  omega

theorem Trace.wideTen (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤10) (hs : topSlope H≤16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq8 : (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) < 1503832)
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1710978)
    (hq10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < 1950000)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 8 - 2) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 1 (pd 3 (pd 3 H)))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 10 - 4) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 3 (pd 3 (pd 3 H)))) := by
  have hz0 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideTenDrop0x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop0x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t)
    have ht := τ.tight
    omega
  have hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideTenDrop1x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop1x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t)
    have ht := τ.tight
    omega
  have hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideTenDrop2x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop2x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t)
    have ht := τ.tight
    omega
  have hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideTenDrop3x0 _ _ hu.le hz0 hz2 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop3x0 _ _ hu.le hz0 hz2 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t)
    have ht := τ.tight
    omega
  have hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideTenDrop4x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop4x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop4x1 _ _ hu.le hz0 (hp i).divides)
    have ht := τ.tight
    omega
  have hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideTenDrop5x0 _ _ hu.le hz4 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop5x0 _ _ hu.le hz4 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop5x1 _ _ hu.le hz0 hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).plus (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0)))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideTenDrop6x0 _ _ hu.le hz4 hz5 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop6x0 _ _ hu.le hz4 hz5 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop6x1 _ _ hu.le hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => wideTenDrop7x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop7x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop7x1 _ _ hu.le hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop7x2 _ _ hu.le hz0 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => wideTenDrop8x0 _ _ hu.le hz7 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop8x0 _ _ hu.le hz7 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop8x1 _ _ hu.le hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop8x2 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => wideTenDrop9x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop9x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop9x1 _ _ hu.le hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop9x2 _ _ hu.le hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop9x3 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (2) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (18) * (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (2) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (18) * (pd 0 (pd 1 (pd 2 (pd 3 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1)).times 3).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0)).times 2)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1)).times 3)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0)).times 18))
    have hv := τ.collectWide g hh hu hx hn 8 3 4 (by decide) (μ:=μ)
      (fun i => wideTenDrop10x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤4
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop10x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (2) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (18) * (pd 0 (pd 1 (pd 2 (pd 3 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 5≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop10x5 _ _ hu.le hz5 hz6 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop10x6 _ _ hu.le hz1 hz2 hz3 hz5 (hp i).divides)
    have ht := τ.tight
    omega
  have hz11 : ((pd 2 (pd 2 (pd 2 H))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 2 (pd 2 (pd 2 H)))) 3 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=1) ((((HugeStep.start hu (by omega)).step 2).step 2).step 2))
    have hv := τ.collectWide g hh hu hx hn 8 3 2 (by decide) (μ:=μ)
      (fun i => wideTenDrop11x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop11x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((pd 2 (pd 2 (pd 2 H)))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤9 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop11x3 _ _ hu.le (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop11x4 _ _ hu.le hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop11x5 _ _ hu.le hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop11x6 _ _ hu.le hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop11x7 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz12 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0)).times 4)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0)).times 4))
    have hv := τ.collectWide g hh hu hx hn 8 4 2 (by decide) (μ:=μ)
      (fun i => wideTenDrop12x0 _ _ hu.le hz10 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop12x0 _ _ hu.le hz10 (hp i).divides) t)
        by_cases hupp : 6≤t
        · have he : iter 0 6 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤7 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop12x3 _ _ hu.le hz7 hz8 hz10 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop12x4 _ _ hu.le hz4 hz5 hz6 hz8 hz10 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop12x5 _ _ hu.le hz0 hz2 hz5 (hp i).divides)
    have ht := τ.tight
    omega
  have hz13 : ((pd 1 (pd 2 (pd 3 H))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 2 (pd 3 H)))) 3 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=1) ((((HugeStep.start hu (by omega)).step 3).step 2).step 1))
    have hv := τ.collectWide g hh hu hx hn 9 3 3 (by decide) (μ:=μ)
      (fun i => wideTenDrop13x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideTenDrop13x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((pd 1 (pd 2 (pd 3 H)))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TenStep.stop (((((((((((TenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤9 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop13x4 _ _ hu.le hz9 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop13x5 _ _ hu.le hz7 hz8 hz10 hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop13x6 _ _ hu.le hz5 hz6 hz8 hz10 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideTenDrop13x7 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => wideTenDrop14x0 _ _ hu.le hz11 hz13 (hp i).divides,fun i => wideTenDrop15x0 _ _ hu.le hz10 hz11 hz12 hz13 (hp i).divides⟩

end Aster71.Swell
end
end SpotBalance
end

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
namespace Aster71.Fibre.Ledger

def ratesTen : List Rate := [
  ⟨1495776, 8, 1939930, 10⟩]

def tableTen : List Dual := [
  ⟨0, 1, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 2, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 3, 0, 0⟩⟩,
  ⟨0, 3, 15, 15, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 7, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 3, 0, 0⟩⟩,
  ⟨0, 2, 8, 12, ⟨0, 2, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 7, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 7, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 7, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 6, ⟨0, 6, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 1, 18, 18, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨2, 4, 30, 30, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 8, 46, 46, ⟨0, 0, 0, 0⟩, ⟨1, 4, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 10, 18, ⟨0, 4, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 5, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 3, 30, 30, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨10, 3, 62, 62, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨8, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 5, 24, 24, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 3, 0, 4, 0, 0⟩⟩,
  ⟨8, 25, 156, 156, ⟨0, 0, 0, 0⟩, ⟨1, 8, 0, 0⟩, ⟨14, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 5, 40, 40, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨17, 8, 109, 109, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0⟩⟩,
  ⟨14, 39, 220, 220, ⟨0, 0, 0, 0⟩, ⟨3, 14, 0, 0⟩, ⟨16, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 23, 130, 130, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨18, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 7, 48, 48, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨26, 15, 160, 160, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨14, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 18, 92, 92, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 9, 54, 54, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨10, 5, 50, 50, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨4, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 11, 58, 58, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 11, 58, 58, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 5, 6, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 1, 15, 15, ⟨0, 0, 0, 0⟩, ⟨0, 4, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 1, 5, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 17, 17, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 10, 12, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 4, 25, 25, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 5, 28, 28, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 8, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 8, 14, ⟨3, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 8, ⟨3, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 8, ⟨4, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 8, ⟨5, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 8, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 6, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩]

theorem checkTen : checkList 6 8 0 2 ratesTen (shapes 8) tableTen = true := by decide +kernel

def ratesEleven : List Rate := [
  ⟨1626847, 9, 1839706, 10⟩]

def tableEleven : List Dual := [
  ⟨0, 1, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 7, 8, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨6, 2, 24, 24, ⟨0, 0, 0, 0⟩, ⟨0, 0, 6, 0⟩, ⟨0, 1, 0, 5, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨1, 0, 1, 5, ⟨0, 0, 4, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩⟩,
  ⟨0, 2, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 3, 0, 0⟩⟩,
  ⟨0, 4, 18, 18, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 7, 0, 0⟩⟩,
  ⟨0, 3, 15, 15, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 16, 16, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 7, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 3, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0⟩⟩,
  ⟨0, 2, 8, 12, ⟨0, 2, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 7, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 7, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 7, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 7, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 6, ⟨0, 6, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 3, 21, 21, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 3, 0, 6, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨2, 4, 32, 32, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 8, 36, 36, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 2, 0, 10, 0, 0⟩⟩,
  ⟨3, 12, 66, 66, ⟨0, 0, 0, 0⟩, ⟨0, 4, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 18, 18, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 3, 0, 10, 0, 0⟩⟩,
  ⟨0, 2, 8, 10, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 6, ⟨0, 6, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨9, 3, 66, 66, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨7, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 14, 14, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 3, 0, 0⟩⟩,
  ⟨1, 5, 26, 26, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 5, 0, 9, 0, 0⟩⟩,
  ⟨6, 21, 134, 134, ⟨0, 0, 0, 0⟩, ⟨1, 7, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 3, 15, 15, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 14, 20, ⟨0, 3, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 6, 42, 42, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨8, 4, 60, 60, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨3, 5, 33, 33, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 5, 0, 4, 0, 0⟩⟩,
  ⟨11, 42, 234, 234, ⟨0, 0, 0, 0⟩, ⟨3, 14, 0, 0⟩, ⟨16, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 23, 127, 127, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨17, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 8, 50, 50, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨25, 15, 180, 180, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨13, 0, 0, 0, 0, 0⟩⟩,
  ⟨19, 62, 314, 314, ⟨0, 0, 0, 0⟩, ⟨5, 24, 0, 0⟩, ⟨18, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 19, 94, 94, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 38, 170, 170, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨30, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 10, 56, 56, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨9, 6, 60, 60, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨4, 0, 0, 0, 0, 0⟩⟩,
  ⟨3, 56, 246, 246, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨26, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 12, 60, 60, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨53, 30, 288, 288, ⟨0, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩, ⟨18, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 14, 62, 62, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨3, 14, 62, 62, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 6, 7, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 3, 3, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 2, 8, 10, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 1, 6, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 18, 18, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 10, 12, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 4, 26, 26, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨3, 11, 57, 57, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨13, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 6, 30, 30, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 8, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 5, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 8, 14, ⟨3, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 0, 6, 6, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 8, ⟨3, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 3, 4, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 4, 14, ⟨5, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 8, ⟨4, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 8, ⟨5, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 8, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 1, 8, ⟨7, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 7, ⟨7, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩]

theorem checkEleven : checkList 7 8 1 2 ratesEleven (shapes 9) tableEleven = true := by decide +kernel

end Aster71.Fibre.Ledger
end

section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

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
  {R H F : Form k} {D : Polynomial k} {S : Axis k}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv
open Aster71.Contact.Triple Bevel


open Aster71.Fibre Aster71.Fibre.Ledger
theorem Trace.fibreTen (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 10) (hs : topSlope H ≤ 16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1710978 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1503832 ≤ (∑ i, (8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) ∨
    1950000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hz,hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 8) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.wideTen g hh hu (by omega) hs hp hx hz hy
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 6) (p := 0) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 2) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkTen M.key
    (s := ⟨1495776,8,1939930,10⟩) (by simp [ratesTen])
  change 1495776+8*D.natDegree ≤ (∑ i, (8-μ i)) + altitude (131071+D.natDegree) H ∨
    1939930+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreEleven (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 11) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1673444 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1841044 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 9) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.wideMid g hh hu (by omega) hs hp (by omega) (by omega)
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 3) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 4) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkWideEleven M.key
    (s := ⟨1664381,9,1830974,10⟩) (by simp [ratesWideEleven])
  change 1664381+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1830974+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreHigh (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1681000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1793000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 10) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.wideHigh g hh hu (by omega) hs hp (by omega)
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 3) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 6) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkHigh M.key
    (s := ⟨1671937,9,1782930,10⟩) (by simp [ratesHigh])
  change 1671937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1782930+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreLow (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1635910 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1849776 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 10) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.widePair g hh hu (by omega) hs hp (by omega) (by omega)
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 1) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 2) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkLow M.key
    (s := ⟨1626847,9,1839706,10⟩) (by simp [ratesLow])
  change 1626847+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1839706+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreMidA (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1670000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1815000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 10) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.wideMid g hh hu (by omega) hs hp (by omega) (by omega)
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 3) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 4) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkMid M.key
    (s := ⟨1660937,9,1804930,10⟩) (by simp [ratesMid])
  change 1660937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1804930+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreMidB (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1650000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1821800 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 10) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.wideMid g hh hu (by omega) hs hp (by omega) (by omega)
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 3) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 4) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkMid M.key
    (s := ⟨1640937,9,1811730,10⟩) (by simp [ratesMid])
  change 1640937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1811730+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreFineA (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1646000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1826000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 10) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.wideMid g hh hu (by omega) hs hp (by omega) (by omega)
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 3) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 4) hu (by omega) hp hb')
  have hk : (M.e,M.m) ∈ regularShapes := by
    refine List.mem_filter.mpr ⟨M.key,?_⟩
    cases h : irregular (M.e,M.m) with
    | false => rfl
    | true =>
      have hI := irregular_credit h0 M (grid_inj ρ) ca h
      change 1646000 ≤ (∑ i, (9-μ i)) + _ + _ at hI
      omega
  have hr := M.totals.claim h0 ca cb checkFine hk
    (s := ⟨1636937,9,1815930,10⟩) (by simp [ratesFine])
  change 1636937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1815930+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreFineB (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1640000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1828500 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 10) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.wideMid g hh hu (by omega) hs hp (by omega) (by omega)
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 3) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 8) (p := 4) hu (by omega) hp hb')
  have hk : (M.e,M.m) ∈ regularShapes := by
    refine List.mem_filter.mpr ⟨M.key,?_⟩
    cases h : irregular (M.e,M.m) with
    | false => rfl
    | true =>
      have hI := irregular_credit h0 M (grid_inj ρ) ca h
      change 1646000 ≤ (∑ i, (9-μ i)) + _ + _ at hI
      omega
  have hr := M.totals.claim h0 ca cb checkFine hk
    (s := ⟨1630937,9,1818430,10⟩) (by simp [ratesFine])
  change 1630937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    1818430+10*D.natDegree ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H at hr
  omega

theorem Trace.fibreStair (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1681000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    (1670000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∧
      1793000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree)) ∨
    (1650000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∧
      1815000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree)) ∨
    (1646000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∧
      1821800 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree)) ∨
    (1640000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∧
      1826000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree)) ∨
    (1635910 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∧
      1828500 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree)) ∨
    1846000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) := by
  have h1 := τ.fibreHigh g hh hu ht hb hs hp
  have h2 := τ.fibreMidA g hh hu ht hb hs hp
  have h3 := τ.fibreMidB g hh hu ht hb hs hp
  have h4 := τ.fibreFineA g hh hu ht hb hs hp
  have h5 := τ.fibreFineB g hh hu ht hb hs hp
  have h6 := τ.fibreLow g hh hu ht hb hs hp
  rcases h1 with h1|h1
  · exact .inl h1
  right
  rcases h2 with h2|h2
  · exact .inl ⟨h2,h1⟩
  right
  rcases h3 with h3|h3
  · exact .inl ⟨h3,h2⟩
  right
  rcases h4 with h4|h4
  · exact .inl ⟨h4,h3⟩
  right
  rcases h5 with h5|h5
  · exact .inl ⟨h5,h4⟩
  right
  rcases h6 with h6|h6
  · exact .inl ⟨h6,h5⟩
  · exact .inr ((by decide : 1846000 ≤ 1849776).trans h6)

end Aster71.Swell
end
end
end UnitFibreGrants

section UnitFibreNine
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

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
  {R H F : Form k} {D : Polynomial k} {S : Axis k}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv
open Aster71.Contact.Triple Bevel


open Aster71.Fibre Aster71.Fibre.Ledger


theorem Trace.fibreNine (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1586625 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) := by
  rcases τ.fibreLow g hh hu ht hb hs hp with h9 | h10
  · omega
  have hsum : (∑ i, (10-μ i)) ≤ (∑ i, (9-μ i)) + 262144 := by
    have h := sum_le_sum (s := univ) fun i _ => show 10-μ i ≤ (9-μ i)+1 by omega
    rw [sum_add_distrib] at h
    simpa only [sum_const, card_univ, IRSProfile.card_index, smul_eq_mul, mul_one] using h
  omega


end Aster71.Swell
end
end UnitFibreNine
