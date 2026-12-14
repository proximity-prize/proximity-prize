import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]

/-- Normalize the fourth-power companion identity by its nonzero root. -/
theorem terminal_normalized_fourth (D V S Y zd z a Z G yd f W C₄ : E)
    (Vn : V≠0) (Sn : S≠0) (Yn : Y≠0) (fn : f≠0) (Wn : W≠0)
    (zp : z^4=zd) (cp : C₄^4=V*S*Y) (dw : D=f*W)
    (rel : V*S*Y+zd*(D*V)^4=zd*a*Z^2*S^2/V+(G/D)*S*Y*yd*f*V) :
    (z*(D*V)/C₄+1)^4=zd*a*Z^2*S/(V^2*Y)+G*yd/W := by
  have expand (U : E) : (U+1)^4=U^4+1 := by
    simp only [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,one_pow]
  have non := mul_ne_zero (mul_ne_zero Vn Sn) Yn
  rw [expand,div_pow,mul_pow,zp,cp]
  calc
    _ = (V*S*Y+zd*(D*V)^4)/(V*S*Y) := by rw [add_div,div_self non,add_comm]
    _ = (zd*a*Z^2*S^2/V+(G/D)*S*Y*yd*f*V)/(V*S*Y) := by rw [rel]
    _ = _ := by
      rw [dw]
      field_simp
      <;> ring

omit [CharP F 2] in
theorem terminal_normalized_order (x : F) (D V S Y zd z C₄ : E)
    (Dn : D≠0) (Vn : V≠0) (Sn : S≠0) (Yn : Y≠0) (zn : z≠0) (cn : C₄≠0)
    (zp : z^4=zd) (cp : C₄^4=V*S*Y) :
    4*ord x (z*(D*V)/C₄)=ord x zd+4*ord x D+3*ord x V-ord x S-ord x Y := by
  have oz := congrArg (ord x) zp
  have oc := congrArg (ord x) cp
  rw [ord_pow x zn] at oz
  rw [ord_pow x cn,ord_mul x (mul_ne_zero Vn Sn) Yn,ord_mul x Vn Sn] at oc
  rw [ord_div x (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn,
    ord_mul x zn (mul_ne_zero Dn Vn),ord_mul x Dn Vn]
  push_cast at oz oc
  linarith only [oz,oc]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
