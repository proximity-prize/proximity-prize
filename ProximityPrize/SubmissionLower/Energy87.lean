import ProximityPrize.SubmissionLower.Rank80
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
namespace Rank87

theorem energy {a y b u t v K m : ℕ}
    (cap:2*b*u < 9*K) (hb:0<b) (hu:0<u)
    (ht:9*t ≤ 10*b) (hv:9*v ≤ 10*u)
    (m1:1 ≤ m) (m2:m ≤ 10) (edge:K ≤ y*t+v*a)
    (own:2 ≤ m → (m-1)*K ≤ y*a+y*a) :
    2*b*u*m < 10*(a*u+b*y):=by
  by_cases only : m=1
  · subst m
    rw [mul_one]
    have h1:=Nat.mul_le_mul_right y ht
    have h2:=Nat.mul_le_mul_right a hv
    nlinarith only [cap,h1,h2,edge]
  have big:=own (by omega)
  have scalar:9*m^2 ≤ 100*(m-1):=by
    interval_cases m <;> first | omega | decide
  have sq:b*u*m^2 < 100*(a*y):=by
    have up:=Nat.mul_le_mul_left (b*u) scalar
    have low:=Nat.mul_lt_mul_of_pos_right cap (show 0<m-1 by omega)
    nlinarith only [up,low,big]
  have pos:0<b*u:=Nat.mul_pos hb hu
  have target:(2*b*u*m)^2 < (10*(a*u+b*y))^2:=by
    have strict:=Nat.mul_lt_mul_of_pos_right sq pos
    nlinarith only [strict,sq_nonneg ((a:ℤ)*u-(b:ℤ)*y)]
  exact lt_of_not_ge (fun h => target.not_ge (Nat.pow_le_pow_left h _))

end Rank87
