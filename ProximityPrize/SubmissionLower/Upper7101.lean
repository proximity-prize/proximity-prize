import ProximityPrize.SubmissionLower.Pin7101

/- Full grid version of the quota estimate from Estuary007. -/
namespace Koala73.Polar.Full7101
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open Finset
def scan (u q : ℕ) : Bool :=
  (List.range 45).all fun k => (List.range (45-k)).all fun j =>
    decide (k*(k*262144 + 2*u*k + 2*k*(30*178402-j*(131071-u))
      - k*k*(131071-u) - 262144*Quota71.loss k (30-j)) ≤ q)
theorem of_scan {u q : ℕ} (h : scan u q = true) :
    Pin71.Quota 44 30 262144 u 178402 (131071-u) q := by
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem below {u q b a : ℕ} (hu : b+a ≤ u)
    (hc : Pin71.Quota 44 30 262144 u 178402 (131071-u) q) :
    Pin71.Quota 44 30 262144 b 178402 (131071+b-a-2*b) q := by
  have hb : b ≤ u := by omega
  have hd : 131071-u ≤ 131071+b-a-2*b := by omega
  intro k j hk hkj
  refine le_trans ?_ (hc k j hk hkj)
  apply Nat.mul_le_mul_left
  have h₁ := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
  have h₂ := Nat.mul_le_mul_left (2*k)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (30*178402))
  have h₃ := Nat.mul_le_mul_left (k*k) hd
  omega
theorem toll_c (n H : ℕ) : toll 44 H n 30 0 = 465*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 30, (30-i.val)) = 465 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 44*p ≤ H) :
    feeFast 44 H b 44 p = 990*b*(H+1)+15180*b*p :=
  fast_exact (t:=14190) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    45*E*(H+1) ≤ supply 44 E d H+990*d*(H+1) :=
  supply_floor (M:=44) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 44*2130706433 ≤ H)
    (hc : 465*262144*(H+1)+(990*b*(H+1)+15180*b*1+
       (990*b*(H+1)+15180*b*2130706433))+990*(131071+b-a)*(H+1) <
        45*(30*178402+2*44*b)*(H+1)) :
    fastSpace 44 (30*178402+2*44*b) (131071+b-a) H 262144 30 b 44 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
theorem scan11300 : Pin71.Quota 44 30 262144 11300 178402 (131071-11300) 1670267379 :=
  of_scan (by decide +kernel)
theorem scan12500 : Pin71.Quota 44 30 262144 12500 178402 (131071-12500) 1744754979 :=
  of_scan (by decide +kernel)
theorem scan15091 : Pin71.Quota 44 30 262144 15091 178402 (131071-15091) 1906797656 :=
  of_scan (by decide +kernel)
theorem covers {b a : ℕ} (hl : 11220 ≤ b+a) (hu : b+a ≤ 15091) :
    ∃ H q, Pin71.Profile 2130706433 Box71.fieldSize73 245700000000000000 262144 b 178402
      (131071+b-a) 30 44 (30*178402+2*44*b) H 500000000 q := by
  by_cases case12501 : 12501 ≤ b+a
  · refine ⟨500000000000,1906797656,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case11301 : 11301 ≤ b+a
  · refine ⟨1000000000000,1744754979,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
        ?_,?_,by decide,?_,?_,below (by omega) scan12500,by decide,?_,?_,?_,?_⟩ <;>
        (try simp only [Box71.fieldSize73]) <;> omega
  refine ⟨1240000000000,1670267379,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan11300,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
end Koala73.Polar.Full7101
