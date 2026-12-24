import ProximityPrize.SubmissionLower.Pin7101

/- Full grid version of the quota estimate from Estuary007. -/
namespace Koala73.Polar.Full7101
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open Finset
def scan (u q : ℕ) : Bool :=
  (List.range 42).all fun k => (List.range (42-k)).all fun j =>
    decide (k*(k*262144 + 2*u*k + 2*k*(28*178460-j*(131071-u))
      - k*k*(131071-u) - 262144*Quota71.loss k (28-j)) ≤ q)
theorem of_scan {u q : ℕ} (h : scan u q = true) :
    Pin71.Quota 41 28 262144 u 178460 (131071-u) q := by
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem below {u q b a : ℕ} (hu : b+a ≤ u)
    (hc : Pin71.Quota 41 28 262144 u 178460 (131071-u) q) :
    Pin71.Quota 41 28 262144 b 178460 (131071+b-a-2*b) q := by
  have hb : b ≤ u := by omega
  have hd : 131071-u ≤ 131071+b-a-2*b := by omega
  intro k j hk hkj
  refine le_trans ?_ (hc k j hk hkj)
  apply Nat.mul_le_mul_left
  have h₁ := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
  have h₂ := Nat.mul_le_mul_left (2*k)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (28*178460))
  have h₃ := Nat.mul_le_mul_left (k*k) hd
  omega
theorem toll_c (n H : ℕ) : toll 41 H n 28 0 = 406*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 28, (28-i.val)) = 406 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 41*p ≤ H) :
    feeFast 41 H b 41 p = 861*b*(H+1)+12341*b*p :=
  fast_exact (t:=11480) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    42*E*(H+1) ≤ supply 41 E d H+861*d*(H+1) :=
  supply_floor (M:=41) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 41*2130706433 ≤ H)
    (hc : 406*262144*(H+1)+(861*b*(H+1)+12341*b*1+
       (861*b*(H+1)+12341*b*2130706433))+861*(131071+b-a)*(H+1) <
        42*(28*178460+2*41*b)*(H+1)) :
    fastSpace 41 (28*178460+2*41*b) (131071+b-a) H 262144 28 b 41 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
theorem scan11224 : Pin71.Quota 41 28 262144 11224 178460 (131071-11224) 1370700619 :=
  of_scan (by decide +kernel)
theorem scan11250 : Pin71.Quota 41 28 262144 11250 178460 (131071-11250) 1372024877 :=
  of_scan (by decide +kernel)
theorem scan11500 : Pin71.Quota 41 28 262144 11500 178460 (131071-11500) 1384758127 :=
  of_scan (by decide +kernel)
theorem scan12500 : Pin71.Quota 41 28 262144 12500 178460 (131071-12500) 1435691127 :=
  of_scan (by decide +kernel)
theorem scan15091 : Pin71.Quota 41 28 262144 15091 178460 (131071-15091) 1567658530 :=
  of_scan (by decide +kernel)
theorem covers {b a : ℕ} (hl : 11220 ≤ b+a) (hu : b+a ≤ 15091) :
    ∃ H q, Pin71.Profile 2130706433 Box71.fieldSize73 186150464405449706 262144 b 178460
      (131071+b-a) 28 41 (28*178460+2*41*b) H 500000000 q := by
  by_cases case12501 : 12501 ≤ b+a
  · refine ⟨957900000000,1567658530,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case11501 : 11501 ≤ b+a
  · refine ⟨1129700000000,1435691127,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan12500,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case11251 : 11251 ≤ b+a
  · refine ⟨1204800000000,1384758127,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan11500,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case11225 : 11225 ≤ b+a
  · refine ⟨1224400000000,1372024877,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan11250,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  refine ⟨1226500000000,1370700619,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan11224,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
end Koala73.Polar.Full7101
