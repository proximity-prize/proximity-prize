import ProximityPrize.SubmissionLower.PinCore

set_option linter.unusedSectionVars false

/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- HemlockTable71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock7101
open Koala73.Polar
def scan (b u q : ℕ) : Bool :=
  (List.range 55).all fun k => (List.range (55-k)).all fun j =>
    decide (k*(k*(249020+(u-4368)) + 2*b*k + 2*k*(39*178460-j*(131071-u))
      - k*k*(131071-u) - 249020*Quota71.loss k (39-j)) ≤ q)
theorem below {b a e v u q : ℕ} (hl : 4368 ≤ b) (hb : b ≤ v)
    (ht : b+a+e ≤ u) (h : scan v u q = true) :
    Pin71.Quota 54 39 (249020+a+e) b 178460 (131071+b-a-2*b) q := by
  have hd : 131071-u ≤ 131071+b-a-2*b := by omega
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  refine le_trans ?_ (of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega))))
  apply Nat.mul_le_mul_left
  have hz := Nat.mul_le_mul_left k (show 249020+a+e ≤ 249020+(u-4368) by omega)
  have hx := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
  have hy := Nat.mul_le_mul_left (2*k)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (39*178460))
  have hw := Nat.mul_le_mul_left (k*k) hd
  have hn := Nat.mul_le_mul_right (Quota71.loss k (39-j)) (show 249020 ≤ 249020+a+e by omega)
  omega
theorem scan15091 : scan 15091 15091 3939910905 = true := by decide +kernel
theorem scan12000 : scan 12000 12000 3562521984 = true := by decide +kernel
theorem scan9000 : scan 9000 9000 3205636455 = true := by decide +kernel
theorem scan7000 : scan 7000 7000 2972426400 = true := by decide +kernel
theorem scan5296 : scan 5296 5296 2778852000 = true := by decide +kernel
theorem scan4600 : scan 4600 4600 2699786400 = true := by decide +kernel
theorem scan4380 : scan 4380 4380 2674794400 = true := by decide +kernel
end Koala73.Slices.Orbit.Hemlock7101
end
end

/- HemlockRate71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock7101
open Finset Koala73.Polar
theorem toll_c (n H : ℕ) : toll 54 H n 39 0 = 780*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 39, (39-i.val)) = 780 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 54*p ≤ H) :
    feeFast 54 H b 54 p = 1485*b*(H+1)+27720*b*p :=
  fast_exact (t:=26235) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    55*E*(H+1) ≤ supply 54 E d H+1485*d*(H+1) :=
  supply_floor (M:=54) (by decide +kernel) E d H
theorem room_enough (b a e H : ℕ)
    (hh : 54*2130706433 ≤ H)
    (hc : 780*(249020+a+e)*(H+1)+(1485*b*(H+1)+27720*b*1+
       (1485*b*(H+1)+27720*b*2130706433))+1485*(131071+b-a)*(H+1) <
        55*(39*178460+108*b)*(H+1)) :
    fastSpace 54 (39*178460+108*b) (131071+b-a) H (249020+a+e) 39 b 54 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
abbrev Covers (b a e H q : ℕ) := Pin71.Profile 2130706433 Box71.fieldSize73
  173268438984718289 (249020+a+e) b 178460 (131071+b-a) 39 54
  (39*178460+108*b) H 600000000 q
theorem profile {b a e : ℕ} (hb : 4368 ≤ b) (hu : b+a ≤ 15091)
    (hd : 127607 ≤ 131071+b-a) (he : e = 0) : ∃ H q, Covers b a e H q := by
  subst e
  by_cases case12001 : 12001 ≤ b+a
  · refine ⟨354000000000,3939910905,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case9001 : 9001 ≤ b+a
  · refine ⟨430000000000,3562521984,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) scan12000,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case7001 : 7001 ≤ b+a
  · refine ⟨518000000000,3205636455,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) scan9000,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case5297 : 5297 ≤ b+a
  · refine ⟨588000000000,2972426400,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) scan7000,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case4601 : 4601 ≤ b+a
  · refine ⟨655000000000,2778852000,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) scan5296,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case4381 : 4381 ≤ b+a
  · refine ⟨685000000000,2699786400,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) scan4600,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  refine ⟨695000000000,2674794400,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) scan4380,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
end Koala73.Slices.Orbit.Hemlock7101
end
end
