import ProximityPrize.SubmissionLower.PinCore
set_option linter.all false
set_option Elab.async false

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
    decide (k*(k*(247500+(u-4368)) + 2*b*k + 2*k*(39*178363-j*(131071-u))
      - k*k*(131071-u) - 247500*Quota71.loss k (39-j)) ≤ q)
theorem below {b a e v u q : ℕ} (hl : 4368 ≤ b) (hb : b ≤ v)
    (ht : b+a+e ≤ u) (h : scan v u q = true) :
    Pin71.Quota 54 39 (247500+a+e) b 178363 (131071+b-a-2*b) q := by
  have hd : 131071-u ≤ 131071+b-a-2*b := by omega
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  refine le_trans ?_ (of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega))))
  apply Nat.mul_le_mul_left
  have hz := Nat.mul_le_mul_left k (show 247500+a+e ≤ 247500+(u-4368) by omega)
  have hx := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
  have hy := Nat.mul_le_mul_left (2*k)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (39*178363))
  have hw := Nat.mul_le_mul_left (k*k) hd
  have hn := Nat.mul_le_mul_right (Quota71.loss k (39-j)) (show 247500 ≤ 247500+a+e by omega)
  omega
theorem scan15091 : scan 15091 15091 3977093349 = true := by decide +kernel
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
    (hc : 780*(247500+a+e)*(H+1)+(1485*b*(H+1)+27720*b*1+
       (1485*b*(H+1)+27720*b*2130706433))+1485*(131071+b-a)*(H+1) <
        55*(39*178363+108*b)*(H+1)) :
    fastSpace 54 (39*178363+108*b) (131071+b-a) H (247500+a+e) 39 b 54 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
abbrev Covers (b a e H q : ℕ) := Pin71.Profile 2130706433 Box71.fieldSize73
  173268438984718289 (247500+a+e) b 178363 (131071+b-a) 39 54
  (39*178363+108*b) H 600000000 q
theorem profile {b a e : ℕ} (hb : 4368 ≤ b) (hu : b+a ≤ 15091)
    (hd : 127607 ≤ 131071+b-a) (he : e = 0) : ∃ H q, Covers b a e H q := by
  subst e
  refine ⟨250000000000,3977093349,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
end Koala73.Slices.Orbit.Hemlock7101
end
end
