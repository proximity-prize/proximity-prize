import ProximityPrize.SubmissionLower.Pin7101
import ProximityPrize.SubmissionLower.Slope7101
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section Upper7101
/- Full grid version of the quota estimate from Estuary007. -/
namespace Koala73.Polar.Full7101
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open Finset
def scan (u q : ℕ) : Bool :=
  (List.range 45).all fun k => (List.range (45-k)).all fun j =>
    decide (k*(k*262144 + 2*u*k + 2*k*(30*178344-j*(131071-u))
      - k*k*(131071-u) - 262144*Quota71.loss k (30-j)) ≤ q)
theorem of_scan {u q : ℕ} (h : scan u q = true) :
    Pin71.Quota 44 30 262144 u 178344 (131071-u) q := by
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem below {u q b a : ℕ} (hu : b+a ≤ u)
    (hc : Pin71.Quota 44 30 262144 u 178344 (131071-u) q) :
    Pin71.Quota 44 30 262144 b 178344 (131071+b-a-2*b) q := by
  have hb : b ≤ u := by omega
  have hd : 131071-u ≤ 131071+b-a-2*b := by omega
  intro k j hk hkj
  refine le_trans ?_ (hc k j hk hkj)
  apply Nat.mul_le_mul_left
  have h₁ := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
  have h₂ := Nat.mul_le_mul_left (2*k)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (30*178344))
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
        45*(30*178344+2*44*b)*(H+1)) :
    fastSpace 44 (30*178344+2*44*b) (131071+b-a) H 262144 30 b 44 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
theorem scan11300 : Pin71.Quota 44 30 262144 11300 178344 (131071-11300) 1668372519 :=
  of_scan (by decide +kernel)
theorem scan12500 : Pin71.Quota 44 30 262144 12500 178344 (131071-12500) 1742860119 :=
  of_scan (by decide +kernel)
theorem scan15091 : Pin71.Quota 44 30 262144 15091 178344 (131071-15091) 1904786216 :=
  of_scan (by decide +kernel)
theorem covers {b a : ℕ} (hl : 11290 ≤ b+a) (hu : b+a ≤ 15091) :
    ∃ H q, Pin71.Profile 2130706433 Box71.fieldSize73 245700000000000000 262144 b 178344
      (131071+b-a) 30 44 (30*178344+2*44*b) H 500000000 q := by
  by_cases case12501 : 12501 ≤ b+a
  · refine ⟨280000000000,1904786216,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case11320 : 11320 ≤ b+a
  · refine ⟨1200000000000,1742860119,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
        ?_,?_,by decide,?_,?_,below (by omega) scan12500,by decide,?_,?_,?_,?_⟩ <;>
        (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case11301 : 11301 ≤ b+a
  · refine ⟨1250000000000,1742860119,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
        ?_,?_,by decide,?_,?_,below (by omega) scan12500,by decide,?_,?_,?_,?_⟩ <;>
        (try simp only [Box71.fieldSize73]) <;> omega
  refine ⟨1318000000000,1668372519,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan11300,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
end Koala73.Polar.Full7101
end Upper7101

section Reduction7101
/- Reduction of the 71.11 target to a scalar estimate and the remaining chord range. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p)
open scoped Classical
open Twin Koala73.Polar Chord

namespace Hemlock7101
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {g F : Decoders} {t : Finset K} {a : ℕ}
variable {w : K} {B V : Polynomial K} {r : I → K}

theorem upper (h : Chord r g t B V F a w)
    (ht : 245700000000000000 ≤ t.card)
    (hm : ∀ z ∈ t, 178344 ≤ (marks r (g z)).card) :
    B.natDegree + a ≤ 11289 := by
  by_contra! hbig
  obtain ⟨H,q,hq⟩ := Full7101.covers hbig (h.scale_joint (by omega))
  obtain ⟨L,hl,hcard⟩ := exists_subset_card_eq ht
  have hp : ∀ z ∈ t, 178344 ≤ (univ ∩ marks r (g z)).card := by simpa using hm
  obtain ⟨U,hU⟩ := on_grid h hp (Y₀:=arena) (by exact Subset.rfl) hl
  have hv : Fintype.card K = Box71.fieldSize73 := Sol1.C64.native_field_card
  have hD : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hT : L.Nonempty := card_pos.mp (by omega)
  have hc : Pin71.Profile p (Fintype.card K) L.card arena.card
      (primary B V F w).D.natDegree 178344 (131071+B.natDegree-a)
      30 44 (30*178344+2*44*B.natDegree) H 500000000 q := by
    rw [hv,hcard,size_arena]
    exact hq
  have hI : Pin71.Impossible K p := Pin71.impossible
  exact hI hU (h.primary_works hl) (h.secondary_works hl) h.sep h.primary_fast h.secondary_fast
    hD (by decide : 0 < 44) hT hc

theorem positive (hl : CJ0.ScalarList 178344 24719999999999999)
    (h : Chord r g t B V F a w) (ht : 245700000000000000 ≤ t.card)
    (hm : ∀ z ∈ t, 178344 ≤ (marks r (g z)).card) :
    a < B.natDegree := by
  by_contra! he
  obtain ⟨hf,hs⟩ := hl r
  have hi : t.image g ⊆ hf.toFinset := by
    intro f hmem
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hmem
    refine hf.mem_toFinset.mpr ⟨?_, hm z hz⟩
    have hd : (g z).natDegree < 131072 := by have := h.degree z hz; omega
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)
  have hc := card_le_card hi
  rw [card_image_of_injOn h.inj, ← Set.ncard_eq_toFinset_card _ hf] at hc
  omega

def Exclusion : Prop :=
  ∀ (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K) (F : Decoders)
    (a : ℕ) (w : K), Chord r g t B V F a w → 250220000000000000 ≤ t.card →
    (∀ z ∈ t, 178344 ≤ (marks r (g z)).card) →
    a < B.natDegree → B.natDegree + a ≤ 11289 → False

theorem reduction (hl : CJ0.ScalarList 178344 24719999999999999)
    (hc : Exclusion) : ProtocolClaim 7113 827 2587 := by
  apply Koala7101.Protocol.frontier hl
  intro u s hs
  by_contra! hcard
  obtain ⟨f,hf⟩ := Koala7101.Slices.family_of_marks u s hs
  obtain ⟨r,g,t,B,V,F,a,w,h,ht,hm⟩ := mere_chord_large7101 hf hcard
  exact hc r g t B V F a w h ht hm (positive hl h (by omega) hm) (upper h (by omega) hm)

end Hemlock7101
end Koala73.Slices.Orbit
end
end Reduction7101
