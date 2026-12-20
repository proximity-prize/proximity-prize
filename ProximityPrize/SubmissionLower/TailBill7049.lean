import ProximityPrize.SubmissionLower.TailPrice7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section


variable {A B : Finset K} {J : Marks} {P p q : Poly4} {S T : Finset Poly4}
  {x y z : Class4} {σ : Share} {R : Pricing} {a : Lot} {xs : List Lot}
  {prop : Poly4 → Prop} {b : Boundary}

lemma double_fee (e : AllOrders σ R A J) (hp : Irreducible p) (hc : Chamber4 x.1)
    (hx : leClass4 (exactClass4 p) x) (ok : twiceOK R x y z) (h : Split A J y z p) :
    toll σ A J p ≤ fee (twice R x y z) (exactClass4 p) := by
  obtain ⟨q,t,hn,hq,ht,hv⟩ := h
  apply σ.bill_le.mpr
  exact (e 1 le_rfl).split hp hn hc ok.1 ok.2.1 hx hq ht ok.2.2.1 ok.2.2.2
    (Finset.filter_subset _ _) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    (fun γ hγ => hv γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2)

lemma slope_fee (e : AllOrders σ R A J) (sl : Slope A J) (hp : Irreducible p)
    (hu : (exactClass4 p).1.2.2.1 = 0) (hz : proper p)
    (hX : Chamber4 x.1) (hY : Chamber4 y.1) (hx : leClass4 (exactClass4 p) x)
    (hy : slopeOK (exactClass4 p) y) (hg : R.guards x y = true) :
    toll σ A J p ≤ fee (R.rates x y) (exactClass4 p) := by
  obtain ⟨q,hn,hq,hv⟩ := sl p hp hz.2.2.1 hz.2.2.2 hu
  have hy' : leClass4 (slopeY (exactClass4 p)) y :=
    ⟨⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1⟩,hy.2.2.2.2⟩
  exact single_fee e hp hX hY hx (hasCap4_mono hy' hq) hg hn hv

lemma over_all {s r : Rate} {L : Poly4 → ℕ} (hs : ∀ p ∈ S, p ≠ 0)
    (hb : leClass4 (volume S) x) (hl : ∀ p ∈ S, L p ≤ fee r (exactClass4 p)) :
    ∑ p ∈ S, L p ≤ fee s (volume S) + over s r x := by
  have ht := advance L S ∅ (Finset.empty_subset _) s r (by simpa only [Finset.sdiff_empty] using hl) hs hb
  rw [Finset.sum_empty,zero_add] at ht
  exact (Nat.le_add_right _ _).trans ht

lemma narrow_sum (e : AllOrders σ R A J) (sl : Slope A J)
    (hi : ∀ p ∈ S, Irreducible p) (hpos : ∀ p ∈ S, proper p)
    (hb : leClass4 (volume S) x) (hu : x.1.2.2.1 = 0)
    (ok : narrowOK R x) (s : Rate) :
    ∑ p ∈ S, toll σ A J p ≤ fee s (volume S) + narrowFee R s x := by
  have ne : ∀ p ∈ S, p ≠ 0 := fun p hp => (hi p hp).ne_zero
  have small (p) (hp : p ∈ S) := leClass4_trans (vol_single ne hp) hb
  by_cases ht : x.1.2.1 = 0
  · have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
      Nat.not_lt_zero _ ((hpos p hp).2.2.1.trans ((small p hp).1.2.1.trans_eq ht))
    rw [he,Finset.sum_empty]
    exact Nat.zero_le _
  rw [narrowFee,if_neg ht]
  obtain ⟨hx,hy,hg⟩ := ok ht
  refine over_all ne hb ?_
  intro p hp
  have h := small p hp
  have h0 := Nat.eq_zero_of_le_zero (h.1.2.2.1.trans_eq hu)
  have hr : leClass4 (exactClass4 p) (slopeX x) :=
    ⟨⟨h.1.1,h.1.2.1,h0.trans_le (Nat.zero_le _),h.1.2.2.2.trans (le_max_left _ _)⟩,h.2⟩
  exact slope_fee e sl (hi p hp) h0 (hpos p hp) hx hy hr
    ⟨h.1.1.trans (le_max_left _ _),Nat.succ_le_succ h.1.2.1,le_rfl,Nat.succ_le_succ h.1.2.2.2,h.2⟩ hg


end
end Koala7049
