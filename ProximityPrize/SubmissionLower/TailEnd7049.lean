import ProximityPrize.SubmissionLower.TailBill7049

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

lemma finish_sum (e : AllOrders σ R A J) (sl : Slope A J)
    (hi : ∀ p ∈ S, Irreducible p) (hpos : ∀ p ∈ S, proper p)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, Associated p q → p = q)
    (hfin : ∀ p ∈ S, prop p) (closed : Closure A J prop b)
    (hc : Chamber4 x.1) (hb : leClass4 (volume S) x)
    (ok : endOK R b x) (s : Rate) :
    ∑ p ∈ S, toll σ A J p ≤ fee s (volume S) + endFee R b s x := by
  let L := toll σ A J
  let r := twice R x b.small b.second
  let T := S.filter fun p => 1 ≤ (exactClass4 p).1.2.2.1 ∧ ¬Split A J b.small b.second p
  have ht : T ⊆ S := Finset.filter_subset _ _
  have ne : ∀ p ∈ S, p ≠ 0 := fun p hp => (hi p hp).ne_zero
  have hmain : ∀ p ∈ S \ T, L p ≤ fee r (exactClass4 p) := by
    intro p hp
    have ⟨hs,hn⟩ := Finset.mem_sdiff.mp hp
    have hx := leClass4_trans (vol_single ne hs) hb
    by_cases hu : 1 ≤ (exactClass4 p).1.2.2.1
    · have hh : Split A J b.small b.second p :=
        Classical.byContradiction fun h => hn (Finset.mem_filter.mpr ⟨hs,hu,h⟩)
      exact double_fee e (hi p hs) hc hx ok.2.1 hh
    · have hsl : slopeOK (exactClass4 p) b.small :=
        ⟨hx.1.1.trans ok.1.1,(Nat.succ_le_succ hx.1.2.1).trans ok.1.2.1,ok.1.2.2.1,
         (Nat.succ_le_succ hx.1.2.2.2).trans ok.1.2.2.2.1,hx.2.trans ok.1.2.2.2.2⟩
      have hh := slope_fee e sl (hi p hs) (by omega) (hpos p hs) hc ok.2.1.1 hx hsl ok.2.1.2.2.1
      refine hh.trans (fee_mono ?_ (leClass4_refl _))
      exact fun _ => Nat.le_add_right _ _
  have ha := advance L S T ht s r hmain ne hb
  let y := tighten x b.room
  have hroom : leClass4 (volume T) b.room := by
    refine closed.scarce T (fun p hp => hi p (ht hp))
      (fun p hp q hq => hsep p (ht hp) q (ht hq)) ?_
    intro p hp
    obtain ⟨hs,hu,hn⟩ := Finset.mem_filter.mp hp
    exact ⟨hfin _ hs,hu,(hpos _ hs).1,hn⟩
  have hy : leClass4 (volume T) y := by
    have h := leClass4_trans (vol_mono ne ht) hb
    refine trim_upper (vol_ch _) (of_coord_le fun i => ?_)
    rw [coord_min]
    exact le_min (coord_le h _) (coord_le hroom _)
  have hlast : (∑ p ∈ T, L p) ≤ fee (topRate s r) (volume T) +
      (if y.1.2.2.1 = 0 then 0 else over (topRate s r) (twice R y b.large b.second) y) := by
    have ne' : ∀ p ∈ T, p ≠ 0 := fun p hp => ne p (ht hp)
    split
    next hzero =>
      have he : T = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro p hp
        have hu := (Finset.mem_filter.mp hp).2.1
        have hle := (leClass4_trans (vol_single ne' hp) hy).1.2.2.1
        omega
      rw [he,Finset.sum_empty]
      exact Nat.zero_le _
    next hn =>
      apply over_all ne' hy
      intro p hp
      obtain ⟨hs,hu,hx⟩ := Finset.mem_filter.mp hp
      have ho := (closed.all p (hi p hs) (hfin p hs) hu (hpos p hs).1).resolve_left hx
      exact double_fee e (hi p hs) (trim_ch _) (leClass4_trans (vol_single ne' hp) hy) (ok.2.2 hn) ho
  change (∑ p ∈ S, L p) + fee (topRate s r) (volume T) ≤
    (∑ p ∈ T, L p) + fee s (volume S) + over s r x at ha
  change (∑ p ∈ S, L p) ≤ fee s (volume S) + (over s r x +
    if y.1.2.2.1 = 0 then 0 else over (topRate s r) (twice R y b.large b.second) y)
  omega


end
end Koala7049
