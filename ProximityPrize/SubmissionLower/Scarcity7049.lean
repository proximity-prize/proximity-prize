import ProximityPrize.SubmissionLower.Residual7049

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

  {v : Class4}

lemma Selected.covers (h : Selected A J prop S)
    (hp : Irreducible p) (hprop : prop p) (hu : 1 ≤ (exactClass4 p).1.2.2.1)
    (hz : 1 ≤ p.degreeOf 3) :
    Split (isolate A J S) J firstBank otherBank p ∨
    Split (isolate A J S) J finalBank otherBank p := by
  by_contra! hn
  have hn' : Rare A J p :=
    ⟨fun h' => hn.1 (h'.sub isolate_sub),fun h' => hn.2 (h'.sub isolate_sub)⟩
  have hv : Roster prop {p} := by
    constructor <;> simp [hp,hprop,hu,hz]
  have hsep : ∀ l ∈ ({p} : Finset Poly4), ∀ q ∈ S, ¬ Associated l q := by
    simpa only [Finset.mem_singleton,forall_eq] using
      (show ∀ l, l = p → ∀ q ∈ S, ¬ Associated l q from
        fun l hl q hq => hl.symm ▸ isolate_distinct hp hn.1 hq)
  have hbad := h.most _ (hv.combine h.toRoster hsep) (by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · rw [Finset.mem_singleton.mp hq];exact hn'
    · exact h.rare q hq)
  have hnmem : p ∉ S := fun hm => isolate_distinct hp hn.1 hm (Associated.refl p)
  rw [Finset.singleton_union,Finset.card_insert_of_notMem hnmem] at hbad
  omega

lemma vol_add (ha : ∀ p ∈ S ∪ T, p ≠ 0) (hd : Disjoint S T) :
    volume (S ∪ T) = addClass4 (volume S) (volume T) := by
  rw [vol_id,vol_id,vol_id,product,Finset.prod_union hd]
  exact exactClass4_mul
    (Finset.prod_ne_zero_iff.mpr (fun p hp => ha p (Finset.mem_union_left _ hp)))
    (Finset.prod_ne_zero_iff.mpr (fun p hp => ha p (Finset.mem_union_right _ hp)))

theorem Census.close (c : Census A J prop) (h : Selected A J prop S)
    (hv : leClass4 v (volume S)) :
    Closure (isolate A J S) J prop (boundAt v) := by
  refine ⟨fun p => h.covers,?_⟩
  intro T hi hs ht
  have hT : Roster prop T :=
    ⟨hi,hs,fun p hp => (ht p hp).1,fun p hp => (ht p hp).2.1,fun p hp => (ht p hp).2.2.1⟩
  have hsep : ∀ p ∈ T, ∀ q ∈ S, ¬Associated p q :=
    fun p hp q hq => isolate_distinct (hi p hp) (ht p hp).2.2.2 hq
  have hd : Disjoint T S := Finset.disjoint_left.mpr
    (fun p hp hq => hsep p hp p hq (Associated.refl _))
  have ht' := hT.combine h.toRoster hsep
  have hl := c.limit ht' (fun p hp => (Finset.mem_union.mp hp).elim
    (fun hp h' => (ht p hp).2.2.2 (h'.sub isolate_sub)) (fun hp => (h.rare p hp).1))
  rw [vol_add ht'.ne hd] at hl
  obtain ⟨hd,hw,hu⟩ := hl
  change (volume T).1.1 + (volume S).1.1 ≤ 16 at hd
  change (volume T).1.2.2.2 + (volume S).1.2.2.2 ≤ 5 at hw
  change (volume T).1.2.2.1 + (volume S).1.2.2.1 ≤ 2 at hu
  have h1 := hv.1.1
  have h2 := hv.1.2.2.2
  have h3 := hv.1.2.2.1
  have h4 := (vol_ch T).2.2.1
  change leClass4 (volume T) (heldRoom v)
  refine ⟨⟨?_,?_,?_,?_⟩,(c.bound T hT).2⟩ <;> dsimp only [heldRoom] <;> omega


end
end Koala7049
