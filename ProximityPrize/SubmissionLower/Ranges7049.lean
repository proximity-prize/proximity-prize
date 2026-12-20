import ProximityPrize.SubmissionLower.Limits7049
import ProximityPrize.SubmissionLower.Census7049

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

open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7039
open Koala7000.FloorBeforeFrob (IsResidualSurf)
variable {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}

open Koala6971.Order2 (Source2)
open Koala7000.Bezout3Cap (sourceToPoly4)


open Appendix
open Koala7000.Anchor25QCert (Quote)

def roomD (n : ℕ) := if n ≤ 2340 then 9 else if n ≤ 2900 then 12 else 16
def roomW (n : ℕ) := if n ≤ 2340 then 3 else if n ≤ 2900 then 4 else 5
def roomU (n : ℕ) := if n ≤ 2340 then 1 else 2

def fitsRoom (n : ℕ) (x : Class4) : Prop :=
  x.1.1 ≤ roomD n ∧ x.1.2.2.2 ≤ roomW n ∧ x.1.2.2.1 ≤ roomU n

def availRoom (n : ℕ) (v : Class4) : Class4 :=
  ((roomD n - v.1.1,roomW n - v.1.2.2.2,roomU n - v.1.2.2.1,roomW n - v.1.2.2.2),800)

def stages (n : ℕ) (v : Class4) : Boundary := ⟨firstBank,finalBank,otherBank,availRoom n v⟩

def Ranges (A : Finset K) (J : Marks) (prop : Poly4 → Prop) (n : ℕ) : Prop :=
  ∀ S, Roster prop S → (∀ p ∈ S, ¬Split A J firstBank otherBank p) → fitsRoom n (volume S)

lemma before_end {x : Class4} {n : ℕ} (hl : limited x) (hn : ¬fitsRoom n x) :
    n ≤ through x.1.1 x.1.2.2.2 x.1.2.2.1 ∧
    ¬(x.1.2.2.2 = 2 ∧ x.1.2.2.1 = 1 ∧ x.1.1 ≤ 5) := by
  unfold limited at hl
  unfold fitsRoom roomD roomW roomU at hn
  unfold Appendix.through
  split_ifs at * <;> omega

theorem obtain_ranges (books : Early) (M : P1.ModelAt 35289 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3509)
    (W : WindowCert) (hW_hi : M.overhead.toNat ≤ W.hi) (ha : anchorSize W)
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    {A : Finset K} (hA : A ⊆ Γ)
    (hn : ∀ i, sourceToPoly4 (P1 i) ≠ 0)
    (hc : ∀ i, HasCap4 (sourceToPoly4 (P1 i)) (rowClass4 (W.ones i)))
    (c : Census A (kernels M F) (Powers W (fun i => sourceToPoly4 (P1 i)))) :
    Ranges A (kernels M F) (Powers W (fun i => sourceToPoly4 (P1 i))) W.hi := by
  intro S hs hno
  have hl := c.limit hs hno
  by_contra hnroom
  obtain ⟨hupto,hnb⟩ := before_end hl hnroom
  have hne : S.Nonempty := by
    by_contra! hempty
    subst S
    have h (i : Fin 5) : coord5 (volume ∅) i = 0 := by
      rw [coord_vol _ (by simp),Finset.sum_empty]
    exact hnroom ⟨(h 0).le.trans (Nat.zero_le _),(h 3).le.trans (Nat.zero_le _),
      (h 2).le.trans (Nat.zero_le _)⟩
  have hle := powers_bound ha hn hc hs
  have ht := hs.seeds hne
  have hpow := Powers.group hs
  obtain ⟨hr,hdr⟩ := chamber_index _ (vol_ch S)
  have qi := (books _ _ _ hl ht.1 hr hdr).quote (through_hi _ _ _)
    (m := M.overhead.toNat) (by omega) (hW_hi.trans hupto)
  have hW :
      ((W.ones 8).S * T7000 + M.overhead.toNat * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) ≤
      ((W.ones 8).S * T7000 + W.hi * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_hi) _) _)
  obtain ⟨hd,hw,hu,hz,hm⟩ := ha

  have hlt : (volume S).2 < p7000 := lt_of_le_of_lt hle.2 (by decide)
  have hcan := hs.cancel hlt
  rw [vol_id] at qi ht hle hnb
  obtain ⟨Vs,H,hcard,hvs,hnd,⟨U,V,he,hU,hV⟩,hv⟩ :=
    terminal_partner_hi M F hlo hhi (hP1_ne 8) (hP1_amb 8)
      (hP1_ne 9) (hP1_amb 9) hd hw hu hz (hW.trans hm) hs.product_ne hcan
      ht.1 ht.2 (hpow 8 (by decide)) (hpow 9 (by decide)) qi
  subst H
  rw [if_neg hnb] at hcard
  have hempty : Vs = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  have hsplit : Split A (kernels M F) firstBank otherBank (product S) := by
    refine ⟨U,V,hnd,hU,hasCap4_mono (leClass4_trans hle second_le_other) hV,?_⟩
    intro γ hγ hmem
    rcases hv γ (hA hγ) (RingHom.mem_ker.mp hmem) with ⟨q,hq,hv⟩ | hv
    · rw [hempty] at hq
      exact False.elim (Finset.notMem_empty q hq)
    · exact RingHom.mem_ker.mpr hv
  obtain ⟨p,hp,h⟩ := hs.split hsplit
  exact hno p hp h

variable {n : ℕ} {S : Finset Poly4} {v : Class4}
theorem Ranges.close (r : Ranges A J prop n) (c : Census A J prop) (h : Selected A J prop S)
    (hv : leClass4 v (volume S)) :
    Closure (isolate A J S) J prop (stages n v) := by
  refine ⟨fun p => h.covers,?_⟩
  intro T hi hs ht
  have hT : Roster prop T :=
    ⟨hi,hs,fun p hp => (ht p hp).1,fun p hp => (ht p hp).2.1,fun p hp => (ht p hp).2.2.1⟩
  have hsep : ∀ p ∈ T, ∀ q ∈ S, ¬Associated p q :=
    fun p hp q hq => isolate_distinct (hi p hp) (ht p hp).2.2.2 hq
  have hd : Disjoint T S := Finset.disjoint_left.mpr
    (fun p hp hq => hsep p hp p hq (Associated.refl _))
  have ht' := hT.combine h.toRoster hsep
  have hl := r _ ht' (fun p hp => (Finset.mem_union.mp hp).elim
    (fun hp h' => (ht p hp).2.2.2 (h'.sub isolate_sub)) (fun hp => (h.rare p hp).1))
  rw [vol_add ht'.ne hd] at hl
  obtain ⟨hd,hw,hu⟩ := hl
  change (volume T).1.1 + (volume S).1.1 ≤ roomD n at hd
  change (volume T).1.2.2.2 + (volume S).1.2.2.2 ≤ roomW n at hw
  change (volume T).1.2.2.1 + (volume S).1.2.2.1 ≤ roomU n at hu
  have h1 := hv.1.1
  have h2 := hv.1.2.2.2
  have h3 := hv.1.2.2.1
  have h4 := (vol_ch T).2.2.1
  change leClass4 (volume T) (availRoom n v)
  refine ⟨⟨?_,?_,?_,?_⟩,(c.bound T hT).2⟩ <;> dsimp only [availRoom] <;> omega

end
end Koala7049
