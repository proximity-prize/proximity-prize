import ProximityPrize.SubmissionLower.Residual7049
import ProximityPrize.SubmissionLower.ProductAnchor7024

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

open Koala7000.Anchor25QCert (Ceiling Quote)
open Koala7039

def firstCeil : Ceiling := (450,144,69,2350000)
def finalCeil : Ceiling := (570,190,95,2350000)
def tiny (d r h : ℕ) : Prop := d ≤ 16 ∧ r ≤ 5 ∧ h ≤ 2
instance (d r h : ℕ) : Decidable (tiny d r h) := by unfold tiny;infer_instance

def ceilingFor (d r h : ℕ) : Ceiling := if tiny d r h then finalCeil else firstCeil

def Books : Prop :=
  ∀ {m d r h : ℕ}, 391 ≤ m → m ≤ 3516 → 1 ≤ h → h ≤ 9 → 2*h ≤ r →
    r ≤ 19 → r - h ≤ d → d ≤ 60 → ¬difficult d r h → Quote true m d r h (ceilingFor d r h)

def anchorSize (W : WindowCert) : Prop :=
  let a := W.ones 8
  let b := W.ones 9
  let w := a.S * T7000 + W.hi * (a.D + a.w)
  a.D / (a.g+1) ≤ 60 ∧ a.w / (a.g+1) ≤ 19 ∧ a.u / (a.g+1) ≤ 9 ∧
    b.A / (b.g+1) ≤ 800 ∧ (w-1) / (a.g+1) ≤ 8400000

instance (W : WindowCert) : Decidable (anchorSize W) := by unfold anchorSize;infer_instance

def Powers (W : WindowCert) (G : Fin 10 → Poly4) (p : Poly4) :=
  ∀ i : Fin 10, 4 ≤ i → p ^ ((W.ones i).g+1) ∣ G i

variable {W : WindowCert} {G : Fin 10 → Poly4}

lemma Powers.group (h : Roster (Powers W G) S) : Powers W G (product S) :=
  fun i hi => h.pow _ (fun p hp => h.held p hp i hi)

lemma powers_bound (ha : anchorSize W) (hn : ∀ i, G i ≠ 0)
    (hc : ∀ i, HasCap4 (G i) (rowClass4 (W.ones i))) (h : Roster (Powers W G) S) :
    leClass4 (volume S) secondBank := by
  have all (i : Fin 10) (hi : 4 ≤ i) :
      leClass4 (volume S) (divClass (rowClass4 (W.ones i)) ((W.ones i).g+1)) := by
    have hd := leClass4_trans (exactClass4_le_of_dvd (hn i) (Powers.group h i hi))
      (leClass4_exactClass4_of_hasCap4 (hc i))
    rw [exactClass4_pow h.product_ne,← vol_id] at hd
    refine of_coord_le fun j => ?_
    rw [coord_div,Nat.le_div_iff_mul_le (Nat.succ_pos _),mul_comm,← coord_scale]
    exact coord_le hd j
  have h8 := all 8 (by decide)
  have h9 := all 9 (by decide)
  obtain ⟨hd,hw,hu,hz,_⟩ := ha
  have hw' : (volume S).1.2.2.2 ≤ 19 :=
    h8.1.2.2.2.trans ((Nat.div_le_div_right (min_le_left _ _)).trans hw)
  exact ⟨⟨h8.1.1.trans hd, (le_max_left _ _).trans ((vol_ch S).2.2.1.trans hw'),
    h8.1.2.2.1.trans hu,hw'⟩, h9.2.trans hz⟩

lemma Books.get (hc : Books) {m : ℕ} (hlo : 391 ≤ m) (hhi : m ≤ 3516)
    (h : Roster prop S) (hne : S.Nonempty) (he : leClass4 (volume S) secondBank)
    (hh : ¬tough (volume S)) :
    Quote true m (volume S).1.1 (volume S).1.2.2.2 (volume S).1.2.2.1
      (ceilingFor (volume S).1.1 (volume S).1.2.2.2 (volume S).1.2.2.1) := by
  obtain ⟨_,hd,hw,ht⟩ := vol_ch S
  exact hc hlo hhi (h.seeds hne).1 he.1.2.2.1 ((le_max_right _ _).trans hw) he.1.2.2.2
    (by omega) he.1.1 hh


end
end Koala7049
