import ProximityPrize.SubmissionLower.Backup7049
import ProximityPrize.SubmissionLower.Ranges7049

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
variable {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}
variable {D : Duo} {P Q p : Poly4} {f₀ k c t d w : ℕ}

open Koala7000.MiddleBanks (skewCheck)

def Pass.fits (s : Pass) (W : WindowCert) (b : Boundary) (D : Duo) (f : ℕ) : Prop :=
  f ≤ s.next ∧ 0 < multAt W.skI.g s.next ∧
  (∀ t ∈ s.tests, inside W t.r f) ∧ valid (tune W s.next) b s.first.lot (s.rows D.rows) ∧
    crossOK (tune W s.next) s.first.lot.cap s.others

instance (s : Pass) (W : WindowCert) (b : Boundary) (D : Duo) (f : ℕ) :
    Decidable (s.fits W b D f) := by unfold Pass.fits;infer_instance

def passFee (W : WindowCert) (b : Boundary) (D : Duo) (f : ℕ) (s : Pass) :=
  Surface.toll W.skI.g f s.next (s.price W b D.rows)

lemma Credit.hop {s : Pass} (hr : ∀ t ∈ s.tests, t.ready W)
    (h : s.fits W b D f ∧ passFee W b D f s + t ≤ c) (hc : Credit W b D s.next t) :
    Credit W b D f c := by
  obtain ⟨⟨h1,h2,h3,h4⟩,he⟩ := h
  exact Credit.extend ⟨h1,h2,fun t ht => ⟨h3 t ht,hr t ht⟩,h4⟩ hc he

def lotOf (r : BankRow) : Lot := ⟨rowClass4 r,r.g⟩

def rowSet (W : WindowCert) (v : Class4) : Duo :=
  let lot (i : Fin 10) := (lotOf (W.ones i)).shrink v
  let cost (i : Fin 10) := smallCost (b7000 + W.hi) (rowClass4 (W.ones i))
  ⟨lot 4, lot 5, [lot 6,lot 7,lot 8,lot 9], cost 4, cost 5,
    fun i => let j : Fin 10 := ⟨i.1, by omega⟩; (lot j, cost j)⟩

def fitRow (r : BankRow) (d w : ℕ) : BankRow :=
  let x := trim (maxClass4 (subClass (rowClass4 r) (reserveCap d w)) ((5,4,2,4),0))
  { r with D := x.1.1, t := x.1.2.1, u := x.1.2.2.1, w := x.1.2.2.2 }

def fitWindow (W : WindowCert) (d w off : ℕ) : WindowCert :=
  { W with h0 := fitRow W.h0 d w, skI := {W.skI with g := off} }

def zone (n : ℕ) (v : Class4) : Boundary :=
  if n ≤ 1480 then shortBank else stages n v

def staticBox (W : WindowCert) (dh wh : ℕ) : Class4 :=
  trim ((dh,wh,W.h0.u,wh),0)

def staticBill (W : WindowCert) (dh wh : ℕ) :=
  let x := staticBox W dh wh
  let k := b7000 + W.hi
  smallCost k (rowClass4 W.h0) + fee (Koala7044.Graph.tariff k x) x


end
end Koala7049
