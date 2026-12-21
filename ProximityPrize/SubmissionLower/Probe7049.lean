import ProximityPrize.SubmissionLower.Count7049
import ProximityPrize.SubmissionLower.ChainCount7039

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

def tune (W : WindowCert) (f : ℕ) : Pricing := { pricing (xPlan W) with fl := f }

structure Probe where
  r : BankRow
  m : ℕ

def Probe.lot (t : Probe) : Lot := ⟨((rowClass4 t.r).1,25000), t.m⟩

structure Pass where
  first : Probe
  alt : List Probe
  extra : List Probe
  next : ℕ

def Pass.tests (s : Pass) := s.first :: (s.alt ++ s.extra)

def Pass.others (s : Pass) := s.alt.map Probe.lot

def Pass.rows (s : Pass) (xs : List Lot) := s.extra.map Probe.lot ++ xs

def Pass.price (s : Pass) (W : WindowCert) (b : Boundary) (xs : List Lot) :=
  let a := s.first.lot
  let R := tune W s.next
  layerPrice R b a (s.rows xs) (shared R a s.others) (smallCost R.k a.cap)

def Probe.ready (W : WindowCert) (t : Probe) : Prop :=
  Koala7000.MiddleBanks.skewCheck W.lo W.hi 25000 t.m t.r ∧
  t.r.S * T7000 + 2 * W.hi * (t.r.D + t.r.w) < p7000 ∧ t.r.D < p7000

instance (W : WindowCert) (t : Probe) : Decidable (t.ready W) := by
  unfold Probe.ready; infer_instance

def Pass.ok (s : Pass) (W : WindowCert) (b : Boundary) (xs : List Lot) (f : ℕ) : Prop :=
  f ≤ s.next ∧ 0 < multAt W.skI.g s.next ∧
  (∀ t ∈ s.tests, inside W t.r f ∧ t.ready W) ∧
  valid (tune W s.next) b s.first.lot (s.rows xs) ∧
  crossOK (tune W s.next) s.first.lot.cap s.others

instance (s : Pass) (W : WindowCert) (b : Boundary) (xs : List Lot) (f : ℕ) :
    Decidable (s.ok W b xs f) := by unfold Pass.ok; infer_instance

def GoodProbe (M : P1.ModelAt 35309 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A : Finset K) (W : WindowCert) (t : Probe) (q : Poly4) : Prop :=
  q ≠ 0 ∧ HasCap4 q t.lot.cap ∧
  Origin A (kernels M F) (b7000 + W.hi) (smallCost (b7000 + W.hi) t.lot.cap) q ∧
  WitnessAt M F A (A.filter (fun γ => ¬ jetZero t.m (kernels M F) q γ))
    (rowClass4 t.r).1 t.r.A t.r.g

structure Supply (M : P1.ModelAt 35309 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A : Finset K) (W : WindowCert) : Prop where
  last : LastCut M F A (rowClass4 W.h0).1 W.h0.A W.h0.g
  tested : ∀ t : Probe, t.ready W → ∃ q, GoodProbe M F A W t q
  prices : ∀ B ⊆ A, ∀ (σ : Share) (n : ℕ),
    Offer M F B σ W.skI.g n W.h0.A W.h0.g (rowClass4 W.skI).1 →
    AllOrders σ (tune W n) B (kernels M F)

def failures (M : P1.ModelAt 35309 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A B : Finset K) (W : WindowCert) (s : Pass) :=
  B.filter fun γ => ∀ t ∈ s.tests, ∀ q, GoodProbe M F A W t q → jetZero t.m (kernels M F) q γ

def Finds (M : P1.ModelAt 35309 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (B T : Finset K) (W : WindowCert) (f : ℕ) : Prop :=
  ∀ S : Ideal Poly4, IsResidualSurf S → (∃ γ ∈ B \ T, S ≤ pointKer4 (jetPoint M F γ)) →
    ∃ r, inside W r f ∧ CutOn M F B (rowClass4 W.skI).1 r.A r.g S

lemma finds {s : Pass} (hb : B ⊆ A) (h : s.ok W b xs f) :
    Finds M F B (failures M F A B W s) W f := by
  intro S hS hex
  obtain ⟨γ,hγ,ht⟩ := hex
  obtain ⟨hγ,hbad⟩ := Finset.mem_sdiff.mp hγ
  simp only [failures, Finset.mem_filter, hγ, true_and] at hbad
  push Not at hbad
  obtain ⟨t,hts,q,hq,hfail⟩ := hbad
  obtain ⟨H,hd,hp,hj,hv⟩ := hq.2.2.2 S hS ⟨γ, Finset.mem_filter.mpr ⟨hb hγ,hfail⟩,ht⟩
  have hi := (h.2.2.1 t hts).1
  exact ⟨t.r,hi,H,hd,fun i => hasCap4_mono (c1 := ((rowClass4 t.r).1,25000))
    ⟨hi.1, le_rfl⟩ (hp i),hj,fun γ hγ => hv γ (hb hγ)⟩

lemma Slope.sub (h : Slope A J) (hb : B ⊆ A) : Slope B J := by
  intro p hp ht hl hu
  obtain ⟨q,hq,hc,hv⟩ := h p hp ht hl hu
  exact ⟨q,hq,hc,fun γ hγ => hv γ (hb hγ)⟩

lemma Split.sub {x y : Class4} {p : Poly4} (h : Split A J x y p) (hb : B ⊆ A) :
    Split B J x y p := by
  obtain ⟨q,t,ht,hq,hc,hv⟩ := h
  exact ⟨q,t,ht,hq,hc,fun γ hγ => hv γ (hb hγ)⟩

lemma Closure.sub (h : Closure A J prop b) (hb : B ⊆ A) : Closure B J prop b where
  all p hp hc hu hz := (h.all p hp hc hu hz).imp (fun g => g.sub hb) (fun g => g.sub hb)
  scarce T hi hs ht := h.scarce T hi hs fun p hp => by
    obtain ⟨hc,hu,hz,hn⟩ := ht p hp
    exact ⟨hc,hu,hz,fun g => hn (g.sub hb)⟩


end
end Koala7049
