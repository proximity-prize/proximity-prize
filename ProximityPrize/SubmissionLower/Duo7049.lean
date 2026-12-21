import ProximityPrize.SubmissionLower.Path7049
import ProximityPrize.SubmissionLower.Peel7049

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


/-- The first two rows have consecutive multiplicity orders. The two fixed
fees are taken from the original sources, before removing common factors. -/
structure Duo where
  a : Lot
  z : Lot
  aux : List Lot
  ca : ℕ
  cz : ℕ
  shields : Fin 3 → Lot × ℕ

def Duo.rows (D : Duo) := D.a :: D.z :: D.aux

structure Backing (C : Finset K) (J : Marks) (prop : Poly4 → Prop)
    (k : ℕ) (D : Duo) (P Q : Poly4) : Prop where
  first : Covers C J D.a P
  second : Covers C J D.z Q
  base : Origin C J k D.ca P
  alt : Origin C J k D.cz Q
  rest : Lots C J D.aux (fun p => p^D.a.num ∣ P → p^D.z.num ∣ Q → prop p)
  shield : ∀ i : Fin 3, ∃ H, Covers C J (D.shields i).1 H ∧ Origin C J k (D.shields i).2 H

open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7039
open Koala7000.FloorBeforeFrob (IsResidualSurf)
variable {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}
variable {D : Duo} {P Q p : Poly4} {f₀ k c t d w : ℕ}

lemma Backing.lots (h : Backing C J prop k D P Q) : Lots C J D.rows prop := by
  unfold Duo.rows
  rw [Lots]
  refine ⟨P,h.first,?_⟩
  rw [Lots]
  exact ⟨Q,h.second,h.rest.mono (Finset.Subset.refl _) (fun _ hh hz ha => hh ha hz)⟩

def Credit (W : WindowCert) (b : Boundary) (D : Duo) (f t : ℕ) : Prop :=
  ∃ ss, pathOK W b D.rows f ss ∧ pathPrice W b D.rows f ss ≤ t

lemma Credit.last (ha : inside W W.h0 f) : Credit W b D f 0 :=
  ⟨[],by simpa only [pathOK],by simp only [pathPrice,le_refl]⟩

lemma Credit.extend {s : Pass} (hs : s.ok W b D.rows f)
    (hc : Credit W b D s.next t)
    (he : Surface.toll W.skI.g f s.next (s.price W b D.rows) + t ≤ c) :
    Credit W b D f c := by
  obtain ⟨ss,ho,hb⟩ := hc
  exact ⟨s::ss,by rw [pathOK]; exact ⟨hs,ho⟩,by
    rw [pathPrice]
    exact (Nat.add_le_add_left hb _).trans he⟩

lemma Credit.use (hf : Credit W b D f t) (src : Supply M F A W) (hc : C ⊆ A)
    (hb : B ⊆ C) (sl : Slope C (kernels M F))
    (h : Backing C (kernels M F) prop (b7000 + W.hi) D P Q)
    (closed : Closure C (kernels M F) prop b)
    (pay : ∀ σ : Share, AllOrders σ (tune W f) B (kernels M F) → σ.bill B ≤ c) :
    B.card ≤ c + t := by
  obtain ⟨ss,ho,hp⟩ := hf
  exact (path_use src hc hb sl h.lots closed ho pay).trans (Nat.add_le_add_left hp _)

def face (W : WindowCert) (D : Duo) (f : ℕ) :=
  moving (tune W f) D.a.cap D.a.m

def Standard (W : WindowCert) (b : Boundary) (D : Duo) (f t c : ℕ) : Prop :=
  D.z.num = D.a.m ∧ leClass4 D.z.cap D.a.cap ∧
    valid (tune W f) b D.a (D.z::D.aux) ∧
    layerPrice (tune W f) b D.a (D.z::D.aux) (face W D f) D.ca + t ≤ c

instance (W : WindowCert) (b : Boundary) (D : Duo) (f t c : ℕ) :
    Decidable (Standard W b D f t c) := by unfold Standard leClass4 leCap4; infer_instance

def Surplus (C : Finset K) (J : Marks) (W : WindowCert) (D : Duo)
    (P Q : Poly4) (f : ℕ) (p : Poly4) : Prop :=
  Irreducible p ∧ p ∣ P ∧ p ∣ Q ∧ (exactClass4 p).2 = 0 ∧ 1 ≤ (exactClass4 p).1.2.2.1 ∧
    StaticBound C J (tune W f) p ∧ fee (face W D f) (exactClass4 p) < (locus C J p).card

lemma standard_or_surplus (src : Supply M F A W) (hc : C ⊆ A) (sl : Slope C (kernels M F))
    (h : Backing C (kernels M F) prop (b7000 + W.hi) D P Q)
    (closed : Closure C (kernels M F) prop b)
    (hf : Credit W b D f t) (ok : Standard W b D f t c) :
    C.card ≤ c ∨ ∃ p, Surplus C (kernels M F) W D P Q f p := by
  by_cases hx : ∃ p, Surplus C (kernels M F) W D P Q f p
  · exact Or.inr hx
  obtain ⟨he,hl,hv,hb⟩ := ok
  left
  refine le_trans (hf.use src hc (Finset.Subset.refl _) sl h closed ?_) hb
  intro σ e
  apply cost_layer e sl h.first h.base hv _ closed (fun _ => le_rfl)
  · intro p hp hd hle hz hu hst
    by_cases hq : p ∣ Q
    · refine (σ.bill_card _).trans (le_of_not_gt fun hn => ?_)
      exact hx ⟨p,hp,hd,hq,hz,hu,hst,hn⟩
    · have ha := paired_price e hp hz hle hv.2.2.1 h.second hl hq
      rw [he] at ha
      exact ha
  · rw [Lots]
    exact ⟨Q,h.second,h.rest.mono (Finset.Subset.refl _) (fun _ hh hz ha => hh ha hz)⟩


end
end Koala7049
