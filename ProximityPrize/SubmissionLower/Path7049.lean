import ProximityPrize.SubmissionLower.ProbePass7049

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

def pathOK (W : WindowCert) (b : Boundary) (xs : List Lot) (f : ℕ) : List Pass → Prop
  | [] => inside W W.h0 f
  | s :: ss => s.ok W b xs f ∧ pathOK W b xs s.next ss

instance (W : WindowCert) (b : Boundary) (xs : List Lot) (f : ℕ) (ss : List Pass) :
    Decidable (pathOK W b xs f ss) := by
  induction ss generalizing f with
  | nil => rw [pathOK]; infer_instance
  | cons s ss ih =>
    haveI := ih s.next
    rw [pathOK]
    infer_instance

def pathPrice (W : WindowCert) (b : Boundary) (xs : List Lot) (f : ℕ) : List Pass → ℕ
  | [] => 0
  | s :: ss => Surface.toll W.skI.g f s.next (s.price W b xs) + pathPrice W b xs s.next ss

lemma path_bound {ss : List Pass} (src : Supply M F A W) (hc : C ⊆ A) (hb : B ⊆ C)
    (sl : Slope C (kernels M F)) (lots : Lots C (kernels M F) xs prop)
    (closed : Closure C (kernels M F) prop b) (ok : pathOK W b xs f ss) :
    ∃ σ : Share, Offer M F B σ W.skI.g f W.h0.A W.h0.g (rowClass4 W.skI).1 ∧
      (B.card : ℚ) ≤ σ.total B + (pathPrice W b xs f ss : ℚ) := by
  induction ss generalizing B f with
  | nil =>
    refine ⟨unitShare,lastLevel src.last (hb.trans hc) (by simpa only [pathOK] using ok),?_⟩
    rw [unitShare_total,pathPrice,Nat.cast_zero, add_zero]
  | cons s ss ih =>
    rw [pathOK] at ok
    let T := failures M F A B W s
    have hsub : T ⊆ B := Finset.filter_subset _ _
    obtain ⟨σ,hoff,hbill⟩ := ih (hsub.trans hb) ok.2
    have hcost := cost_pass src hc hb sl lots closed ok.1 hoff
    have hw := finds (M := M) (F := F) (hb.trans hc) ok.1
    have hfg := ok.1.1
    have hn := ok.1.2.1
    refine ⟨blend T σ hfg hn,multi_offer hoff hw hfg hn,?_⟩
    have hu := mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr (part_bounds hfg hn).2)
    have hz := hu.trans (toll_bound hfg hn)
    rw [blend_total hsub,pathPrice,Nat.cast_add]
    dsimp only [T] at *
    linarith only [hbill,hz]

lemma path_use {ss : List Pass} {c : ℕ} (src : Supply M F A W) (hc : C ⊆ A) (hb : B ⊆ C)
    (sl : Slope C (kernels M F)) (lots : Lots C (kernels M F) xs prop)
    (closed : Closure C (kernels M F) prop b) (ok : pathOK W b xs f ss)
    (pay : ∀ σ : Share, AllOrders σ (tune W f) B (kernels M F) → σ.bill B ≤ c) :
    B.card ≤ c + pathPrice W b xs f ss := by
  obtain ⟨σ,ho,h⟩ := path_bound src hc hb sl lots closed ok
  have h' := σ.bill_le.mp (pay σ (src.prices _ (hb.trans hc) σ _ ho))
  exact_mod_cast h.trans (add_le_add_left h' _)


end
end Koala7049
