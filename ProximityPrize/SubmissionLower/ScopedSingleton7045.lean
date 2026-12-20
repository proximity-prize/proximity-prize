import ProximityPrize.SubmissionLower.ScopedMount7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.MiddleBanks (WindowCert)
open Koala7000.StaticDiff (T7000)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7014.CascadePair Koala7014.CascadePair.Surface
open Koala7000.Cascade26A Koala7024 Koala7024.Contact
open scoped Classical

noncomputable section

def singletonFee (R : Pricing) (x y z : Class4) : ℕ :=
  fee (fun i => R.rates x y i + R.rates x z i) x

def singletonGuards (R : Pricing) (x y z : Class4) : Prop :=
  R.guards x y = true ∧ R.guards x z = true

instance (R : Pricing) (x y z : Class4) : Decidable (singletonGuards R x y z) := by
  unfold singletonGuards
  infer_instance

def singletonListOK (W : WindowCert) (x y z : Class4) : List Stage → Prop
  | [] => True
  | s :: ss => singletonGuards (pricing (scopedRun W s ss)) x y z ∧ singletonListOK W x y z ss

instance (W : WindowCert) (x y z : Class4) (ss : List Stage) :
    Decidable (singletonListOK W x y z ss) := by
  induction ss with
  | nil => exact isTrue trivial
  | cons s ss ih =>
    letI := ih
    exact inferInstanceAs (Decidable (singletonGuards (pricing (scopedRun W s ss)) x y z ∧
      singletonListOK W x y z ss))

def singletonPriceList (W : WindowCert) (x y z : Class4) (f : ℕ) : List Stage → ℕ
  | [] => 0
  | s :: ss => toll W.skI.g f s.next (singletonFee (pricing (scopedRun W s ss)) x y z) +
      singletonPriceList W x y z s.next ss

def singletonPayTotal (W : WindowCert) (x y z : Class4) (ss : List Stage) : ℕ :=
  singletonFee (pricing (xPlan W)) x y z + singletonPriceList W x y z W.skI.A ss

section
variable {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
  {F : P1.FamilyAt T7000 M Γ} {A B : Finset K} {W : WindowCert} {e : Reserve}
  {x y z : Class4} {p U V : Poly4}

private lemma singleton_share {σ : Share} {R : Pricing}
    (he : Estimates σ R B (kernels M F)) (irr : Irreducible p) (nd : ¬p ∣ U * V)
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hz : Chamber4 z.1)
    (hpx : leClass4 (exactClass4 p) x) (hUy : HasCap4 U y) (hVz : HasCap4 V z)
    (hg : singletonGuards R x y z)
    (hp : ∀ γ ∈ B, p ∈ kernels M F γ) (hv : ∀ γ ∈ B, U * V ∈ kernels M F γ) :
    σ.total B ≤ (singletonFee R x y z : ℚ) :=
  (he.split irr nd hx hy hz hpx hUy hVz hg.1 hg.2 (Finset.Subset.refl _) hp hv).trans
    (by exact_mod_cast fee_mono (fun _ => le_rfl) hpx)

private lemma singleton_price_path {ss : List Stage} {f : ℕ}
    (src : ScopedPackage M F A W ss) (ok : scopedListOK W e f ss)
    (checks : singletonListOK W x y z ss) (hs : B ⊆ A)
    (irr : Irreducible p) (nd : ¬p ∣ U * V)
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hz : Chamber4 z.1)
    (hpx : leClass4 (exactClass4 p) x) (hUy : HasCap4 U y) (hVz : HasCap4 V z)
    (hp : ∀ γ ∈ B, p ∈ kernels M F γ) (hv : ∀ γ ∈ B, U * V ∈ kernels M F γ) :
    ∃ σ : Share, Offer M F B σ W.skI.g f W.h0.A W.h0.g (suffixCap W ss) ∧
      (B.card : ℚ) ≤ σ.total B + (singletonPriceList W x y z f ss : ℚ) := by
  induction ss generalizing B f with
  | nil =>
    refine ⟨unitShare, scopedLastLevel src.last hs ok, ?_⟩
    rw [unitShare_total, singletonPriceList, Nat.cast_zero, add_zero]
  | cons s ss ih =>
    obtain ⟨a, _, hcut⟩ := (src.stage s List.mem_cons_self).1
    obtain ⟨⟨hi,hfg,hn,hc,_⟩,ht⟩ := ok
    have hsrc : ScopedPackage M F A W ss :=
      ⟨src.last,src.headChamber,fun k hk => src.stage k (List.mem_cons_of_mem s hk),src.quote⟩
    have hch : Chamber4 (suffixCap W ss) :=
      suffixCap_chamber src.headChamber (fun k hk => (hsrc.stage k hk).2)
    let T := rest (s := s) B a (kernels M F)
    have hsub : T ⊆ B := Finset.filter_subset _ _
    obtain ⟨σ,hoff,hbill⟩ := ih hsrc ht checks.2 (hsub.trans hs)
      (fun γ hγ => hp γ (hsub hγ)) (fun γ hγ => hv γ (hsub hγ))
    have hest : Estimates σ (pricing (scopedRun W s ss)) T (kernels M F) := by
      have hd : 1 ≤ s.m := hc.2.2.2.1
      have hb := src.quote T (hsub.trans hs) σ s.next s.m (suffixCap W ss) hd hch hoff
      change Estimates σ { pricing (xPlan W) with
        C1 := (rowClass4 (lastIn W s.next ss)).1, fl := s.next, depth := s.m } T (kernels M F)
      rwa [lastIn_cap hch]
    have hcost := singleton_share hest irr nd hx hy hz hpx hUy hVz checks.1
      (fun γ hγ => hp γ (hsub hγ)) (fun γ hγ => hv γ (hsub hγ))
    have hw := scopedWitnessStep (W := W) (ss := ss) hs a hcut
    obtain ⟨_,hb,hb',hgt,hr,hfl⟩ := hi
    have hoff' : Offer M F T σ W.skI.g s.next W.h0.A W.h0.g (suffixCap W (s::ss)) :=
      offer_widen hoff (leCap4_max_right _ _)
    refine ⟨blend T σ hfg hn,blend_offer hoff' hw hb hb' hgt hr hfl hfg hn,?_⟩
    have hu := mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr (part_bounds hfg hn).2)
    have hz' := hu.trans (toll_bound hfg hn)
    rw [blend_total hsub,singletonPriceList,Nat.cast_add]
    linarith only [hbill,hz']

theorem scopedSingletonCount {ss : List Stage}
    (src : ScopedPackage M F A W ss) (ok : scopedListOK W e W.skI.A ss)
    (checks : singletonListOK W x y z ss) (initial : singletonGuards (pricing (xPlan W)) x y z)
    (hhead : Chamber4 (rowClass4 W.skI).1) (hdepth : 1 ≤ (W.ones 4).g) (hs : B ⊆ A)
    (irr : Irreducible p) (nd : ¬p ∣ U * V)
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hz : Chamber4 z.1)
    (hpx : leClass4 (exactClass4 p) x) (hUy : HasCap4 U y) (hVz : HasCap4 V z)
    (hp : ∀ γ ∈ B, p ∈ kernels M F γ) (hv : ∀ γ ∈ B, U * V ∈ kernels M F γ) :
    B.card ≤ singletonPayTotal W x y z ss := by
  obtain ⟨σ,ho,h⟩ := singleton_price_path src ok checks hs irr nd hx hy hz hpx hUy hVz hp hv
  have hof : Offer M F B σ W.skI.g W.skI.A W.h0.A W.h0.g (rowClass4 W.skI).1 :=
    offer_widen ho (scopedCap_in ok)
  have hest : Estimates σ (pricing (xPlan W)) B (kernels M F) := by
    simpa [pricing,xPlan] using
      src.quote B hs σ W.skI.A (W.ones 4).g (rowClass4 W.skI).1 hdepth hhead hof
  have hfirst := singleton_share hest irr nd hx hy hz hpx hUy hVz initial hp hv
  unfold singletonPayTotal
  exact_mod_cast h.trans (add_le_add_left hfirst _)

end

end

#print axioms scopedSingletonCount

end Koala7039
