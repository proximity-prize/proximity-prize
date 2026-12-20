import ProximityPrize.SubmissionLower.ChainCount7039

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Koala7039

open Finset MvPolynomial
open K1 (K)
open Koala7000.StaticDiff (T7000)
open Koala7000.IsolatedJet22J (p7000 Poly4 jetPoint)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7014.ReverseCheck
open Koala7024 Koala7024.Contact
open scoped Classical

noncomputable section

def suffixCap (W : WindowCert) : List Stage → Cap4
  | [] => (rowClass4 W.h0).1
  | s :: ss => maxCap4 (rowClass4 s.r).1 (suffixCap W ss)

lemma suffixCap_chamber {W : WindowCert} {ss : List Stage}
    (head : Chamber4 (rowClass4 W.h0).1)
    (stages : ∀ s ∈ ss, Chamber4 (rowClass4 s.r).1) :
    Chamber4 (suffixCap W ss) := by
  induction ss with
  | nil => exact head
  | cons s ss ih =>
    exact chamber4_max (stages s List.mem_cons_self)
      (ih fun t ht => stages t (List.mem_cons_of_mem s ht))

def lastIn (W : WindowCert) (f : ℕ) (ss : List Stage) : BankRow :=
  let C := suffixCap W ss
  { W.skI with D := C.1, t := C.2.1, u := C.2.2.1, w := C.2.2.2, A := f }

lemma lastIn_cap {W : WindowCert} {f : ℕ} {ss : List Stage}
    (h : Chamber4 (suffixCap W ss)) :
    (rowClass4 (lastIn W f ss)).1 = suffixCap W ss := by
  unfold lastIn rowClass4 cap4OfRow
  dsimp only
  rw [min_eq_left h.2.2.2]

def scopedRun (W : WindowCert) (s : Stage) (ss : List Stage) : WindowCert :=
  replaceFirst W (coeffRow s.r s.m) (lastIn W s.next ss) true

def scopedCost (W : WindowCert) (e : Reserve) (s : Stage) (ss : List Stage) : ℕ :=
  if s.quick then slopeCost (scopedRun W s ss) .plain else cost (scopedRun W s ss) e

def scopedPay (W : WindowCert) (e : Reserve) (s : Stage) (ss : List Stage) : Prop :=
  if s.quick then slopeChecks (scopedRun W s ss) .plain else checks (scopedRun W s ss) e

instance (W : WindowCert) (e : Reserve) (s : Stage) (ss : List Stage) :
    Decidable (scopedPay W e s ss) := by
  unfold scopedPay
  split <;> infer_instance

def scopedPriceList (W : WindowCert) (e : Reserve) (f : ℕ) : List Stage → ℕ
  | [] => 0
  | s :: ss => toll W.skI.g f s.next (scopedCost W e s ss) + scopedPriceList W e s.next ss

def scopedStageOK (W : WindowCert) (e : Reserve) (f : ℕ) (s : Stage) (ss : List Stage) : Prop :=
  inside W s.r f ∧ f ≤ s.next ∧ 0 < multAt W.skI.g s.next ∧
    common (scopedRun W s ss) ∧ scopedPay W e s ss

instance (W : WindowCert) (e : Reserve) (f : ℕ) (s : Stage) (ss : List Stage) :
    Decidable (scopedStageOK W e f s ss) := by
  unfold scopedStageOK
  infer_instance

def scopedListOK (W : WindowCert) (e : Reserve) (f : ℕ) : List Stage → Prop
  | [] => inside W W.h0 f
  | s :: ss => scopedStageOK W e f s ss ∧ scopedListOK W e s.next ss

instance (W : WindowCert) (e : Reserve) (f : ℕ) (ss : List Stage) :
    Decidable (scopedListOK W e f ss) := by
  induction ss generalizing f with
  | nil => exact inferInstanceAs (Decidable (inside W W.h0 f))
  | cons s ss ih =>
    letI := ih s.next
    exact inferInstanceAs (Decidable (scopedStageOK W e f s ss ∧ scopedListOK W e s.next ss))

def scopedPayTotal (W : WindowCert) (e : Reserve) (ss : List Stage) :=
  staticPrice W + cost (xPlan W) e + scopedPriceList W e W.skI.A ss

structure ScopedPackage {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (A : Finset K) (W : WindowCert) (ss : List Stage) : Prop where
  last : LastCut M F A (rowClass4 W.h0).1 W.h0.A W.h0.g
  headChamber : Chamber4 (rowClass4 W.h0).1
  stage : ∀ s ∈ ss, Detected M F A W s ∧ Chamber4 (rowClass4 s.r).1
  quote : ∀ T ⊆ A, ∀ (σ : Share) (n d : ℕ) (C : Cap4), 1 ≤ d → Chamber4 C →
    Offer M F T σ W.skI.g n W.h0.A W.h0.g C →
    Estimates σ { pricing (xPlan W) with C1 := C, fl := n, depth := d } T (kernels M F)

variable {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {e : Reserve} {f : ℕ} {s : Stage}
  {D : Donors (xPlan W) A (kernels M F)} {g : Factors (D.G 4)}

lemma offer_widen {C C' : Cap4} {σ : Share} {a f B0 g0 : ℕ}
    (h : Offer M F A σ a f B0 g0 C) (hcap : leCap4 C C') :
    Offer M F A σ a f B0 g0 C' := by
  intro S hs
  obtain ⟨b,n,w,hb,hb',hn,hr,hw,hw',hf,hm,H,hd,hc,hp,hv⟩ := h S hs
  exact ⟨b,n,w,hb,hb',hn,hr,hw,hw',hf,hm,H,hd,
    fun j => hasCap4_mono (c1 := (C,25000)) ⟨hcap,le_rfl⟩ (hc j),hp,hv⟩

lemma scopedCap_in {ss : List Stage} (h : scopedListOK W e f ss) :
    leCap4 (suffixCap W ss) (rowClass4 W.skI).1 := by
  induction ss generalizing f with
  | nil => exact h.1
  | cons s ss ih =>
    obtain ⟨hs,ht⟩ := h
    have hL := hs.1.1
    have hR := ih ht
    change leCap4 (maxCap4 (rowClass4 s.r).1 (suffixCap W ss)) (rowClass4 W.skI).1
    exact ⟨max_le hL.1 hR.1,max_le hL.2.1 hR.2.1,max_le hL.2.2.1 hR.2.2.1,max_le hL.2.2.2 hR.2.2.2⟩

lemma scopedLastLevel (hl : LastCut M F A (rowClass4 W.h0).1 W.h0.A W.h0.g)
    (hs : B ⊆ A) (hk : inside W W.h0 f) :
    Offer M F B unitShare W.skI.g f W.h0.A W.h0.g (suffixCap W []) := by
  obtain ⟨_,hb,hb',hg,hr,hi⟩ := hk
  intro S hS
  obtain ⟨H,hn,hc,hj,hv⟩ := hl S hS
  refine ⟨_,_,1,hb,hb',hg,hr,zero_le_one,le_rfl,?_,fun _ _ _ => le_rfl,H,hn,hc,hj,?_⟩
  · rw [one_mul, floorV]
    exact add_le_add_left (Nat.cast_le.mpr hi) _
  · exact fun γ hγ => hv γ (hs hγ)

lemma scopedWitnessStep {ss : List Stage} (hsub : B ⊆ A)
    (a : Helper s.r s.m)
    (hw : WitnessAt M F A (A.filter (fun γ => ¬ jetZero s.m (kernels M F) a.q γ))
      (rowClass4 s.r).1 s.r.A s.r.g) :
    WitnessAt M F B (B \ rest (s := s) B a (kernels M F)) (suffixCap W (s::ss)) s.r.A s.r.g := by
  intro S hS hx
  obtain ⟨γ,hγ,ht⟩ := hx
  obtain ⟨hb,hc⟩ := Finset.mem_sdiff.mp hγ
  have hn : ¬ jetZero s.m (kernels M F) a.q γ :=
    fun h => hc (Finset.mem_filter.mpr ⟨hb,h⟩)
  obtain ⟨H,hd,hp,hj,hv⟩ := hw S hS ⟨γ,Finset.mem_filter.mpr ⟨hsub hb,hn⟩,ht⟩
  exact ⟨H,hd,fun i => hasCap4_mono (c1 := ((rowClass4 s.r).1,25000))
    ⟨leCap4_max_left _ _, le_rfl⟩ (hp i), hj,fun γ hγ => hv γ (hsub hγ)⟩

lemma scopedAfterStep {ss : List Stage} {T : Finset K} {σ : Share}
    (x : ChainBase D g e C) (hs : T ⊆ C)
    (a : Helper s.r s.m) (hv : Fails s.m a.q T (kernels M F))
    (hpr : startingPrice W A (kernels M F) a.q)
    (hg : Estimates σ (pricing (scopedRun W s ss)) T (kernels M F))
    (hc : common (scopedRun W s ss)) (hp : scopedPay W e s ss) :
    σ.total T ≤ (scopedCost W e s ss : ℚ) := by
  apply σ.bill_le.mp
  unfold scopedPay at hp
  unfold scopedCost
  split <;> rename_i h
  · rw [ite_eq_left h] at hp
    exact slope_charge (last := lastIn W s.next ss) a D (hs.trans x.sub) hv hpr hg hc hp
  · rw [ite_eq_right h] at hp
    exact further_charge (last := lastIn W s.next ss) x a hs hv hpr hg hc hp

lemma scopedPricePath {ss : List Stage} (x : ChainBase D g e C) (hs : B ⊆ C)
    (src : ScopedPackage M F A W ss) (ok : scopedListOK W e f ss) :
    ∃ σ : Share, Offer M F B σ W.skI.g f W.h0.A W.h0.g (suffixCap W ss) ∧
      (B.card : ℚ) ≤ σ.total B + (scopedPriceList W e f ss : ℚ) := by
  induction ss generalizing B f with
  | nil =>
    refine ⟨unitShare,scopedLastLevel src.last (hs.trans x.sub) ok,?_⟩
    rw [unitShare_total,scopedPriceList,Nat.cast_zero, add_zero]
  | cons s ss ih =>
    obtain ⟨a,hpr,hcut⟩ := (src.stage s List.mem_cons_self).1
    obtain ⟨⟨hi,hfg,hn,hc,hp⟩,ht⟩ := ok
    have hsrc : ScopedPackage M F A W ss :=
      ⟨src.last,src.headChamber,fun k hk => src.stage k (List.mem_cons_of_mem s hk),src.quote⟩
    have hch : Chamber4 (suffixCap W ss) :=
      suffixCap_chamber src.headChamber (fun k hk => (hsrc.stage k hk).2)
    let T := rest (s := s) B a (kernels M F)
    have hsub : T ⊆ B := Finset.filter_subset _ _
    have htc := hsub.trans hs
    obtain ⟨σ,hoff,hbill⟩ := ih htc hsrc ht
    have hest : Estimates σ (pricing (scopedRun W s ss)) T (kernels M F) := by
      have hd : 1 ≤ s.m := hc.2.2.2.1
      have hb := src.quote T (htc.trans x.sub) σ s.next s.m (suffixCap W ss)
        hd hch hoff
      change Estimates σ { pricing (xPlan W) with
        C1 := (rowClass4 (lastIn W s.next ss)).1, fl := s.next, depth := s.m } T (kernels M F)
      rwa [lastIn_cap hch]
    have hf : Fails s.m a.q T (kernels M F) := fun γ hγ => (Finset.mem_filter.mp hγ).2
    have hcost := scopedAfterStep x htc a hf hpr hest hc hp
    have hw := scopedWitnessStep (W := W) (ss := ss) (hs.trans x.sub) a hcut
    obtain ⟨_,hb,hb',hgt,hr,hfl⟩ := hi
    have hoff' : Offer M F T σ W.skI.g s.next W.h0.A W.h0.g (suffixCap W (s::ss)) :=
      offer_widen hoff (leCap4_max_right _ _)
    refine ⟨blend T σ hfg hn,blend_offer hoff' hw hb hb' hgt hr hfl hfg hn,?_⟩
    have hu := mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr (part_bounds hfg hn).2)
    have hz := hu.trans (toll_bound hfg hn)
    rw [blend_total hsub,scopedPriceList,Nat.cast_add]
    linarith only [hbill,hz]

theorem scopedChainCount {ss : List Stage} (x : ChainBase D g e C)
    (src : ScopedPackage M F A W ss) (ok : scopedListOK W e W.skI.A ss)
    (hc : checks (xPlan W) e) :
    C.card ≤ cost (xPlan W) e + scopedPriceList W e W.skI.A ss := by
  obtain ⟨σ,ho,h⟩ := scopedPricePath x (Finset.Subset.refl _) src ok
  have hcap : Chamber4 (rowClass4 W.skI).1 := ch_row D.good.2.1
  have hof : Offer M F C σ W.skI.g W.skI.A W.h0.A W.h0.g (rowClass4 W.skI).1 :=
    offer_widen ho (scopedCap_in ok)
  have hest : Estimates σ (pricing (xPlan W)) C (kernels M F) := by
    simpa [pricing,xPlan] using
      src.quote C x.sub σ W.skI.A (W.ones 4).g (rowClass4 W.skI).1 D.good.2.2.2.1 hcap hof
  have h' := σ.bill_le.mp (initial_charge x hest hc)
  exact_mod_cast h.trans (add_le_add_left h' _)

end

end Koala7039
