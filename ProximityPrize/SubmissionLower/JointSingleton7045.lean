import ProximityPrize.SubmissionLower.WideHelper7045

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

def jointSingletonStage (W : WindowCert) (low x y z : Class4) (s : Stage) (ss : List Stage) : ℕ :=
  scopedCost W .plain s ss +
    if s.quick then 0 else terminalSingletonBump (scopedRun W s ss) low x y z

def jointSingletonPrice (W : WindowCert) (low x y z : Class4) (f : ℕ) : List Stage → ℕ
  | [] => 0
  | s :: ss => toll W.skI.g f s.next (jointSingletonStage W low x y z s ss) +
    jointSingletonPrice W low x y z s.next ss

def jointSingletonChecks (W : WindowCert) (low x y z : Class4) : List Stage → Prop
  | [] => True
  | s :: ss => (s.quick = false → terminalSingletonChecks (scopedRun W s ss) low x y z) ∧
    jointSingletonChecks W low x y z ss

instance (W : WindowCert) (low x y z : Class4) (ss : List Stage) :
    Decidable (jointSingletonChecks W low x y z ss) := by
  induction ss with
  | nil => exact isTrue trivial
  | cons s ss ih =>
    letI := ih
    exact inferInstanceAs (Decidable ((s.quick = false →
      terminalSingletonChecks (scopedRun W s ss) low x y z) ∧ jointSingletonChecks W low x y z ss))

def jointSingletonTotal (W : WindowCert) (e : Reserve) (low x y z : Class4) (ss : List Stage) : ℕ :=
  staticPrice W + cost (xPlan W) e + singletonFee (pricing (xPlan W)) x y z +
    jointSingletonPrice W low x y z W.skI.A ss

section
variable {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {A B : Finset K} {W : WindowCert}
    {D : Donors (xPlan W) A (kernels M F)} {g : Factors (D.G 4)}
    {p U V : Poly4} {low x y z : Class4}

structure JointWide (F : P1.FamilyAt T7000 M Γ) (A : Finset K)
    (p U V : Poly4) (low x y z : Class4) : Prop where
  irr : Irreducible p
  nd : ¬p ∣ U * V
  chX : Chamber4 x.1
  chY : Chamber4 y.1
  chZ : Chamber4 z.1
  lo : leClass4 low (exactClass4 p)
  xCap : leClass4 (exactClass4 p) x
  yCap : HasCap4 U y
  zCap : HasCap4 V z
  on : ∀ γ ∈ A, p ∈ kernels M F γ → U * V ∈ kernels M F γ

private theorem joint_price_path {ss : List Stage} {f : ℕ}
    (start : OmissionStart D)
    (wide : JointWide F A p U V low x y z)
    (other : ∀ q ∈ through D g 5, q ≠ p → ordinaryCert (xPlan W) A (kernels M F) q)
    (src : ScopedPackage M F A W ss) (ok : scopedListOK W .plain f ss)
    (checks : jointSingletonChecks W low x y z ss) (hs : B ⊆ A) :
    ∃ σ : Share, Offer M F B σ W.skI.g f W.h0.A W.h0.g (suffixCap W ss) ∧
      (B.card : ℚ) ≤ σ.total B + (jointSingletonPrice W low x y z f ss : ℚ) := by
  induction ss generalizing B f with
  | nil =>
    refine ⟨unitShare, scopedLastLevel src.last hs ok, ?_⟩
    rw [unitShare_total, jointSingletonPrice, Nat.cast_zero, add_zero]
  | cons s ss ih =>
    obtain ⟨a, hpr, hcut⟩ := (src.stage s List.mem_cons_self).1
    obtain ⟨⟨hi,hfg,hn,hc,hcheck⟩,ht⟩ := ok
    have hsrc : ScopedPackage M F A W ss :=
      ⟨src.last,src.headChamber,fun k hk => src.stage k (List.mem_cons_of_mem s hk),src.quote⟩
    have hch : Chamber4 (suffixCap W ss) :=
      suffixCap_chamber src.headChamber (fun k hk => (hsrc.stage k hk).2)
    let T := rest (s := s) B a (kernels M F)
    have hsub : T ⊆ B := Finset.filter_subset _ _
    have hTA := hsub.trans hs
    obtain ⟨σ,hoff,hbill⟩ := ih hsrc ht checks.2 hTA
    have hest : Estimates σ (pricing (scopedRun W s ss)) T (kernels M F) := by
      have hd : 1 ≤ s.m := hc.2.2.2.1
      have hb := src.quote T hTA σ s.next s.m (suffixCap W ss) hd hch hoff
      change Estimates σ { pricing (xPlan W) with
        C1 := (rowClass4 (lastIn W s.next ss)).1, fl := s.next, depth := s.m } T (kernels M F)
      rwa [lastIn_cap hch]
    have hf : Fails s.m a.q T (kernels M F) := fun γ hγ => (Finset.mem_filter.mp hγ).2
    have hcost : σ.total T ≤ (jointSingletonStage W low x y z s ss : ℚ) := by
      apply σ.bill_le.mp
      unfold jointSingletonStage scopedCost scopedPay at *
      by_cases hq : s.quick = true
      · simp only [hq, ↓reduceIte, add_zero] at hcheck ⊢
        exact slope_charge (last := lastIn W s.next ss) a D hTA hf hpr hest hc hcheck
      · have hfalse : s.quick = false := Bool.eq_false_of_not_eq_true hq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hcheck ⊢
        exact helper_singleton_surcharge start a hTA hf hpr wide.irr wide.nd wide.chX wide.chY wide.chZ
          wide.lo wide.xCap wide.yCap wide.zCap wide.on other hest hc hcheck (checks.1 hfalse)
    have hw := scopedWitnessStep (W := W) (ss := ss) hs a hcut
    obtain ⟨_,hb,hb',hgt,hr,hfl⟩ := hi
    have hoff' : Offer M F T σ W.skI.g s.next W.h0.A W.h0.g (suffixCap W (s::ss)) :=
      offer_widen hoff (leCap4_max_right _ _)
    refine ⟨blend T σ hfg hn,blend_offer hoff' hw hb hb' hgt hr hfl hfg hn,?_⟩
    have hu := mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr (part_bounds hfg hn).2)
    have hz' := hu.trans (toll_bound hfg hn)
    rw [blend_total hsub,jointSingletonPrice,Nat.cast_add]
    linarith only [hbill,hz']

theorem scopedJointSingleton {ss : List Stage} {e : Reserve}
    (start : OmissionStart D)
    (wide : JointWide F A p U V low x y z)
    (other : ∀ q ∈ through D g 5, q ≠ p → ordinaryCert (xPlan W) A (kernels M F) q)
    (hp : p ∈ through D g 5) (loss : leClass4 e.loss (exactClass4 p))
    (src : ScopedPackage M F A W ss) (ok : scopedListOK W .plain W.skI.A ss)
    (pathChecks : jointSingletonChecks W low x y z ss)
    (initial : singletonGuards (pricing (xPlan W)) x y z)
    (guard : checks (xPlan W) e)
    (hhead : Chamber4 (rowClass4 W.skI).1) (hdepth : 1 ≤ (W.ones 4).g) :
    staticPrice W + A.card ≤ jointSingletonTotal W e low x y z ss := by
  classical
  obtain ⟨σ,ho,h⟩ := joint_price_path start wide other src ok pathChecks (Finset.Subset.refl _)
  have hof : Offer M F A σ W.skI.g W.skI.A W.h0.A W.h0.g (rowClass4 W.skI).1 :=
    offer_widen ho (scopedCap_in ok)
  let P := off M F A p
  let Q := locus A (kernels M F) p
  have hP : P ⊆ A := Finset.filter_subset _ _
  have hQ : Q ⊆ A := Finset.filter_subset _ _
  have offEst : Estimates σ (pricing (xPlan W)) P (kernels M F) := by
    simpa [pricing,xPlan] using src.quote P hP σ W.skI.A (W.ones 4).g (rowClass4 W.skI).1
      hdepth hhead (hof.subset hP)
  have onEst : Estimates σ (pricing (xPlan W)) A (kernels M F) := by
    simpa [pricing,xPlan] using src.quote A (Finset.Subset.refl _) σ W.skI.A (W.ones 4).g
      (rowClass4 W.skI).1 hdepth hhead hof
  have offBase : ChainBase D g e P := by
    simpa [P,Finset.prod_singleton] using
      (omission_paid_base (E := {p}) start (Finset.singleton_subset_iff.mpr hp)
        (Finset.singleton_nonempty p) (fun q hq hn => other q hq (fun eq => hn (by simp [eq])))
        (by simpa only [Finset.prod_singleton] using loss))
  have offPrice := initial_charge offBase offEst guard
  have onPrice : σ.bill Q ≤ singletonFee (pricing (xPlan W)) x y z := by
    have est := onEst.split wide.irr wide.nd wide.chX wide.chY wide.chZ wide.xCap wide.yCap wide.zCap
      initial.1 initial.2 hQ (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => wide.on γ (hQ hγ) (Finset.mem_filter.mp hγ).2)
    exact (σ.bill_le.mpr est).trans (fee_mono (fun _ => le_rfl) wide.xCap)
  have cover : A ⊆ P ∪ Q := by
    intro γ hγ
    by_cases hpγ : p ∈ kernels M F γ
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,hpγ⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,hpγ⟩)
  have head : σ.bill A ≤ cost (xPlan W) e + singletonFee (pricing (xPlan W)) x y z :=
    (σ.bill_mono cover).trans ((σ.bill_union _ _).trans (Nat.add_le_add offPrice onPrice))
  have hbound := h.trans (add_le_add_left (σ.bill_le.mp head) _)
  unfold jointSingletonTotal
  rw [Nat.add_assoc (staticPrice W),Nat.add_assoc (staticPrice W)]
  exact_mod_cast add_le_add_right hbound (staticPrice W : ℚ)

end

end

#print axioms scopedJointSingleton

end Koala7039
