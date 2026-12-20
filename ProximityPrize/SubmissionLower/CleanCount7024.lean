import ProximityPrize.SubmissionLower.Allocation7024

/-! Remove the cheap loci, then account for all remaining marks in one
common degree budget, including factors of multiplicity at least six. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7024
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 p7000)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob (hasseZ4 hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024.Contact
open scoped Classical

noncomputable section

variable {W : WindowCert} {A : Finset K} {J : Marks}
variable (D : Donors W A J) (f : Factors (D.G 4))

def restMarks (W : WindowCert) (A : Finset K) (J : Marks) {P : Poly4} (F : Factors P) :=
  A \ (cheap F A J ∪ loci A J (fixedPrimes F) ∪ loci A J (heavy W F))

lemma partition_card (σ : Share) :
    σ.bill A ≤ (cheap f A J).card + (loci A J (fixedPrimes f)).card +
      σ.bill (loci A J (heavy W f)) + σ.bill (restMarks W A J f) := by
  let C := cheap f A J ∪ loci A J (fixedPrimes f) ∪ loci A J (heavy W f)
  have h : A ⊆ C ∪ restMarks W A J f := by
    intro γ hγ
    by_cases hm : γ ∈ C
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ,hm⟩)
  refine (σ.bill_mono h).trans ((σ.bill_union _ _).trans (Nat.add_le_add ?_ le_rfl))
  exact (σ.bill_union _ _).trans (Nat.add_le_add ((σ.bill_union _ _).trans (Nat.add_le_add (σ.bill_card _) (σ.bill_card _))) le_rfl)

variable {σ : Share}

lemma rest_bound (h : Estimates σ (pricing W) A J) {e : Reserve} {E : Finset Poly4}
    (r : Reserved D f e E) (hc : baseChecks W e) :
    σ.bill (restMarks W A J f) ≤ fee ((pricing W).early (firstCap W e)) (mass (light f W) f.m) := by
  have hs : light f W ⊆ f.s := Finset.filter_subset _ _
  apply σ.bill_le.mpr
  refine early_count h f (light f W) hs (fun p hp => (Finset.mem_filter.mp hp).2.2.2)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1,seed_lt D f (hs hp)⟩) (trim_ch _)
    (allocation_le (allocation_bound D f r)).1 hc.1 hc.2 Finset.sdiff_subset ?_ ?_
  · intro γ hγ i hi
    exact D.van 4 i hi γ (Finset.mem_sdiff.mp hγ).1
  · intro γ hγ
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hγ
    exact active_light (W := W) f ha
      (fun h' => hn (Finset.mem_union_left _ (Finset.mem_union_left _ h')))
      (fun h' => hn (Finset.mem_union_left _ (Finset.mem_union_right _ h')))
      (fun h' => hn (Finset.mem_union_right _ h'))

def staticPrices : Prop :=
  ∀ Q : Class4, Chamber4 Q.1 → leClass4 (volume (fixedPrimes f)) Q →
    ∀ p ∈ fixedPrimes f, (locus A J p).card ≤ fee ((pricing W).static Q) (exactClass4 p)

lemma fixed_bound (h : staticPrices D f) {e : Reserve} {E : Finset Poly4}
    (r : Reserved D f e E) :
    (loci A J (fixedPrimes f)).card ≤
      fee ((pricing W).early (firstCap W e)) (volume (fixedPrimes f)) := by
  let Q := firstCap W e
  have hs : fixedPrimes f ⊆ f.s := Finset.filter_subset _ _
  have hv := (allocation_le (allocation_bound D f r)).2
  have hfixed := h Q (trim_ch _) hv
  rw [fee_vol _ (fun p hp => (f.irr p (hs hp)).ne_zero)]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p hp =>
    (hfixed p hp).trans (fee_mono (fun _ => le_max_left _ _) (leClass4_refl _)))

theorem clean_count (h : Estimates σ (pricing W) A J)
    (hcheap : (cheap f A J).card ≤ basicFee W) (hfixed : staticPrices D f)
    {e : Reserve} {E : Finset Poly4} (r : Reserved D f e E)
    (past : Continuation D f e E) (hc : checks W e) :
    σ.bill A ≤ cost W e + ∑ p ∈ E, σ.bill (locus A J p) := by
  have hlt := rest_bound D f h r hc.1
  have hfx := fixed_bound D f hfixed r
  have hhv := late_count D f h r past hc
  have hshare := fee_mono (r := (pricing W).early (firstCap W e)) (fun _ => le_rfl)
    (allocation_bound D f r)
  rw [fee_total] at hshare
  have hpart := partition_card D f σ
  unfold cost
  unfold loci at hpart hfx
  omega

theorem clean_slope (h : Estimates σ (pricing W) A J)
    (hcheap : (cheap f A J).card ≤ basicFee W) (hfixed : staticPrices D f)
    {e : Reserve} {E : Finset Poly4} (r : Reserved D f e E) (hc : slopeChecks W e) :
    σ.bill A ≤ slopeCost W e + ∑ p ∈ E, σ.bill (locus A J p) := by
  have hlt := rest_bound D f h r hc.1
  have hfx := fixed_bound D f hfixed r
  have hhv := slope_count D f h r hc
  have hshare := fee_mono (r := (pricing W).early (firstCap W e)) (fun _ => le_rfl)
    (allocation_bound D f r)
  rw [fee_total] at hshare
  have hpart := partition_card D f σ
  unfold slopeCost
  unfold loci at hpart hfx
  omega

end
end Koala7024
