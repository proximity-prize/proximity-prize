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
open Koala7000.StaticDiff (b7000 csConst)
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

/-- Cubic static-surface bound on any subset of `fixedPrimes f`. -/
def staticSubPrices (W : WindowCert) (A : Finset K) (J : Marks) (P : Poly4) : Prop :=
  ∀ B ⊆ A, ∀ f : Factors P, ∀ S ⊆ fixedPrimes f,
    (loci B J S).card ≤ csConst (b7000 + W.hi) * (J4 (volume S).1).toNat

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

lemma partition_card_nodiv (σ : Share)
    (hnodiv : ∀ γ ∈ A, ∀ p ∈ fixedDiv f (D.G 0), p ∉ J γ) :
    σ.bill A ≤ (cheap f A J).card + σ.bill (loci A J (fixedNdiv f (D.G 0))) +
      σ.bill (loci A J (heavy W f)) + σ.bill (restMarks W A J f) := by
  let C := cheap f A J ∪ loci A J (fixedNdiv f (D.G 0)) ∪ loci A J (heavy W f)
  have h : A ⊆ C ∪ restMarks W A J f := by
    intro γ hγ
    by_cases hch : γ ∈ cheap f A J
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hch))
    by_cases hhv : γ ∈ loci A J (heavy W f)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hhv)
    by_cases hfx : γ ∈ loci A J (fixedPrimes f)
    · obtain ⟨p, hp, hmem⟩ := Finset.mem_biUnion.mp hfx
      have hJ : p ∈ J γ := (Finset.mem_filter.mp hmem).2
      have hnd : ¬ p ∣ D.G 0 := fun hd =>
        hnodiv γ hγ p (Finset.mem_filter.mpr ⟨hp, hd⟩) hJ
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (in_loci (Finset.mem_filter.mpr ⟨hp, hnd⟩) hγ hJ)))
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ, fun hmem => by
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact hch h1a
          · exact hfx h1b
        · exact hhv h2⟩)
  refine (σ.bill_mono h).trans ((σ.bill_union _ _).trans (Nat.add_le_add ?_ le_rfl))
  exact (σ.bill_union _ _).trans (Nat.add_le_add
    ((σ.bill_union _ _).trans (Nat.add_le_add (σ.bill_card _) le_rfl)) le_rfl)

lemma rest_bound_at {R : Pricing} {Q vm : Class4} {e : Reserve}
    (h : Estimates σ R A J) (hdepth : R.depth = depth W)
    (hm : leClass4 (mass (light f W) f.m) Q) (hc : CellChecks W e R Q vm) :
    σ.bill (restMarks W A J f) ≤ fee (R.earlyMov Q) (mass (light f W) f.m) := by
  have hs : light f W ⊆ f.s := Finset.filter_subset _ _
  apply σ.bill_le.mpr
  refine early_count_mov h f (light f W) hs
    (fun p hp => by rw [hdepth]; exact (Finset.mem_filter.mp hp).2.2.2)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1, seed_lt D f (hs hp)⟩)
    hc.qCh hm hc.gQQ hc.exQ Finset.sdiff_subset ?_ ?_
  · intro γ hγ i hi
    rw [hdepth] at hi
    exact D.van 4 i hi γ (Finset.mem_sdiff.mp hγ).1
  · intro γ hγ
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hγ
    exact active_light (W := W) f ha
      (fun h' => hn (Finset.mem_union_left _ (Finset.mem_union_left _ h')))
      (fun h' => hn (Finset.mem_union_left _ (Finset.mem_union_right _ h')))
      (fun h' => hn (Finset.mem_union_right _ h'))

lemma ndiv_bound_at {R : Pricing} {Q vm : Class4} {e : Reserve}
    (h : Estimates σ R A J) (hA0 : (W.ones 0).A < p7000)
    (hnd : leClass4 (volume (fixedNdiv f (D.G 0))) Q) (hc : CellChecks W e R Q vm) :
    σ.bill (loci A J (fixedNdiv f (D.G 0))) ≤
      fee (R.combRate Q (rowClass4 (W.ones 0)) (W.ones 0).g) (volume (fixedNdiv f (D.G 0))) := by
  have hs : fixedNdiv f (D.G 0) ⊆ f.s :=
    (fixedNdiv_sub f (D.G 0)).trans (Finset.filter_subset _ _)
  have hn : ∀ p ∈ fixedNdiv f (D.G 0), p ≠ 0 := fun p hp => (f.irr p (hs hp)).ne_zero
  have hG0_lt : (D.G 0).degreeOf 3 < p7000 :=
    lt_of_le_of_lt (leClass4_exactClass4_of_hasCap4 (D.cap 0)).2 hA0
  have hP0_ch : Chamber4 (rowClass4 (W.ones 0)).1 := ch_row (D.good.2.2.1 0)
  rw [loci, fee_vol _ hn]
  refine σ.bill_biUnion.trans (Finset.sum_le_sum fun p hp => ?_)
  have hp_fix := (Finset.mem_filter.mp hp).1
  have hndvd := (Finset.mem_filter.mp hp).2
  have hpZ : p.degreeOf 3 = 0 := (Finset.mem_filter.mp hp_fix).2.1
  have hpQ : leClass4 (exactClass4 p) Q := leClass4_trans (vol_single hn hp) hnd
  have h1 : σ.bill (locus A J p) ≤
      fee (R.crossRate Q (rowClass4 (W.ones 0)) (W.ones 0).g) (exactClass4 p) := by
    apply σ.bill_le.mpr
    exact h.cross (f.irr p (hs hp)) hpZ hndvd hG0_lt hc.qCh hP0_ch hpQ (D.cap 0)
      hc.gQP0 hc.exP0 (Finset.filter_subset _ _) (fun _ hγ => (Finset.mem_filter.mp hγ).2)
      (fun γ hγ r hr => D.van 0 r hr γ (Finset.mem_filter.mp hγ).1)
  exact h1.trans (fee_crossRate_le_combRate R Q (rowClass4 (W.ones 0)) (W.ones 0).g hpZ)

/-- Decoupled clean count on marks avoiding `fixedDiv f (D.G 0)`, charging
moving factors with `earlyMov` and non-dividing static factors via `W.ones 0`. -/
theorem clean_count_at {R : Pricing} {Q vm : Class4}
    (h : Estimates σ R A J) (hdepth : R.depth = depth W) (hA0 : (W.ones 0).A < p7000)
    (hcheap : (cheap f A J).card ≤ basicFee W)
    {e : Reserve} {E : Finset Poly4} (r : Reserved D f e E)
    (past : Continuation D f e E)
    (hvm : leClass4 (allocatedMov f W E (D.G 0)) vm)
    (hnodiv : ∀ γ ∈ A, ∀ p ∈ fixedDiv f (D.G 0), p ∉ J γ)
    (hc : CellChecks W e R Q vm) :
    σ.bill A ≤ movCostAt W e R Q vm + ∑ p ∈ E, σ.bill (locus A J p) := by
  let r0 := R.combRate Q (rowClass4 (W.ones 0)) (W.ones 0).g
  have hmovQ : leClass4 (allocatedMov f W E (D.G 0)) Q := leClass4_trans hvm hc.vmLe
  obtain ⟨hlQ, hndQ⟩ := allocation_le hmovQ
  have hlt := (rest_bound_at D f h hdepth hlQ hc).trans
    (fee_mono (earlyMov_le_combRate R Q (rowClass4 (W.ones 0)) (W.ones 0).g) (leClass4_refl _))
  have hnd := ndiv_bound_at D f h hA0 hndQ hc
  have hhv := late_count_at (r0 := r0) D f h r past
    (heavy_le_div_mov f W E (D.G 0) hvm) hc
  have hshare := fee_mono (r := r0) (fun _ => le_rfl) hvm
  rw [fee_total_mov] at hshare
  have hpart := partition_card_nodiv D f σ hnodiv
  unfold movCostAt
  change σ.bill (restMarks W A J f) ≤ fee r0 (mass (light f W) f.m) at hlt
  change σ.bill ((fixedNdiv f (D.G 0)).biUnion (locus A J)) ≤
    fee r0 (volume (fixedNdiv f (D.G 0))) at hnd
  change σ.bill A ≤ basicFee W + fee r0 vm + tailFeeAt W e R r0 vm + ∑ p ∈ E, σ.bill (locus A J p)
  unfold loci at hpart
  omega

end
end Koala7024
