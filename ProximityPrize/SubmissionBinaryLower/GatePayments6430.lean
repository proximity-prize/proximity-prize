import ProximityPrize.SubmissionBinaryLower.StrongFourthGates6430

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401FactorBound (G_val)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count DeterminantGate)
open B6407SmallGateOrdinary (Geometry DerivativeGate)
open B6430StrongFourthGates
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem charge_regular_6430 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card + 3 * (three f).card =
    B6407LabelAlphabet.charge f := by
  unfold B6407LabelAlphabet.charge
  have eq : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f) =
      B6407LabelAlphabet.exceptions f := by
    ext i
    simp only [B6407LabelAlphabet.exceptions, regular, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [eq]
  rfl

theorem gates_or_payment_6430 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (lower : 5242874 ≤ f.WF) (upper : f.WF < 5872020)
    (seed : wYZ q f.F ≤ 1902) (height : mixed q f.F ≤ 41*q)
    (charge : B6407LabelAlphabet.charge f < 143208)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, G_val f.WF f.k (Az z) < 60001) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) ∨
      (ResidualWindow f ∧ Geometry f ∧ DerivativeGate f ∧
        f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 442799) := by
  have kcap (i : I) : f.k i ≤ 3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have height' : mixed q f.F ≤ 106*q := by omega
  have ev : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 143207 := by rw [charge_regular_6430]; omega
  have vCap : (three f).card ≤ 47735 := by omega
  have hdegS (z : K) (hz : z ∈ S) : (P z).natDegree ≤ wY := by
    obtain ⟨d⟩ := native z hz; exact d.message ▸ d.D.hPdeg
  have hvanS (z : K) (hz : z ∈ S) : evalContact (evalZContact f.F z) (P z) = 0 := by
    obtain ⟨d⟩ := native z hz; rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan
  have hmanyS (z : K) (hz : z ∈ S) : 1479943 ≤ (Az z).card := by
    obtain ⟨d⟩ := native z hz; rw [← d.fitSet]; exact d.D.hAz_card
  have hagreeS (z : K) (hz : z ∈ S) (i : I) :
      i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i := by
    obtain ⟨d⟩ := native z hz; rw [← d.fitSet, d.fullFits, d.message, d.received]
  have hforcedS (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    intro i hi; obtain ⟨d⟩ := native z hz; rw [← d.fitSet]
    exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
  have hgapS (z : K) (hz : z ∈ S) : G_val f.WF f.k (Az z) ≤ 60000 := by
    have := gap z hz; omega

  have hgap0 (z : K) (hz : z ∈ S) : 0 ≤ G_val f.WF f.k (Az z) := by
    obtain ⟨d⟩ := native z hz
    rw [← d.fitSet, ← d.weight, ← d.orders, gap_native]
    have h1 := d.D.a1_3a2_5a3_le
    have h2 := d.D.hWF_lo
    norm_num [wY] at h1 h2
    omega
  have mainFourth : FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) ∨
      7 * f.WF + 2097152 + 8 < 8 * (count f.k 2 + 2 * count f.k 3) + 23 * wY := by
    by_cases v0 : (three f).card ≤ 5522
    case pos =>
      rcases Interval0.gate1_either_cert_or_bounds hq f lower upper.le height' kcap (by omega) (by omega) S P Az
          hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨_,four,_,_,_⟩
      · left
        obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩ := paid
        have ticket : SliceTicket u₀ u₁ q S P Az (4513823163671509248*q) :=
          SliceTicket.lineOrder Q 5300 21802 (750181260*q) 23950132803 102600000
            (Interval0.gate1Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt van deficit
        refine ⟨∅,1,fun _ => S,fun _ => 4513823163671509248*q,fun _ => Finset.Subset.refl _,?_,fun _ => ticket,?_⟩
        · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
        · rw [Fin.sum_univ_one,Finset.card_empty]; omega
      exact Or.inr four
    by_cases v1 : (three f).card ≤ 9456
    case pos =>
      rcases Interval1.gate1_either_cert_or_bounds hq f lower upper.le height' kcap (by omega) (by omega) S P Az
          hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨_,four,_,_,_⟩
      · left
        obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩ := paid
        have ticket : SliceTicket u₀ u₁ q S P Az (4340448378000419132*q) :=
          SliceTicket.lineOrder Q 5300 21554 (750174264*q) 23645792703 98640000
            (Interval1.gate1Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt van deficit
        refine ⟨∅,1,fun _ => S,fun _ => 4340448378000419132*q,fun _ => Finset.Subset.refl _,?_,fun _ => ticket,?_⟩
        · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
        · rw [Fin.sum_univ_one,Finset.card_empty]; omega
      exact Or.inr four
    by_cases v2 : (three f).card ≤ 13050
    case pos =>
      rcases Interval2.gate1_either_cert_or_bounds hq f lower upper.le height' kcap (by omega) (by omega) S P Az
          hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨_,four,_,_,_⟩
      · left
        obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩ := paid
        have ticket : SliceTicket u₀ u₁ q S P Az (4167079338329374774*q) :=
          SliceTicket.lineOrder Q 5300 21302 (750167268*q) 23339274687 94680000
            (Interval2.gate1Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt van deficit
        refine ⟨∅,1,fun _ => S,fun _ => 4167079338329374774*q,fun _ => Finset.Subset.refl _,?_,fun _ => ticket,?_⟩
        · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
        · rw [Fin.sum_univ_one,Finset.card_empty]; omega
      exact Or.inr four
    by_cases v3 : (three f).card ≤ 17696
    case pos =>
      rcases Interval3.gate1_either_cert_or_bounds hq f lower upper.le height' kcap (by omega) (by omega) S P Az
          hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨_,four,_,_,_⟩
      · left
        obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩ := paid
        have ticket : SliceTicket u₀ u₁ q S P Az (3946432727241038604*q) :=
          SliceTicket.lineOrder Q 5300 20978 (750158364*q) 22950428283 89640000
            (Interval3.gate1Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt van deficit
        refine ⟨∅,1,fun _ => S,fun _ => 3946432727241038604*q,fun _ => Finset.Subset.refl _,?_,fun _ => ticket,?_⟩
        · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
        · rw [Fin.sum_univ_one,Finset.card_empty]; omega
      exact Or.inr four
    rcases Interval4.gate1_either_cert_or_bounds hq f lower upper.le height' kcap (by omega) (by omega) S P Az
        hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨_,four,_,_,_⟩
    · left
      obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩ := paid
      have ticket : SliceTicket u₀ u₁ q S P Az (3568186265430219624*q) :=
        SliceTicket.lineOrder Q 5300 20418 (750143100*q) 22357432629 81000000
          (Interval4.gate1Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt van deficit
      refine ⟨∅,1,fun _ => S,fun _ => 3568186265430219624*q,fun _ => Finset.Subset.refl _,?_,fun _ => ticket,?_⟩
      · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
      · rw [Fin.sum_univ_one,Finset.card_empty]; omega
    exact Or.inr four
  rcases mainFourth with paid | four
  · exact Or.inl paid
  have mainDeriv : FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) ∨
      (3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1048500 ∧
       f.WF ≤ 5592400 ∧ count f.k 0 + count f.k 1 < 252000) := by
    by_cases v5 : (three f).card ≤ 44598
    case pos =>
      rcases Interval5.gate1_either_cert_or_bounds hq f lower upper.le height' kcap (by omega) (by omega) S P Az
          hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨_,deriv,hw,p⟩
      · left
        obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩ := paid
        have ticket : SliceTicket u₀ u₁ q S P Az (1750719685842739860*q) :=
          SliceTicket.lineOrder Q 5300 17594 (750069748*q) 19026057475 39480000
            (Interval5.gate1Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt van deficit
        refine ⟨∅,1,fun _ => S,fun _ => 1750719685842739860*q,fun _ => Finset.Subset.refl _,?_,fun _ => ticket,?_⟩
        · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
        · rw [Fin.sum_univ_one,Finset.card_empty]; omega
      exact Or.inr ⟨deriv,hw,p⟩
    rcases Interval6.gate1_either_cert_or_bounds hq f lower upper.le height' kcap (by omega) (by omega) S P Az
        hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨_,deriv,hw,p⟩
    · left
      obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩ := paid
      have ticket : SliceTicket u₀ u₁ q S P Az (1078446104403885302*q) :=
        SliceTicket.lineOrder Q 5175 16394 (750042612*q) 17455203881 24120000
          (Interval6.gate1Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt van deficit
      refine ⟨∅,1,fun _ => S,fun _ => 1078446104403885302*q,fun _ => Finset.Subset.refl _,?_,fun _ => ticket,?_⟩
      · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
      · rw [Fin.sum_univ_one,Finset.card_empty]; omega
    exact Or.inr ⟨deriv,hw,p⟩
  rcases mainDeriv with paid | ⟨deriv,hw,p⟩
  · exact Or.inl paid
  by_cases hasSeed : S.Nonempty
  case neg =>
    left
    have emp := Finset.not_nonempty_iff_eq_empty.mp hasSeed
    refine ⟨∅,0,Fin.elim0,Fin.elim0,fun i => i.elim0,?_,fun i => i.elim0,?_⟩ <;> simp [emp]
  obtain ⟨z,hz⟩ := hasSeed
  obtain ⟨d⟩ := native z hz
  have vn : count f.k 3 ≤ f.WF - 5242874 := by
    rw [← (B6407GateOrdinary.same_counts d kcap).2.2.2, ← d.weight]
    have bound := d.D.n3_2nt_le
    change d.D.n3 + 2 * d.D.nt ≤ d.D.W_F + 1 - 5242875 at bound
    omega
  rcases gate2_either_cert_or_plane hq f lower hw height' kcap vn p.le ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | pl
  · left
    obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩ := paid
    have ticket : SliceTicket u₀ u₁ q (S \ E) P Az (3311054104830343351*q) :=
      SliceTicket.lineOrder Q 4960 19029 (750200552*q) 20505853991 75120000
        (gate2Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
        (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
        (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
    refine ⟨E,1,fun _ => S \ E,fun _ => 3311054104830343351*q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
    · intro z hz
      by_cases he : z ∈ E
      · exact Finset.mem_union_left _ he
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
    · rw [Fin.sum_univ_one]; omega
  right
  have part := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at part
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at part
  have dt : DeterminantGate f := by
    unfold DeterminantGate
    rw [B6407GateOrdinary.determinant_sum f.k kcap]
    norm_num [wY]
    omega
  exact ⟨⟨lower,upper,by omega,seed,height,charge⟩,⟨dt,four,by omega,by omega,by omega,by omega⟩,
    by unfold DerivativeGate; omega,pl⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
