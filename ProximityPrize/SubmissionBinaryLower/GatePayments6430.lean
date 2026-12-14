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
set_option maxRecDepth 16000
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

private theorem pay_coarse_6441 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K → K[X]} {Az : K → Finset I}
    (paid : Gate1Certificate u₀ u₁ q S P Az) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) := by
  obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩ := paid
  have ticket : SliceTicket u₀ u₁ q S P Az (4999000000000000000*q) :=
    SliceTicket.lineOrder Q 3000 12110 (750096460*q) 13400000000 54600000
      (coarse42Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt van deficit
  refine ⟨∅,1,fun _ => S,fun _ => 4999000000000000000*q,fun _ => Finset.Subset.refl _,?_,fun _ => ticket,?_⟩
  · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
  · rw [Fin.sum_univ_one,Finset.card_empty]; omega

private theorem pay_regular_6441 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K → K[X]} {Az : K → Finset I}
    (paid : Regular41.Gate2Certificate u₀ u₁ q S P Az) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) := by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩ := paid
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az (4999000000000000000*q) :=
    SliceTicket.lineOrder Q 9549 36801 (614120067*q) 39146231947 138840000
      (regular42Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S \ E,fun _ => 4999000000000000000*q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases he : z ∈ E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one]; omega

private theorem pay_fourth_6441 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K → K[X]} {Az : K → Finset I}
    (paid : Fourth41.Gate2Certificate u₀ u₁ q S P Az) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) := by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩ := paid
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az (4999000000000000000*q) :=
    SliceTicket.lineOrder Q 4082 17899 (750156244*q) 18918406207 88200000
      (fourth42Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S \ E,fun _ => 4999000000000000000*q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases he : z ∈ E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one]; omega

private theorem pay_short_6441 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K → K[X]} {Az : K → Finset I}
    (paid : Short41.Gate2Certificate u₀ u₁ q S P Az) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) := by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩ := paid
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az (4999000000000000000*q) :=
    SliceTicket.lineOrder Q 9087 41485 (384997711*q) 43969862291 221760000
      (short42Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S \ E,fun _ => 4999000000000000000*q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases he : z ∈ E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one]; omega

private theorem pay_peak_6441 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K → K[X]} {Az : K → Finset I}
    (paid : Peak42.Gate2Certificate u₀ u₁ q S P Az) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) := by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩ := paid
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az (4999000000000000000*q) :=
    SliceTicket.lineOrder Q 9303 29997 (750082468*q) 31476408819 46560000
      (peak42Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S \ E,fun _ => 4999000000000000000*q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases he : z ∈ E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one]; omega

private theorem pay_plane_6441 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K → K[X]} {Az : K → Finset I}
    (paid : Gate2Certificate u₀ u₁ q S P Az) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) := by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩ := paid
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az (4999000000000000000*q) :=
    SliceTicket.lineOrder Q 5765 22109 (750231292*q) 23836509859 86160000
      (plane42Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S \ E,fun _ => 4999000000000000000*q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases he : z ∈ E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one]; omega

private theorem gate41_caps (wf x y v : ℕ)
    (lo : 5242874 ≤ wf) (hv : v ≤ 53964) (ht : v ≤ wf - 5242874)
    (refined : 1000 * (wf - 5242874) + 1360 * (x+y) ≤ 301930000 + 1051*v)
    (peak : 1000*(wf - 5242874)+1374*(x+y) ≤ 353125000+1*v) :
    wf ≤ 5600000 ∧ x+y ≤ 230000 := by omega

private theorem gate41_numeric (wf x y z v : ℕ)
    (lo : 5242874 ≤ wf) (hv : v ≤ 53964) (ht : v ≤ wf - 5242874)
    (part : 2097152 = x+y+z+v)
    (refined : 1000 * (wf - 5242874) + 1360 * (x+y) ≤ 301930000 + 1051*v)
    (fourth : 1000*(wf-5242874)+1317*(x+y) ≤ 297570000+1142*v)
    (pl : wf - 5242874 + 2*(x+y) ≤ 454899) :
    (3*wf - 8*1048575 + 1 < 2*(z*2+v*5)) ∧
    (7*wf + 2097152 + 8 < 8*(z+2*v)+23*1048575) ∧
    (wf - 5242874 + 2*(x+y) < 457000) ∧
    (wf - 5242874 + 2*(x+y) < 454900) ∧
    (wf - 5242874 + (x+y) < 524288) ∧
    (5*(wf-5242874)+6*(x+y)<2*1048576) ∧
    (3*(wf-5242874)+4*(x+y)<1048576+v) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem gate41_geometry {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (lo : 5242874 ≤ f.WF)
    (hv : count f.k 3 ≤ 53964) (ht : count f.k 3 ≤ f.WF - 5242874)
    (refined : 1000 * (f.WF - 5242874) + 1360 * (count f.k 0 + count f.k 1) ≤
      301930000 + 1051 * count f.k 3)
    (fourth : 1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1) ≤ 297570000+1142*count f.k 3)
    (short : 1000*(f.WF-5242874)+1314*(2*count f.k 0+count f.k 1) ≤ 296700000+1186*count f.k 3)
    (pl : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 454899) :
    Geometry f ∧ DerivativeGate f := by
  have part := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at part
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at part
  obtain ⟨det,four,p₀,p₁,h,r,derivative⟩ := gate41_numeric _ _ _ _ _ lo hv ht part refined fourth pl
  refine ⟨⟨?_,four,p₀,p₁,refined,short,fourth,h,r⟩,derivative⟩
  unfold DeterminantGate
  rw [B6407GateOrdinary.determinant_sum f.k kcap]
  exact det

private theorem gate41_n3 {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    count f.k 3 ≤ f.WF - 5242874 := by
  rw [← (B6407GateOrdinary.same_counts d kcap).2.2.2, ← d.weight]
  have bound := d.D.n3_2nt_le
  change d.D.n3 + 2 * d.D.nt ≤ d.D.W_F + 1 - 5242875 at bound
  omega

theorem gates_or_payment_6430 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (lower : 5242874 ≤ f.WF) (upper : f.WF < 5872020)
    (seed : wYZ q f.F ≤ 1902) (height : mixed q f.F < 41*q)
    (charge : B6407LabelAlphabet.charge f < 161895)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, G_val f.WF f.k (Az z) < 60001) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) ∨
      (ResidualWindow f ∧ Geometry f ∧ DerivativeGate f ∧
        f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 456999) := by
  have kcap (i : I) : f.k i ≤ 3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have height' : mixed q f.F ≤ 106*q := by omega
  have ev : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 161894 := by rw [charge_regular_6430]; omega
  have vCap : (three f).card ≤ 53964 := by omega
  have hdegS (z : K) (hz : z ∈ S) : (P z).natDegree ≤ wY := by
    obtain ⟨d⟩ := native z hz; exact d.message ▸ d.D.hPdeg
  have hvanS (z : K) (hz : z ∈ S) : evalContact (evalZContact f.F z) (P z) = 0 := by
    obtain ⟨d⟩ := native z hz; rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan
  have hmanyS (z : K) (hz : z ∈ S) : 1479542 ≤ (Az z).card := by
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
  rcases gate1_either_cert_or_bounds hq f lower upper.le height' kcap vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨coarseW, coarseP⟩
  · exact Or.inl (pay_coarse_6441 hq paid)
  by_cases hasSeed : S.Nonempty
  case neg =>
    left
    have emp := Finset.not_nonempty_iff_eq_empty.mp hasSeed
    refine ⟨∅,0,Fin.elim0,Fin.elim0,fun i => i.elim0,?_,fun i => i.elim0,?_⟩ <;> simp [emp]
  obtain ⟨z,hz⟩ := hasSeed
  obtain ⟨d⟩ := native z hz
  have vn := gate41_n3 f kcap d
  rcases Regular41.gate2_either_cert_or_plane hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | refined
  · exact Or.inl (pay_regular_6441 hq paid)
  rcases Peak42.gate2_either_cert_or_plane hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | peak
  · exact Or.inl (pay_peak_6441 hq paid)
  rcases Fourth41.gate2_either_cert_or_plane hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | fourth
  · exact Or.inl (pay_fourth_6441 hq paid)
  have v3 : count f.k 3 ≤ 53964 := vCap
  obtain ⟨hw,hpp⟩ := gate41_caps _ _ _ _ lower v3 vn refined peak
  rcases Short41.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | short
  · exact Or.inl (pay_short_6441 hq paid)
  rcases gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | pl
  · exact Or.inl (pay_plane_6441 hq paid)
  have geom := gate41_geometry f kcap lower v3 vn refined fourth short pl
  exact Or.inr ⟨⟨lower,upper,hw.trans (by decide),seed,height,charge⟩,geom.1,geom.2,by omega⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
