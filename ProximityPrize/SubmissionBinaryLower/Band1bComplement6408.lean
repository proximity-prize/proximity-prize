import ProximityPrize.SubmissionBinaryLower.HardFactorResidual6407
import ProximityPrize.SubmissionBinaryLower.H16TotalFamily6407
import ProximityPrize.SubmissionBinaryLower.LabelAlphabet6407
import ProximityPrize.SubmissionBinaryLower.B6407CapSound
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6408Band1b
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A BadOn6407 linePow)
open B6401FactorBound (G_val)
open B6407H16Total
open B6407MixedTotal (regular three)
open P64LineOrder (lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- From a single `z` with `three f ⊆ Az z`, `20972 ≤ G_val f.WF f.k (Az z) ≤ 26999`,
we get BOTH `4*n0 + 2*n1 - 2*n3 ≥ 5516353 - f.WF` AND `n1 + 3*n2 + 5*n3 ≥ f.WF - 1075573`. -/
private theorem gap_forces_counts {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i≤3) (Az : Finset I) (many : A≤Az.card) (forced : three f⊆Az)
    (gapLo : 20972≤G_val f.WF f.k Az) (gapHi : G_val f.WF f.k Az≤26999) :
    (5516353-(f.WF:ℤ)≤4*(B6407GateOrdinary.count f.k 0:ℤ)+2*(B6407GateOrdinary.count f.k 1:ℤ)-
      2*(B6407GateOrdinary.count f.k 3:ℤ)) ∧
    ((f.WF:ℤ)-1075573≤(B6407GateOrdinary.count f.k 1:ℤ)+3*(B6407GateOrdinary.count f.k 2:ℤ)+
      5*(B6407GateOrdinary.count f.k 3:ℤ)) := by
  have ch_eq : G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az,B6402ResidualGap.charge (f.k i) :=
    (B6402ProfileMatch.charge_gap f.WF f.k Az).symm
  let c0 := (Az.filter fun i => f.k i=0).card
  let c1 := (Az.filter fun i => f.k i=1).card
  let c2 := (Az.filter fun i => f.k i=2).card
  let c3 := (Az.filter fun i => f.k i=3).card
  have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Az j=(Az.filter fun i => f.k i=j).card := by
    unfold BinaryLargeGap.fittedCount
    apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter,min_eq_left (kcap i)]
  have hpart : c0+c1+c2+c3=Az.card := by
    have h := BinaryLargeGap.weighted_partition f.k Az (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    rw [fc 0,fc 1,fc 2,fc 3] at h
    omega
  have hch : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=-(c0:ℤ)+(c1:ℤ)+3*(c2:ℤ)+5*(c3:ℤ) := by
    have hmin : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=
        ∑ i∈Az,B6402ResidualGap.charge (min (f.k i) 3) :=
      Finset.sum_congr rfl fun i _ => by rw [min_eq_left (kcap i)]
    have h := BinaryLargeGap.weighted_partition f.k Az B6402ResidualGap.charge
    rw [←hmin,fc 0,fc 1,fc 2,fc 3] at h
    rw [h]
    norm_num [B6402ResidualGap.charge]
    ring
  have le0 : c0≤B6407GateOrdinary.count f.k 0 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have le1 : c1≤B6407GateOrdinary.count f.k 1 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have le2 : c2≤B6407GateOrdinary.count f.k 2 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have le3 : c3≤B6407GateOrdinary.count f.k 3 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ge3 : B6407GateOrdinary.count f.k 3≤c3 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨forced hi,(Finset.mem_filter.mp hi).2⟩
  have hA : (1482269:ℤ)≤(Az.card:ℤ) := by exact_mod_cast many
  have hw : (wY-1:ℕ)=1048574 := by decide
  rw [ch_eq,hch,hw] at gapLo gapHi
  constructor <;> omega

private theorem rooms_aux (reg n3 wf : ℕ) (hreg : 1136638≤reg) (hwf : wf<5872020) :
    1048575*8600≤2*(3000*1482269+80*reg+1050*n3)-1 ∧
    1048575*8595≤2*(3000*1482269+80*reg+1050*n3)-1-wf := by
  omega

/-- Direct card bound for the band1b complement (WF > 5512000, 20972 <= G <= 26999, low charge). -/
private theorem card_le_band1b_low_charge {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (ht : mixed q f.F<106*q)
    (lo : 5512000<f.WF) (hi : f.WF<5872020)
    (lowCharge : B6407LabelAlphabet.charge f<33000)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤26999) :
    S.card≤BinaryLargeGap.band1Budget q := by
  classical
  have kcap (i : I) : f.k i≤3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have n3Le : (three f).card≤10999 := by
    change (B6407LabelAlphabet.forced f).card≤10999
    unfold B6407LabelAlphabet.charge at lowCharge; omega
  obtain ⟨Sbad, hSbad_mem, bad_card⟩ :
      ∃ Sbad : Finset K,
        (∀ z, z ∈ Sbad ↔ ∃ i ∈ three f, z ∈ S ∧ (B6407LabelFibre.leading f i).eval z = 0) ∧
        Sbad.card ≤ 10999 * (106 * q) := by
    refine ⟨(three f).biUnion fun i => S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0, ?_, ?_⟩
    · intro z
      simp only [Finset.mem_biUnion, Finset.mem_filter]
    · have ze (i : I) (hi3 : i ∈ three f) : (S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card ≤ 106 * q := by
        have hex : B6407LabelFibre.exceptional f i :=
          B6407LabelFibre.order_three_exceptional f i (Finset.mem_filter.mp hi3).2
        have nz : B6407LabelFibre.leading f i ≠ 0 := B6407LabelFibre.leading_ne f i hex
        have dg : (B6407LabelFibre.leading f i).natDegree ≤ 106 * q :=
          B6407LabelFibre.leading_seed_cap f ht.le i
        calc (S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card
            ≤ (B6407LabelFibre.leading f i).roots.toFinset.card := by
              apply Finset.card_le_card; intro z hz
              rw [Multiset.mem_toFinset, Polynomial.mem_roots nz, Polynomial.IsRoot.def]
              exact (Finset.mem_filter.mp hz).2
          _ ≤ (B6407LabelFibre.leading f i).roots.card := Multiset.toFinset_card_le _
          _ ≤ (B6407LabelFibre.leading f i).natDegree := Polynomial.card_roots' _
          _ ≤ 106 * q := dg
      calc ((three f).biUnion fun i => S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card
          ≤ ∑ i ∈ three f, (S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ three f, (106 * q) := Finset.sum_le_sum ze
        _ = (three f).card * (106 * q) := by simp
        _ ≤ 10999 * (106 * q) := Nat.mul_le_mul_right _ n3Le
  have forced_of_not_bad : ∀ z∈S, z∉Sbad → three f⊆Az z := by
    intro z hzS hzNot i hi3
    have safe : (B6407LabelFibre.leading f i).eval z≠0 := by
      intro h0
      exact hzNot ((hSbad_mem z).mpr ⟨i, hi3, hzS, h0⟩)
    exact (agree z hzS i).mpr
      (B6407LabelFibre.order_three_fits f i (Finset.mem_filter.mp hi3).2 z safe (P z) (van z hzS))
  by_cases hemp : (S\Sbad).Nonempty
  · obtain ⟨z₀,hz₀⟩ := hemp
    have hz₀S : z₀∈S := (Finset.mem_sdiff.mp hz₀).1
    have hforced0 : three f⊆Az z₀ := forced_of_not_bad z₀ hz₀S (Finset.mem_sdiff.mp hz₀).2
    obtain ⟨hLowOrd,hHighOrd⟩ := gap_forces_counts f kcap (Az z₀) (many z₀ hz₀S) hforced0
      (gap z₀ hz₀S).1 (gap z₀ hz₀S).2
    have hN : B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1+
        B6407GateOrdinary.count f.k 2+B6407GateOrdinary.count f.k 3=2097152 := by
      have h := BinaryLargeGap.weighted_partition f.k Finset.univ (fun _ => 1)
      simp only [Finset.sum_const,Finset.card_univ,BinaryLargeGap.index_card,nsmul_eq_mul,mul_one] at h
      have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Finset.univ j=B6407GateOrdinary.count f.k j := by
        unfold BinaryLargeGap.fittedCount B6407GateOrdinary.count
        apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,min_eq_left (kcap i)]
      rw [fc 0,fc 1,fc 2,fc 3] at h
      change (2097152:ℤ)=_ at h
      omega
    have regs : (regular f).card≤B6407GateOrdinary.count f.k 2 := by
      unfold regular B6407GateOrdinary.count
      apply Finset.card_le_card; intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
    have part : B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1+
        B6407GateOrdinary.count f.k 3+(regular f).card+exceptionalCount f=2097152 := by
      unfold exceptionalCount; omega
    have exc_eq : exceptionalCount f=(B6407LabelAlphabet.exceptions f).card := by
      have hdisj : Disjoint (regular f) (B6407LabelAlphabet.exceptions f) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
      have hcard : (regular f).card + (B6407LabelAlphabet.exceptions f).card = B6407GateOrdinary.count f.k 2 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        unfold B6407GateOrdinary.count
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_union, regular, B6407LabelAlphabet.exceptions,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hx : B6407LabelFibre.exceptional f i
          · exact Or.inr ⟨h, hx⟩
          · exact Or.inl ⟨h, hx⟩
      unfold exceptionalCount
      omega
    have regLo : 1136638≤(regular f).card := by
      have hch : exceptionalCount f+3*B6407GateOrdinary.count f.k 3<33000 := by
        rw [exc_eq]
        exact lowCharge
      omega
    have pass_end (upper : Bool) :
        0<encodedMargin q upper f.WF (B6407GateOrdinary.count f.k 0) (B6407GateOrdinary.count f.k 1)
          (B6407GateOrdinary.count f.k 3) (exceptionalCount f) := by
      have hWF : (5512001:ℤ)≤f.WF := by omega
      have z0 : (0:ℤ)≤B6407GateOrdinary.count f.k 0 := by positivity
      have z1 : (0:ℤ)≤B6407GateOrdinary.count f.k 1 := by positivity
      have z3 : (0:ℤ)≤B6407GateOrdinary.count f.k 3 := by positivity
      have ze : (0:ℤ)≤exceptionalCount f := by positivity
      rcases hq with rfl|rfl <;> cases upper <;> simp only [encodedMargin,ite_true,Bool.false_eq_true,ite_false,
        show (2:ℕ)≠1 by decide] <;> linarith only [hWF,hLowOrd,z0,z1,z3,ze]
    have rooms := rooms_aux (regular f).card (three f).card f.WF regLo hi
    have srcRoom : wY*8600≤weight f := rooms.1
    have cofRoom : wY*8595≤weight f-f.WF := rooms.2
    have surp : Surplus f := surplus_of_exact_margin hq f ht.le kcap srcRoom cofRoom
      (endpoint_bridge q (weight f) f.WF (mixed q f.F)
        (B6407GateOrdinary.count f.k 0) (B6407GateOrdinary.count f.k 1) (B6407GateOrdinary.count f.k 3)
        (regular f).card (exceptionalCount f) hq (mixed_lower f) ht.le part (weight_int f) pass_end)
    obtain ⟨Q,E,proper,qcap,exc,upper,wt,ordQ,cap⟩ := capturing_equation_cleared hq f ht.le surp
    have qw : weightedSupportDegree Q wY≤11424903819 :=
      cleaned_weight hi.le n3Le wt (by norm_num [A, wY])
    let G := (S\E)\Sbad
    have memS {z : K} (hz : z∈G) : z∈S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
    have notE {z : K} (hz : z∈G) : z∉E := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2
    have notB {z : K} (hz : z∈G) : z∉Sbad := (Finset.mem_sdiff.mp hz).2
    have forced (z : K) (hz : z∈G) : three f⊆Az z := forced_of_not_bad z (memS hz) (notB hz)
    have roots (z : K) (hz : z∈G) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
      have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
        rw [B6407HybridP64.eval_linePow]; exact agree z (memS hz) i
      exact cap z (P z) (Az z) (notE hz) (deg z (memS hz)) (van z (memS hz)) fit (many z (memS hz)) (forced z hz)
    have deficit (z : K) (hz : z∈G) :
        (weightedSupportDegree Q wY:ℤ)-
          (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
          2*(3000:ℤ)*((Az z).card-1482269)≤14039480 :=
      cleaned_deficit kcap (forced z hz) wt ordQ (gap z (memS hz)).2
    have gcard : G.card≤950000000000000000*q := by
      have hqcard := B6407CapSound.priced_labels u₀ u₁ 3000 10680 (1000055120*q) 11424903819 14039480 q
        (950000000000000000*q) (witnessBand1b q) hq (price_band1b hq) Q proper qw qcap upper
        G P Az (fun z hz => deg z (memS hz)) roots (fun z hz => many z (memS hz))
        (fun z hz => agree z (memS hz)) (fun z hz => bad z (memS hz)) deficit
      exact_mod_cast hqcard
    have sub : S⊆G∪(E∪Sbad) := by
      intro z hz
      by_cases hE : z∈E
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hE)
      · by_cases hB : z∈Sbad
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hB)
        · exact Finset.mem_union_left _ (by
            change z∈(S\E)\Sbad
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,hE⟩,hB⟩)
    have tot := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add gcard ((Finset.card_union_le _ _).trans (Nat.add_le_add exc bad_card))))
    unfold BinaryLargeGap.band1Budget
    rcases hq with rfl|rfl <;> omega
  · have sub : S⊆Sbad := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have sc := (Finset.card_le_card sub).trans bad_card
    unfold BinaryLargeGap.band1Budget
    rcases hq with rfl|rfl <;> omega

/-- Complete Band 1b complement proof (`WF > 5512000`, `20972 <= G <= 26999`) for `HardFactorResidual6407`. -/
theorem band1b_labels : B6407HardFactorResidual.Band1bLabels := by
  intro u₀ u₁ q hq f lo hi _seed ht _low S P Az deg van many agree bad gap
  by_cases big : 33000≤B6407LabelAlphabet.charge f
  · exact B6407LabelAlphabet.labels_of_large_charge_band hq f ht big S P Az deg van many agree bad
  · exact card_le_band1b_low_charge hq f ht lo hi (Nat.lt_of_not_ge big) S P Az deg van many agree bad gap

end ProximityPrize.SubmissionBinaryLower.B6408Band1b
