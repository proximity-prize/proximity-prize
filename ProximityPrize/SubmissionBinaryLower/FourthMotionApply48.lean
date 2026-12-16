import ProximityPrize.SubmissionBinaryLower.FourthMotionToll48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace Motion48

variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
theorem cert (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5551000)
    (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
    (small:count f.k 0+count f.k 1+count f.k 3+exceptional f≤90000)
    (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
    (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
    (L B o d:ℕ) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d)
    (pass:Pressure (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d)
    (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many:∀z∈S,A48≤(Az z).card)
    (agree:∀z∈S,∀i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (forced:∀z∈S,three f⊆Az z)
    (gain:K→ℕ) (low:∀ z∈S,4200*L+B≤4200*((Az z).filter fun i=>f.k i=0).card+gain z)
    (unitfit:∀ z∈S,∀ i,f.k i=0 → i∈Az z → (fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z ≠ 0)
    (sz:100000000000≤ S.card) (tl:Toll f t.natDegree (4200*L+B))
    (tr:t.natDegree≤2000) (eff:effective f U L t.natDegree B≤23570500000)
    (mov:Pole48.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (high f) S P t 2072 21825 wY (effective f U L t.natDegree B)
      (246247809*q+2072*mixed q f.F) 15392 gain) : Gate2Certificate u₀ u₁ q S P Az := by
    let H:=mixed q f.F
    let T:=246247809*q
    let W:=workload f U L t.natDegree B
    let R:=↥(regular f)
    have hRcard : Fintype.card R = (regular f).card := Fintype.card_coe _
    have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
    have hsurp:=surplus f hq wfLo wfHi height lower kcap small U S P t p u1 ed dd L B o d E cheap pass
    have room:T+2072*H+H< Fintype.card K:=by
      rw [BF64.card_ext3]
      unfold T H
      omega
    have hsize:T+2072*H+(13537+4*2072)*H< S.card := by unfold T H;omega
    have joint (z:K) (hz:z∈S) : U⊆Az z:= by
      intro i hi
      apply (agree z hz i).mpr
      rw [←eval_linePow]
      exact p.force i hi z hz
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := Pole48.capture48
      (w := wY) (W := W) (WF := f.WF) (s := 2072) (q := q) (T := T) (H := H) (J := 13537) (d := 6688)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f U) (gate2Miss f)
      (Subtype.val : R → I) (fun _ => 156) (regular f) 156
      (fun i hi => ⟨⟨i, hi⟩, rfl, rfl⟩)
      (fun i hi => by
        by_cases hr : i ∈ regular f
        · exact ⟨⟨i, hr⟩, rfl, by simp [gate2Miss, hr]⟩
        · exact (hi (by simp [gate2Miss, hr])).elim)
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => (Finset.mem_filter.mp r.property).2.1)
      (fun r => (Finset.mem_filter.mp r.property).2.2) U S P t p room
      (by rw [BF64.card_ext3];omega) hsize (by unfold H;omega) (by decide) (by decide)
      (high f) (high_ord f U) mov hsurp
    have hEcard : E.card ≤ 2097152 * (42 * q) := by
      have hRle : Fintype.card R ≤ 2097152 := by
        rw [hRcard]; exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
      exact exc.trans (Nat.mul_le_mul hRle height)
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 246334833 * q := by
      intro j a
      have : T + 2072 * H ≤ 246334833 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hWmax : weightedSupportDegree Q wY ≤ 23261160000 := by
      have h1 : weightedSupportDegree Q wY + 312 * (regular f).card ≤
          W + 2072 * (f.WF - 1048574) := by simpa only [show wY - 1 = 1048574 by decide] using wt

      have hRegLo:2007000≤(regular f).card:=by have:=part f kcap;omega
      change W+2072*(f.WF-1048574)≤23570500000 at eff
      omega
    have hRoot : ∀z∈S,z∉E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
      intro z hz he
      refine roots z he hz (Az z) (deg z hz) (van z hz)
        (fun i=>by rw [eval_linePow];exact agree z hz i) (unitfit z hz) ?_
      have hload:=gate2_load f U u1 kcap wfLo wfHi _ (Az z) (le_refl _) (many z hz) (forced z hz) (joint z hz)
      unfold W workload
      have hl:=low z hz
      unfold gate2Weight A48 at hload ⊢
      omega
    have hWint : (W:ℤ)=9176*A48-1+312*((regular f).card:ℤ)+4200*L+
        2556*((three f).card:ℤ)+10346*U.card+8288*t.natDegree+B:=by
      unfold W workload gate2Weight A48
      omega
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (4588 : ℤ) * ((Az z).card - (A48 : ℤ)) ≤ 138824000 := by
      intro z hz
      have hsite (i : I) (hi:i∈Az z) :
          (9176 : ℤ) + 2072 * B6402ResidualGap.charge (f.k i) +
            (if i ∈ three f then (2556 : ℤ) else 0) + (if i ∈ U then (10346:ℤ) else 0) - (if f.k i=0 then (416 : ℤ) else 0) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o := ord i (fun hk h => unitfit z hz i hk hi (by rw [h, eval_zero]))
        have hk := kcap i
        have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
        unfold Pole48.bill resultantOrder gate2Depth at o
        unfold B6402ResidualGap.charge
        rw [min_eq_left hk]
        by_cases hj : i ∈ U
        · have h:=u1 i hj
          have nr:=notreg (by omega)
          simp [h,hj,three,nr] at o ⊢
          omega
        interval_cases h : f.k i
        · have nr := notreg (by decide); simp [h, nr, three,hj] at o ⊢; omega
        · have nr := notreg (by decide); simp [h, nr, three,hj] at o ⊢; omega
        · by_cases hr : i ∈ regular f <;> simp [h, hr, three,hj] at o ⊢ <;> omega
        · have nr := notreg (by decide); simp [h, nr, three,hj] at o ⊢; omega
      have hsumL := Finset.sum_le_sum (fun i hi => hsite i hi)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (forced z hz),
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (joint z hz),
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at hsumL
      simp only [nsmul_eq_mul] at hsumL
      have hcg := charge_gap_identity f kcap (Az z)

      have hgg:=toll f wfLo kcap t.natDegree (4200*L+B) tl (Az z) (many z hz) (forced z hz)
      rw [←hcg] at hgg
      have hfl : wY-1≤ f.WF:=f.lower
      have hintW:=Int.ofNat_le.mpr wt
      push_cast [Nat.cast_sub hfl] at hintW
      rw [hWint,show ((wY-1:ℕ):ℤ)=1048574 by decide] at hintW
      push_cast at hsumL ⊢
      have aa : ((Az z).filter fun i=>f.k i=0).card ≤ count f.k 0 := by
        apply Finset.card_le_card
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
      have bb := low z hz
      omega
    exact ⟨Q,E,qn,qd,hEcard,hSeed,hWmax,hRoot,hDef⟩

end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
