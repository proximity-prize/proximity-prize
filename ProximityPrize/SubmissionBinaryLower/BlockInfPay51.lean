import ProximityPrize.SubmissionBinaryLower.InfSurplus51
import ProximityPrize.SubmissionBinaryLower.FourthMotionToll48
set_option autoImplicit false
section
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
private theorem load51 (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap:∀i,f.k i≤3)
    (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5554181) (Az:Finset I)
    (many:A48≤ Az.card) (forced:three f⊆Az) (joint:U⊆Az):
    gate2Weight f U 0+5224*(Az.filter fun i=>f.k i=0).card <
      ∑ i:I,if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 7200 9761 (i∈U)
        else 2*gate2Miss f i:=by
  let row (d:ℕ) (i:I):ℕ:=if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) d 9761 (i∈U)
        else 2*gate2Miss f i
  have e (i:I):row 8400 i=row 7200 i+(if i∈Az.filter (fun j=>f.k j=0) then 2400 else 0):=by
    by_cases hi:i∈Az <;> by_cases hz:f.k i=0 <;> simp [row,hi,hz,Pole48.fitted]
  have a:=gate2_load f U u1 kcap wfLo (wfHi.trans (by decide)) _ Az (le_refl _) many forced joint
  change gate2Weight f U (Az.filter fun i=>f.k i=0).card < ∑ i:I,row 8400 i at a
  simp only [e,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,smul_eq_mul] at a
  change gate2Weight f U 0+5224*(Az.filter fun i=>f.k i=0).card < ∑ i:I,row 7200 i
  unfold gate2Weight A48 at a ⊢
  omega

section
theorem cert51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5554181)
    (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
    (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
    (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
    (L B o d e β:ℕ) (bl:β≤1) (rule:Allowance f U S P t p β)
    (small:312*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤312*92000+B∧B≤120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d)
    (ready:Pole48.Infinity51.Ready f.F S (f.WF-1048574) e β)
    (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
    (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many:∀z∈S,A48≤(Az z).card)
    (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (forced:∀z∈S,three f⊆Az z)
    (gain:K→ℕ) (low:∀ z∈S,7624*L+B≤5224*((Az z).filter fun i=>f.k i=0).card+gain z)
    (unitfit:∀ z∈S,∀ i,f.k i=0→i∈Az z→(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
    (sz:100000000000≤ S.card) (tl:Toll f t.natDegree (7624*L+B))
    (tr:t.natDegree≤2000) (eff:effective f U L t.natDegree B≤23580000000)
    (mov:Pole48.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (high f) S P t 2072 21825 wY (effective f U L t.natDegree B)
      (246247809*q+2072*mixed q f.F) 15392 gain):Gate2Certificate u₀ u₁ q S P Az:=by
    let H:=mixed q f.F
    let T:=246247809*q
    let W:=workload f U L t.natDegree B
    let R:=↥(regular f)
    have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
    have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
    have hsurp:=surplus51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap pass
    have room:T+2072*H+H< Fintype.card K:=by
      rw [BF64.card_ext3]
      unfold T H
      omega
    have hsize:T+2072*H+(13537+4*2072)*H< S.card:=by unfold T H;omega
    have joint (z:K) (hz:z∈S):U⊆Az z:=by
      intro i hi
      apply (agree z hz i).mpr
      rw [←eval_linePow]
      exact p.force i hi z hz
    have edge:wY*(13537+4*2072)≤ W+2072*(f.WF-(wY-1)):=by
      have hRegLo:312*2005152≤312*(regular f).card+B:=by have:=part f kcap;omega
      unfold W workload gate2Weight A48 wY
      omega
    obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=Pole48.capture51
      (w:=wY) (W:=W) (WF:=f.WF) (s:=2072) (q:=q) (T:=T) (H:=H) (J:=13537) (d:=7200)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f U) (gate2Miss f)
      (Subtype.val:R→I) (fun _=> 156) (regular f) 156
      (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
      (fun i hi=> by
        by_cases hr:i∈regular f
        · exact ⟨⟨i,hr⟩,rfl,by simp [gate2Miss,hr]⟩
        · exact (hi (by simp [gate2Miss,hr])).elim)
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r=> (Finset.mem_filter.mp r.property).2.1)
      (fun r=> (Finset.mem_filter.mp r.property).2.2) U S P t p room
      (by rw [BF64.card_ext3];omega) hsize (by unfold H;omega) (by decide) (by decide)
      (high f) (high_ord f U) mov rfl rfl rfl edge ready hsurp
    clear hsurp edge rule ready pass
    have hEcard:E.card≤2097152*(42*q):=by
      have hRle:Fintype.card R≤2097152:=by
        rw [hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
      exact exc.trans (Nat.mul_le_mul hRle height)
    have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤246334833*q:=by
      intro j a
      have:T+2072*H≤246334833*q:=by dsimp only [T,H];omega
      exact (zcap j a).trans this
    have hWmax:weightedSupportDegree Q wY≤23261160000:=by
      have h1:weightedSupportDegree Q wY+312*(regular f).card ≤
          W+2072*(f.WF - 1048574):=by simpa only [show wY - 1=1048574 by decide] using wt

      have hRegLo:312*2005152≤312*(regular f).card+B:=by have:=part f kcap;omega
      have rg:1500000≤(regular f).card:=by omega
      change W+2072*(f.WF-1048574)≤23580000000 at eff
      omega
    have hRoot: ∀z∈S,z∉E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
      intro z hz he
      refine roots z he hz (Az z) (deg z hz) (van z hz)
        (fun i=>by rw [eval_linePow];exact agree z hz i) (unitfit z hz) ?_
      have hload:=load51 f U u1 kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (joint z hz)
      unfold W workload
      have hl:=low z hz
      unfold gate2Weight A48 at hload ⊢
      omega
    have hWint:(W:ℤ)=9176*A48-1+312*((regular f).card:ℤ)+7624*L+
        2556*((three f).card:ℤ)+10346*U.card+8288*t.natDegree+B:=by
      unfold W workload gate2Weight A48
      omega
    have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
        2*(4588:ℤ)*((Az z).card - (A48:ℤ))≤150000000:=by
      intro z hz
      have hsite (i:I) (hi:i∈Az z):
          (9176:ℤ)+2072*B6402ResidualGap.charge (f.k i) +
            (if i∈three f then (2556:ℤ) else 0)+(if i∈U then (10346:ℤ) else 0) - (if f.k i=0 then (0:ℤ) else 0) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
        have o:=ord i (fun hk h=> unitfit z hz i hk hi (by rw [h,eval_zero]))
        have hk:=kcap i
        have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
        unfold Pole48.bill resultantOrder gate2Depth at o
        unfold B6402ResidualGap.charge
        rw [min_eq_left hk]
        by_cases hj:i∈U
        · have h:=u1 i hj
          have nr:=notreg (by omega)
          simp [h,hj,three,nr] at o ⊢
          omega
        interval_cases h:f.k i
        · have nr:=notreg (by decide);simp [h,nr,three,hj] at o ⊢;omega
        · have nr:=notreg (by decide);simp [h,nr,three,hj] at o ⊢;omega
        · by_cases hr:i∈regular f <;> simp [h,hr,three,hj] at o ⊢ <;> omega
        · have nr:=notreg (by decide);simp [h,nr,three,hj] at o ⊢;omega
      have hsumL:=Finset.sum_le_sum (fun i hi=> hsite i hi)
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
        ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (joint z hz),
        ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const, ← Finset.mul_sum] at hsumL
      simp only [nsmul_eq_mul] at hsumL
      have hcg:=charge_gap_identity f kcap (Az z)

      have hgg:=toll f wfLo kcap t.natDegree (7624*L+B) tl (Az z) (many z hz) (forced z hz)
      rw [←hcg] at hgg
      have hfl:wY-1≤ f.WF:=f.lower
      have hintW:=Int.ofNat_le.mpr wt
      push_cast [Nat.cast_sub hfl] at hintW
      rw [hWint,show ((wY-1:ℕ):ℤ)=1048574 by decide] at hintW
      push_cast at hsumL ⊢
      have aa:((Az z).filter fun i=>f.k i=0).card≤ count f.k 0:=by
        apply Finset.card_le_card
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
      have bb:=low z hz
      omega
    exact ⟨Q,E,qn,qd,hEcard,hSeed,hWmax,hRoot,hDef⟩

end
section
open B6407NativeLabelAssembly
theorem pay51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5554181)
    (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
    (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
    (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
    (L B o d e β:ℕ) (bl:β≤1) (rule:Allowance f U S P t p β)
    (small:312*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤312*92000+B∧B≤120000000)
    (ready:Pole48.Infinity51.Ready f.F S (f.WF-1048574) e β)
    (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
    (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many:∀z∈S,A48≤(Az z).card)
    (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (forced:∀z∈S,three f⊆Az z)
    (gain:K→ℕ) (low:∀ z∈S,7624*L+B≤5224*((Az z).filter fun i=>f.k i=0).card+gain z)
    (unitfit:∀ z∈S,∀ i,f.k i=0→i∈Az z→(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
    (sz:100000000000≤ S.card) (tl:Toll f t.natDegree (7624*L+B))
    (tr:t.natDegree≤2000) (eff:effective f U L t.natDegree B≤23580000000)
    (cap:effective f U L t.natDegree B+15392*(count f.k 0+count f.k 1+count f.k 3)≤23601000000+15392*11400)
    (mode:(o=0∧d=0∧gain=0)∨(o=1∧36≤ d∧d≤2000 ∧
       ∃g:Pole48.Graph K q d,g.S=S ∧ ∃A:K[X],A≠0∧A.natDegree≤312197 ∧
         g.Passage A f.F BinaryIRSProfile.domain P t 1328 gain)):
    FamilyPayment u₀ u₁ q S P Az (1800000000000000000*q):=by
  apply pay47 hq
  have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d) (mov:Pole48.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (high f) S P t 2072 21825 wY (effective f U L t.natDegree B)
      (246247809*q+2072*mixed q f.F) 15392 gain):
      Gate2Certificate u₀ u₁ q S P Az:=
    cert51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap ready pass
       Az deg van many agree forced gain low unitfit sz tl tr eff mov
  rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
  · exact enough Empty (by simp [graphBill]) (Pole48.travel_zero _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hc:(2:ℤ)*Fintype.card (Pole48.Count.Rows q d)≤ graphBill q 1 d:=by
    simp only [graphBill,Nat.cast_one,mul_one]
    exact Pole48.Count.price q d hlo
  apply enough _ hc
  obtain ⟨l,u⟩:=floor f kcap
  have H:22500000000≤ effective f U L t.natDegree B:=by
    have:=part f kcap
    unfold effective workload gate2Weight A48
    omega
  rw [←ge]
  exact Pole48.Count.force6451 g wY _ 21825 15392 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (high f) (B6407HybridP64.linePow_natDegree_le _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
    (by rw [BF64.card_ext3];decide) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)

end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end
