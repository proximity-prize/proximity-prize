import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.H16JointProfiles6412
import ProximityPrize.SubmissionBinaryLower.H16JointEligible6412
import ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
set_option Elab.async false

-- merged module H16TotalProfilePayment6407
section Merged_H16TotalProfilePayment6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412JointH16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407HybridP64 (A linePow arklibBoundPowQ)
open scoped Classical BigOperators
open B6407MixedTotal (regular three regular_capture_cleared)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2400
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem regular_enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card→J, (∀ r,reg r∈S) ∧ ∀ i∈S,∃ r,reg r=i := by
  let e : Fin S.card≃↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val,fun r => (e r).property,?_⟩
  intro i hi
  exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩

private theorem regular_site {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i∈regular f) : f.k i=2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primaryDepth f i=13842 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i∉three f := fun hd => by
    have eq := fibre.1.symm.trans (Finset.mem_filter.mp hd).2
    exact (by decide : (2:ℕ)≠3) eq
  exact ⟨fibre.1,fibre.2,by (simp only [primaryDepth,ite_eq_left h,ite_eq_right nt] <;> rfl)⟩

private theorem tests_const {R : Type} [Fintype R] (m : R→ℕ) (s J T : ℕ)
    (h : ∀ i,m i=13842) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 236 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 13842 s 236 J T) := by
  simp only [h,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]

private theorem model_equation_cleared {u₀ u₁ : I→K} {q : ℕ}
    (f : Model u₀ u₁ q) (s J T H : ℕ) (hs : 1≤s) (hT : H≤T) (height : mixed q f.F≤H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryDepth f i) s q T))+
      (regular f).card*Fintype.card (B6402RegularSystem.Tests 13842 s 236 J (T+s*H))+
      Fintype.card (TotalSlots wY (weight f-f.WF) (s-1) q (T-mixed q f.F) (J-5)) <
      Fintype.card (TotalSlots wY (weight f) s q T J)+
      ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) (s-1) q (T-H))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤J+4*s ∧
      E.card≤2097152*H ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
      weightedSupportDegree Q wY+2*236*(regular f).card≤weight f+s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primaryDepth f i) (f.k i) s≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*236 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        A≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let y := linePow u₀ u₁ q
  let R := Fin (regular f).card
  obtain ⟨reg,mem,onto⟩ := regular_enum (regular f)
  have facts (r : R) := regular_site f (reg r) (mem r)
  have num :
      (∑ i,Fintype.card (Seeds (primaryDepth f i) s q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) s 236 J (T+s*H)))+
        Fintype.card (TotalSlots wY (weight f-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-5)) <
      Fintype.card (TotalSlots wY (weight f) s q T J)+
        (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) (s-1) q (T-H))) := by
    have eq := tests_const (fun r : R => primaryDepth f (reg r)) s J (T+s*H) (fun r => (facts r).2.2)
    rw [eq,show Fintype.card R=(regular f).card from Fintype.card_fin _,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ r : R,reg r=i ∧ 236=236 := by
    obtain ⟨r,hr⟩ := onto i hi
    exact ⟨r,hr,rfl⟩
  have marks (i : I) (hi : missDepth f i≠0) :
      ∃ r : R,reg r=i ∧ 236=missDepth f i := by
    by_cases hh : i∈regular f
    · obtain ⟨r,hr⟩ := onto i hh
      exact ⟨r,hr,by simp only [missDepth,ite_eq_left hh]⟩
    · exact (hi (by simp only [missDepth,ite_eq_right hh])).elim
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,cap⟩ := regular_capture_cleared
    (w:=wY) (W:=weight f) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H) (J:=J)
    (by decide) hs hT BinaryIRSProfile.domain y
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (primaryDepth f) (missDepth f)
    reg (fun _ => 236) marks (regular f) (three f) 13606 236 3416 A
    (by decide) (by decide) cover (fun _ => rfl) (fun _ => rfl) le_rfl f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have r := Finset.card_le_univ (regular f)
  rw [BinaryLargeGap.index_card] at r
  rw [show Fintype.card R=(regular f).card from Fintype.card_fin _] at ec
  have exc : E.card≤2097152*H := ec.trans (Nat.mul_le_mul_right H r)
  refine ⟨Q,E,proper,qcap,exc,sc,wt,ordQ,?_⟩
  intro z P Az safe
  exact cap z safe P Az

/-- Native P64 interpolation and cleared capture for the total-degree ticket. -/
theorem capturing_equation_cleared {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (surplus : Surplus f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤51940 ∧
      E.card≤2097152*(106*q) ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤1061479088*q) ∧
      weightedSupportDegree Q wY+2*236*(regular f).card≤weight f+3164*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primaryDepth f i) (f.k i) 3164≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*236 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        A≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  let H := mixed q f.F
  let T := 1061143704*q
  have ht : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  obtain ⟨Q,E,n,d,loss,sc,wt,ordQ,cap⟩ := model_equation_cleared f 3164 39284 T H (by decide) ht le_rfl surplus
  refine ⟨Q,E,n,d,loss.trans (Nat.mul_le_mul_left _ height),?_,wt,ordQ,cap⟩
  intro j a
  have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3164 height) T)
  exact h1.trans (by dsimp [T]; rcases hq with rfl|rfl <;> omega)

end ProximityPrize.SubmissionBinaryLower.B6412JointH16Total

end Merged_H16TotalProfilePayment6407

-- merged module H16TotalFamily6407
section Merged_H16TotalFamily6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412JointH16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407HybridP64 (A linePow BadOn6407)
open B6401FactorBound (G_val)
open scoped Classical BigOperators
open B6407MixedTotal (regular three)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 13606
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private abbrev witnessNative := H16JointPrice6412.price
private abbrev price_native := @H16JointPrice6412.priced

private theorem order_at (k r t l : ℕ) (hk : k≤3)
    (eq : resultantOrder (13606+r+t) k 3164≤l+2*r) :
    (2*13606:ℤ)+2*t+3164*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight_aux (d r t wf wfCap wpCap cA : ℕ) (hc : 1≤cA)
    (hi : wf≤wfCap) (ht : t≤15940)
    (wt : d+2*236*r≤2*(cA+236*r+3416*t)-1+3164*wf)
    (room : 2*(cA+3416*15940)-1+3164*wfCap≤wpCap) : d≤wpCap := by
  omega

theorem cleaned_weight {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {WFcap WPcap : ℕ}
    (hi : f.WF≤WFcap) (n3 : (three f).card≤15940)
    (wt : weightedSupportDegree Q wY+2*236*(regular f).card≤weight f+3164*(f.WF-(wY-1)))
    (room : 2*(13606*A+3416*15940)-1+3164*(WFcap-(wY-1))≤WPcap) :
    weightedSupportDegree Q wY≤WPcap :=
  cleaned_weight_aux (weightedSupportDegree Q wY) (regular f).card (three f).card
    (f.WF-(wY-1)) (WFcap-(wY-1)) WPcap (13606*A) (by norm_num [A])
    (Nat.sub_le_sub_right hi _) n3 wt room

private theorem charge_gap (wf : ℕ) (k : I → ℕ) (Az : Finset I) :
    (wf : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (k i) = G_val wf k Az := by
  classical
  have hsum : (∑ i ∈ Az, B6402ResidualGap.charge (k i)) =
      (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
        5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((Az.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : B6402ResidualGap.charge (k i) = (if k i = 1 then (1 : ℤ) else 0) +
        (if k i = 2 then 3 else 0) + (if 3 ≤ k i then 5 else 0) -
        (if k i = 0 then 1 else 0) := by
      unfold B6402ResidualGap.charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold G_val
  rw [hsum]
  ring

theorem cleaned_deficit {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} {gapMax : ℕ}
    (kcap : ∀ i,f.k i≤3) (forced : three f⊆Az)
    (wt : weightedSupportDegree Q wY+2*236*(regular f).card≤weight f+3164*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3164≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*236 else 0))
    (gap : G_val f.WF f.k Az≤(gapMax:ℤ)) :
    (weightedSupportDegree Q wY:ℤ)-
      (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
      2*(13606:ℤ)*((Az.card:ℤ)-A)≤(3164*gapMax:ℕ) := by
  classical
  have site (i : I) :
      (2*13606:ℤ)+(if i∈three f then (2*3416:ℤ) else 0)+3164*(2*(f.k i:ℤ)-1)≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i∈regular f then 236 else 0)
      (if i∈three f then 3416 else 0) (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
      (kcap i) (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
    push_cast at h
    norm_num [mul_ite,mul_zero] at h ⊢
    exact h
  have sumL := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
    Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az,B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have chEq : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold B6402ResidualGap.charge
    rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have wI : (weightedSupportDegree Q wY:ℤ)+2*236*(regular f).card≤
      2*(13606*A+236*(regular f).card+3416*(three f).card)-1+3164*((f.WF:ℤ)-(wY-1:ℕ)) := by
    have h := Int.ofNat_le.mpr wt
    unfold weight at h
    have hA : 1≤A := by decide
    have hpos : 1≤2*(13606*A+236*(regular f).card+3416*(three f).card) := by omega
    have hwf := f.lower
    push_cast [Nat.cast_sub hpos,Nat.cast_sub hwf] at h
    exact h
  have hG : (f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤gapMax := cg ▸ gap
  push_cast at sumL hG ⊢
  nlinarith only [wI,sumL,hG]

/-- A positive mixed total-degree dimension margin pays the entire
retained-label family using P64 cleared line-order pricing. -/
theorem payment_of_surplus_with_budget {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q)
    (kcap : ∀ i,f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<27000)
    (capBudget : ℕ) (room : 2097152*(106*q)+5299500000000000000*q≤capBudget)
    (surplus : Surplus f) : FamilyPayment u₀ u₁ q S P Az capBudget := by
  classical
  obtain ⟨Q,E,proper,qcap,exc,upper,wt,ordQ,cap⟩ := capturing_equation_cleared hq f height surplus
  let cost := 5299500000000000000*q
  have qw : weightedSupportDegree Q wY≤54648251479 := cleaned_weight hi n3 wt (by norm_num [A, wY])
  have forced (z : K) (hz : z∈S) : three f⊆Az z := by
    obtain ⟨d⟩ := native z hz
    intro i hi'
    rw [←d.fitSet]
    apply d.forcedFits i
    rw [d.orders]
    exact (Finset.mem_filter.mp hi').2
  have roots : ∀ z∈S\E,BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    intro z hz
    obtain ⟨d⟩ := native z (Finset.mem_sdiff.mp hz).1
    have pd : (P z).natDegree≤wY := d.message ▸ d.D.hPdeg
    have root : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←d.message,←d.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact d.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow,←d.fitSet,d.fullFits,d.message,d.received]
    have many : A≤(Az z).card := d.fitSet ▸ d.D.hAz_card
    exact cap z (P z) (Az z) (Finset.mem_sdiff.mp hz).2 pd root fit many (forced z (Finset.mem_sdiff.mp hz).1)
  have deficit (z : K) (hz : z∈S\E) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(13606:ℤ)*((Az z).card-(A:ℤ))≤85424836 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    have hg : G_val f.WF f.k (Az z)≤(26999:ℕ) := by have := gap z hzS; omega
    exact cleaned_deficit kcap (forced z hzS) wt ordQ hg
  have ticket : SliceTicket u₀ u₁ q (S\E) P Az cost :=
    SliceTicket.lineOrder Q 13606 51940 (1061479088*q) 54648251479 85424836 (witnessNative q)
      (price_native q hq) proper qcap upper qw roots deficit
  refine ⟨E,1,fun _ => S\E,fun _ => cost,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases zz : z∈E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right exc _).trans room


theorem joint_family_or_failed {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q)
    (cap : ∀ i, f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<27000) :
    FamilyPayment u₀ u₁ q S P Az (5299500000500000000*q) ∨ Failed f := by
  classical
  by_cases fail : Failed f
  · exact Or.inr fail
  left
  by_cases nonempty : S.Nonempty
  · obtain ⟨z,hz⟩ := nonempty
    obtain ⟨d⟩ := native z hz
    exact payment_of_surplus_with_budget hq f height cap hi n3 S P Az native gap _ (by omega)
      (surplus_of_passes_general hq f height d cap fail)
  · have h : S=∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    exact ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,fun i => Fin.elim0 i,by simp [h]⟩

#print axioms joint_family_or_failed

end ProximityPrize.SubmissionBinaryLower.B6412JointH16Total

end Merged_H16TotalFamily6407
