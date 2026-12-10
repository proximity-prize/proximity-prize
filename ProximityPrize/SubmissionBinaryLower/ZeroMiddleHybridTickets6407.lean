import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.B6407CapSound
set_option Elab.async false

-- merged module ZeroMiddleHybridFamily6407
section Merged_ZeroMiddleHybridFamily6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407MixedGradedShear B6407NativeLabelAssembly
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407HybridP64 (linePow eval_linePow)
open B6407LabelFibre (exceptional)
open B6407MixedTotal (regular three)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

def NativeSurplus {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (d : K[X][X]) : Prop :=
  let S := p.s
  let J := p.J
  let T := q*p.seed
  let H := mixed q f.F
  let W := spatialCap p f
  let R := ↥(regularSites f)
  let E := ↥(exceptionalSites f)
  (∑ i,Fintype.card (Seeds (primary p f i) S q T))+
    (∑ i : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) S (missed p f i.val) J (T+S*H)))+
    Fintype.card (ExceptionalRows E S (J+S) T H (fun e => missed p f e.val))+
    Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
    Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (S-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E S (J+S) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val))

private theorem tail_at {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (mid : (f.F.coeff 1).coeff 2=0) (i : I) (hi : i∈exceptionalSites f) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 (tailDegree f i) H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
        (X:Fibre K)^(tailPower f i)*L := by
  obtain ⟨ord,ex⟩ := (Finset.mem_filter.mp hi).2
  rcases ord with one|two
  · obtain ⟨L,n,cap,eq⟩ := exceptional_fibre f height i ex
    exact ⟨L,n,by simpa only [tailDegree,one,ite_true] using cap,
      by simpa only [tailPower,one,ite_true] using eq⟩
  · obtain ⟨L,n,cap,eq⟩ := exceptional_two_of_zero_middle f height mid i two ex
    have n1 : f.k i≠1 := by omega
    exact ⟨L,n,by simpa only [tailDegree,ite_eq_right n1] using cap,
      by simpa only [tailPower,ite_eq_right n1] using eq⟩

private theorem tests_zero_b (m s J cap : ℕ) :
    Fintype.card (B6402RegularSystem.Tests m s 0 J cap)=0 := by
  simp [B6402RegularSystem.Tests,B6402RegularSystem.Slice]

private theorem regular_sum_r0 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (hr : p.r=0)
    (f : Model u₀ u₁ q) (T H : ℕ) :
    (∑ r : ↥(regular f),Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J (T+p.s*H))) =
      (∑ i : ↥(regularSites f),Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (T+p.s*H))) := by
  classical
  rw [Finset.sum_coe_sort (regular f) (fun i : I => Fintype.card (B6402RegularSystem.Tests (primary p f i) p.s p.b p.J (T+p.s*H)))]
  rw [Finset.sum_coe_sort (regularSites f) (fun i : I => Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)))]
  have sub : regular f ⊆ regularSites f := by
    intro i hi
    obtain ⟨_,hk,hreg⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hk,hreg⟩
  calc
    _ = ∑ i∈regular f,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨_,hk,hreg⟩ := Finset.mem_filter.mp hi
      have hne : f.k i≠1 := by omega
      simp [primaryTest,missed,hk,hne,hreg]
    _ = _ := by
      apply Finset.sum_subset sub
      intro i hi hnot
      obtain ⟨_,h12,hreg⟩ := Finset.mem_filter.mp hi
      rcases h12 with h1|h2
      · have hm : missed p f i=0 := by simp [missed,h1,hreg,hr]
        rw [hm,tests_zero_b]
      · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩)).elim

theorem model_capture_r0 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (hr : p.r=0) (f : Model u₀ u₁ q)
    (mid : (f.F.coeff 1).coeff 2=0) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (hs : 1≤p.s) (hH : mixed q f.F≤q*p.seed) (room : 4≤p.J+p.s) (wf : wY-1≤f.WF)
    (test : NativeSurplus p f d) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤p.J+4*p.s ∧
      E.card≤2097152*(mixed q f.F) ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤q*p.seed+p.s*(mixed q f.F)) ∧
      weightedSupportDegree Q wY+2*p.b*(regular f).card≤spatialCap p f+p.s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primary p f i) (f.k i) p.s≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.b else 0)) ∧
      ∀ z∉E,∀ (P : K[X]) (fits : Finset I),P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        spatialCap p f<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let R := ↥(regular f)
  let E := ↥(exceptionalSites f)
  let reg : R→I := Subtype.val
  let ex : E→I := Subtype.val
  choose L Ln Lb Lf using fun e : E => tail_at f le_rfl mid e.val e.property
  have cover (i : I) (hi : i∈regular f) : ∃ r : R,reg r=i ∧ p.b=p.b := ⟨⟨i,hi⟩,rfl,rfl⟩
  have mark (i : I) (n : missed p f i≠0) :
      (∃ r : R,reg r=i ∧ p.b=missed p f i) ∨
        (∃ e : E,ex e=i ∧ missed p f (ex e)=missed p f i) := by
    rcases missed_site p f i n with r|e
    · obtain ⟨_,h12,hreg⟩ := Finset.mem_filter.mp r
      rcases h12 with h1|h2
      · exact (n (by simp [missed,h1,hreg,hr])).elim
      · have hm : missed p f i=p.b := by simp [missed,h2,hreg]
        exact Or.inl ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩⟩,rfl,hm.symm⟩
    · exact Or.inr ⟨⟨i,e⟩,rfl,rfl⟩
  have budget : (∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed)))+
      (∑ r : R,Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J
        (q*p.seed+p.s*(mixed q f.F))))+
      Fintype.card (ExceptionalRows E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e => missed p f e.val))+
      Fintype.card (GradedSlots wY (spatialCap p f-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4)
        d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (spatialCap p f) p.s q (q*p.seed) p.J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F)))+
      Fintype.card (ExceptionalColumns E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e => missed p f e.val)
        (fun e => tailDegree f e.val)) := by
    rw [regular_sum_r0 p hr f (q*p.seed) (mixed q f.F),f.fw]
    exact test
  have cap := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q,drop,qn,qd,loss,seed,wt,ord,capture⟩ := interpolate_cleared
    (w:=wY) (W:=spatialCap p f) (WF:=f.WF) (s:=p.s) (T:=q*p.seed) (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s)
    (by decide) hs hH (Or.inr le_rfl) BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
    (regular f) p.b f.k (primary p f) (missed p f) (fun _ => p.b) (fun e => missed p f e.val)
    (fun e => tailPower f e.val) cover mark f.fc f.F f.eq le_rfl f.irreducible
    f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) d red.1 red.2.1 cap
    (fun r => (Finset.mem_filter.mp r.property).2.1) (fun r => (Finset.mem_filter.mp r.property).2.2)
    L (fun e => tailDegree f e.val)
    (fun e => (show tailDegree f e.val≤4 by unfold tailDegree; split_ifs <;> decide).trans room)
    Ln (fun e => by unfold tailPower; split_ifs <;> decide) Lb Lf budget
  have card : Fintype.card R≤2097152 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact ⟨Q,drop,qn,qd,loss.trans (Nat.mul_le_mul_right _ card),seed,wt,ord,capture⟩

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

end Merged_ZeroMiddleHybridFamily6407

-- merged module ZeroMiddleHybridTickets6407
section Merged_ZeroMiddleHybridTickets6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly B6407GradedShear B6407IntFarkas
open B6407HybridP64 (linePow eval_linePow)
open B6407MixedTotal (regular three)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev plan13 : Plan := ⟨10000,4400,1700,24564,0,1500000000,0,0,0⟩
abbrev plan16 : Plan := ⟨7000,3080,1190,17195,0,850000000,0,0,0⟩

abbrev priceWeight13 : ℕ := 44413723399
abbrev priceGap13 : ℕ := 50600000
abbrev priceSeed13 (q : ℕ) := 1500176000*q
abbrev priceBudget13 (q : ℕ) := 4500000000000000000*q

def priceWitness13 (q : ℕ) : CapWitness :=
  if q=1 then ⟨true,293,9973613407,285,413,433040,2967871437,9973782832,0,0⟩ else ⟨true,293,9973613407,285,413,433040,2967871437,19947565664,0,0⟩

theorem priced_check13 (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 8300 (plan13.J+4*plan13.s) priceWeight13 priceGap13 q (priceSeed13 q)
      (priceBudget13 q) (priceWitness13 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

abbrev priceWeight16 : ℕ := 31089606379
abbrev priceGap16 : ℕ := 64590680
abbrev priceSeed16 (q : ℕ) := 850123200*q
abbrev priceBudget16 (q : ℕ) := 3300000000000000000*q

def priceWitness16 (q : ℕ) : CapWitness :=
  if q=1 then ⟨true,373,9474892791,210,323,433130,3780145052,9475011388,0,0⟩ else ⟨true,373,9474892791,210,323,433130,3780145052,18950022776,0,0⟩

theorem priced_check16 (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 5810 (plan16.J+4*plan16.s) priceWeight16 priceGap16 q (priceSeed16 q)
      (priceBudget16 q) (priceWitness16 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem room_budget13 {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(40*q)+priceBudget13 q≤5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  simp only [priceBudget13]
  omega

private theorem room_budget16 {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(40*q)+priceBudget16 q≤5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  simp only [priceBudget16]
  omega

theorem plan13_payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (mid : (f.F.coeff 1).coeff 2=0)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (cap : ∀ i,f.k i≤3) (hi : f.WF≤5540540)
    (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤81319)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤11500)
    (test : NativeSurplus plan13 f d) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  have ht : mixed q f.F≤40*q := window.height.le
  have hH : mixed q f.F≤q*plan13.seed :=
    ht.trans (by simpa only [Nat.mul_comm 40 q] using Nat.mul_le_mul_left q (by decide : 40≤plan13.seed))
  have wf : wY-1≤f.WF := (by decide : wY-1≤5242874).trans window.lower
  obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,capture⟩ := model_capture_r0 plan13 rfl f mid d red
    (by decide) hH (by decide) wf test
  have qw : weightedSupportDegree Q wY≤priceWeight13 :=
    cleaned_weight_zm plan13 rfl rfl rfl rfl (by decide) f cap hi alphabet wt (by decide)
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤priceSeed13 q := by
    have h1 := seed j a
    have h2 : q*plan13.seed+plan13.s*(mixed q f.F)≤priceSeed13 q := by
      simp only [plan13,priceSeed13]
      omega
    exact h1.trans h2
  have root (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    obtain ⟨b⟩ := native z hz
    have pd : (P z).natDegree≤wY := b.message ▸ b.D.hPdeg
    have eq : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←b.message,←b.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact b.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [eval_linePow,←b.fitSet,b.fullFits,b.message,b.received]
    exact capture z he (P z) (Az z) pd eq fit (native_load plan13 (by decide) b)
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(8300:ℤ)*((Az z).card-1482028)≤priceGap13 := by
    obtain ⟨b⟩ := native z hz
    exact cleaned_deficit_zm plan13 rfl rfl rfl rfl (by decide) f cap _ f.WF _ 11500 _ _ _
      wt wf (gap z hz) (B6407BetaMarked.charge_identity b cap)
      (order_sum_zm plan13 rfl rfl b cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord)
  have tk : SliceTicket u₀ u₁ q (S\E) P Az (priceBudget13 q) :=
    SliceTicket.lineOrder Q 8300 (plan13.J+4*plan13.s) (priceSeed13 q) priceWeight13 priceGap13
      (priceWitness13 q) (priced_check13 q hq) qn qd zc qw
      (fun z hz => root z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S\E,fun _ => priceBudget13 q,fun _ => Finset.sdiff_subset,?_,fun _ => tk,?_⟩
  · intro z hz
    by_cases en : z∈E
    · exact Finset.mem_union_left _ en
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,en⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul_left 2097152 ht)) _).trans (room_budget13 f)

theorem plan16_payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (mid : (f.F.coeff 1).coeff 2=0)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (cap : ∀ i,f.k i≤3) (hi : f.WF≤5540540)
    (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤81319)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (test : NativeSurplus plan16 f d) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  have ht : mixed q f.F≤40*q := window.height.le
  have hH : mixed q f.F≤q*plan16.seed :=
    ht.trans (by simpa only [Nat.mul_comm 40 q] using Nat.mul_le_mul_left q (by decide : 40≤plan16.seed))
  have wf : wY-1≤f.WF := (by decide : wY-1≤5242874).trans window.lower
  obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,capture⟩ := model_capture_r0 plan16 rfl f mid d red
    (by decide) hH (by decide) wf test
  have qw : weightedSupportDegree Q wY≤priceWeight16 :=
    cleaned_weight_zm plan16 rfl rfl rfl rfl (by decide) f cap hi alphabet wt (by decide)
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤priceSeed16 q := by
    have h1 := seed j a
    have h2 : q*plan16.seed+plan16.s*(mixed q f.F)≤priceSeed16 q := by
      simp only [plan16,priceSeed16]
      omega
    exact h1.trans h2
  have root (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    obtain ⟨b⟩ := native z hz
    have pd : (P z).natDegree≤wY := b.message ▸ b.D.hPdeg
    have eq : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←b.message,←b.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact b.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [eval_linePow,←b.fitSet,b.fullFits,b.message,b.received]
    exact capture z he (P z) (Az z) pd eq fit (native_load plan16 (by decide) b)
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(5810:ℤ)*((Az z).card-1482028)≤priceGap16 := by
    obtain ⟨b⟩ := native z hz
    have hg : G_val f.WF f.k (Az z)≤(20971:ℤ) := by have := gap z hz; omega
    exact cleaned_deficit_zm plan16 rfl rfl rfl rfl (by decide) f cap _ f.WF _ 20971 _ _ _
      wt wf hg (B6407BetaMarked.charge_identity b cap)
      (order_sum_zm plan16 rfl rfl b cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord)
  have tk : SliceTicket u₀ u₁ q (S\E) P Az (priceBudget16 q) :=
    SliceTicket.lineOrder Q 5810 (plan16.J+4*plan16.s) (priceSeed16 q) priceWeight16 priceGap16
      (priceWitness16 q) (priced_check16 q hq) qn qd zc qw
      (fun z hz => root z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S\E,fun _ => priceBudget16 q,fun _ => Finset.sdiff_subset,?_,fun _ => tk,?_⟩
  · intro z hz
    by_cases en : z∈E
    · exact Finset.mem_union_left _ en
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,en⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul_left 2097152 ht)) _).trans (room_budget16 f)

attribute [local irreducible] NativeSurplus

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

end Merged_ZeroMiddleHybridTickets6407
