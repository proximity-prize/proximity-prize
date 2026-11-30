import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.MixedHybridEquation6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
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
open B6407HybridP64 (linePow eval_linePow arklibBoundPowQ)
open B6407LabelFibre (exceptional)
open P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- The exact mixed native slot test. The spatial and seed degrees of the
reduced denominator are used in every width. -/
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

private theorem regular_order {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (room : p.s≤p.base+p.r) (i : I) (hi : i∈regularSites f) :
    2*primaryTest p f i+3*p.s≤resultantOrder (primary p f i) (f.k i) p.s := by
  obtain ⟨ord,reg⟩ := (Finset.mem_filter.mp hi).2
  rcases ord with one|two
  · simp [primaryTest,primary,missed,one,reg,resultantOrder] <;> omega
  · simp [primaryTest,two,resultantOrder,Nat.mul_comm]

theorem model_equation {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (mid : (f.F.coeff 1).coeff 2=0) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (hs : 1≤p.s) (hH : mixed q f.F≤q*p.seed) (room : 4≤p.J+p.s) (rroom : p.s≤p.base+p.r)
    (test : NativeSurplus p f d) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤p.J+4*p.s ∧
      E.card≤2097152*(mixed q f.F) ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤q*p.seed+p.s*(mixed q f.F)) ∧
      ∀ z∉E,∀ (P : K[X]) (fits : Finset I),P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        spatialCap p f<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let R := ↥(regularSites f)
  let E := ↥(exceptionalSites f)
  let reg : R→I := Subtype.val
  let ex : E→I := Subtype.val
  choose L Ln Lb Lf using fun e : E => tail_at f le_rfl mid e.val e.property
  have mark (i : I) (n : missed p f i≠0) :
      (∃ r : R,reg r=i ∧ missed p f (reg r)=missed p f i) ∨
        (∃ e : E,ex e=i ∧ missed p f (ex e)=missed p f i) := by
    rcases missed_site p f i n with r|e
    · exact Or.inl ⟨⟨i,r⟩,rfl,rfl⟩
    · exact Or.inr ⟨⟨i,e⟩,rfl,rfl⟩
  have regForm (i : R) : ordinateHom (BinaryIRSProfile.domain i.val)
      (linePow u₀ u₁ q i.val) (f.F.coeff 1)=
      monomial 4 (B6402RegularWitness.quartic f.F (BinaryIRSProfile.domain i.val)) := by
    apply regular_fibre_of_zero_middle (by decide : 0<wY) _ _ f.fc f.F f.eq _ f.slope f.invariant f.quartic.le mid
    have h := (Finset.mem_filter.mp i.property).2.1
    have k : 1≤f.k i.val := by omega
    intro a b small
    exact f.ord i.val a b (small.trans_le k)
  have budget : (∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed)))+
      (∑ i : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J
        (q*p.seed+p.s*(mixed q f.F))))+
      Fintype.card (ExceptionalRows E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e => missed p f e.val))+
      Fintype.card (GradedSlots wY (spatialCap p f-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4)
        d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (spatialCap p f) p.s q (q*p.seed) p.J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F)))+
      Fintype.card (ExceptionalColumns E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e => missed p f e.val)
        (fun e => tailDegree f e.val)) := by
    rw [f.fw]
    exact test
  have cap := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q,drop,qn,qd,loss,seed,capture⟩ := interpolate_hybrid
    (w:=wY) (W:=spatialCap p f) (s:=p.s) (T:=q*p.seed) (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s)
    (by decide) hs hH (Or.inr le_rfl) BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
    f.k (primary p f) (missed p f) (fun r => missed p f r.val) (fun r => primaryTest p f r.val)
    (fun e => missed p f e.val) (fun e => tailPower f e.val) mark f.fc f.F f.eq le_rfl f.irreducible
    f.slope f.invariant f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cap (fun r => regular_order p f rroom r.val r.property) regForm
    (fun r => (Finset.mem_filter.mp r.property).2.2) L (fun e => tailDegree f e.val)
    (fun e => (show tailDegree f e.val≤4 by unfold tailDegree; split_ifs <;> decide).trans room)
    Ln (fun e => by unfold tailPower; split_ifs <;> decide) Lb Lf budget
  have card : Fintype.card R≤2097152 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact ⟨Q,drop,qn,qd,loss.trans (Nat.mul_le_mul_right _ card),seed,capture⟩

/-- One native mixed auxiliary pays the whole retained family when its
actual slot test holds. The numerical quote includes both seed powers. -/
theorem payment_of_native_surplus {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (window : ResidualWindow f) (mid : (f.F.coeff 1).coeff 2=0)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (hs : 1≤p.s) (hseed : 106≤p.seed) (room : 4≤p.J+p.s) (rroom : p.s≤p.base+p.r)
    (p0 : 0<p.base) (budget : ℕ)
    (paidQuote : max ((q*p.seed+p.s*(106*q):ℕ):ℚ)
      (arklibBoundPowQ q (p.J+4*p.s) (q*p.seed+p.s*(106*q)))≤(budget:ℚ))
    (roomBudget : 2097152*(106*q)+budget≤available f-500000000*q-escapeReserve q-denominatorReserve q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (test : NativeSurplus p f d) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  have hH : mixed q f.F≤q*p.seed :=
    window.height.le.trans (by simpa only [Nat.mul_comm 106 q] using Nat.mul_le_mul_left q hseed)
  obtain ⟨Q,E,qn,qd,loss,seed,capture⟩ := model_equation p f mid d red hs hH room rroom test
  have zcap (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤q*p.seed+p.s*(106*q) :=
    (seed j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ window.height.le) _)
  have root (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    obtain ⟨b⟩ := native z hz
    have pd : (P z).natDegree≤wY := b.message ▸ b.D.hPdeg
    have eq : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←b.message,←b.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact b.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [eval_linePow,←b.fitSet,b.fullFits,b.message,b.received]
    exact capture z he (P z) (Az z) pd eq fit (native_load p p0 b)
  have tk : SliceTicket u₀ u₁ q (S\E) P Az budget :=
    SliceTicket.ordinary Q (p.J+4*p.s) (q*p.seed+p.s*(106*q)) qn qd zcap
      (fun z hz => root z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2) paidQuote
  refine ⟨E,1,fun _ => S\E,fun _ => budget,fun _ => Finset.sdiff_subset,?_,fun _ => tk,?_⟩
  · intro z hz
    by_cases en : z∈E
    · exact Finset.mem_union_left _ en
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,en⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul_left 2097152 window.height.le)) _).trans roomBudget

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

end Merged_ZeroMiddleHybridFamily6407

-- merged module ZeroMiddleHybridTickets6407
section Merged_ZeroMiddleHybridTickets6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407NativeLabelAssembly B6407GradedShear
open B6407HybridP64 (arklibBoundPowQ)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev plan13 : Plan := ⟨2129,521,180,5642,857,76544720,0,79,315⟩
abbrev plan16 : Plan := ⟨2304,765,259,5966,0,65485680,55,89,454⟩
abbrev priceBudget (q : ℕ) := 5999999900000000000*q

private theorem quote13 (q : ℕ) (hq : q=1 ∨ q=2) :
    max ((q*plan13.seed+plan13.s*(106*q):ℕ):ℚ)
      (arklibBoundPowQ q (plan13.J+4*plan13.s) (q*plan13.seed+plan13.s*(106*q)))≤priceBudget q := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem quote16 (q : ℕ) (hq : q=1 ∨ q=2) :
    max ((q*plan16.seed+plan16.s*(106*q):ℕ):ℚ)
      (arklibBoundPowQ q (plan16.J+4*plan16.s) (q*plan16.seed+plan16.s*(106*q)))≤priceBudget q := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem room_budget {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(106*q)+priceBudget q≤available f-500000000*q-escapeReserve q-denominatorReserve q := by
  unfold available escapeReserve denominatorReserve
  simp only [priceBudget]
  split_ifs <;> omega

theorem plan13_payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (mid : (f.F.coeff 1).coeff 2=0)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) (test : NativeSurplus plan13 f d) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) :=
  payment_of_native_surplus plan13 f window mid d red (by decide) (by decide) (by decide) (by decide) (by decide)
    (priceBudget q) (quote13 q hq) (room_budget f) S P Az native test

theorem plan16_payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (mid : (f.F.coeff 1).coeff 2=0)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) (test : NativeSurplus plan16 f d) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) :=
  payment_of_native_surplus plan16 f window mid d red (by decide) (by decide) (by decide) (by decide) (by decide)
    (priceBudget q) (quote16 q hq) (room_budget f) S P Az native test

attribute [local irreducible] NativeSurplus


end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

end Merged_ZeroMiddleHybridTickets6407
