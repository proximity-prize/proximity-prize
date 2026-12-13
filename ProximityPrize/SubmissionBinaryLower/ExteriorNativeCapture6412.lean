import ProximityPrize.SubmissionBinaryLower.ExteriorPricedCapture6411
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.ExteriorBreaker6419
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
open B6419ExteriorBreaker
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def spatialCap12 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) : ℕ :=
  2*(p.base*1480023+(∑ i,missed p f i)+(p.b+p.boost)*(three f).card)-1


def NativeExteriorSurplus641112 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (d : K[X][X]) (rho : K[X]) : Prop :=
  let S := p.s
  let J := p.J
  let T := q*p.seed
  let H := mixed q f.F
  let W := spatialCap12 p f+1840*rho.natDegree
  let R := ↥(regularSites f)
  let E := ↥(exceptionalSites f)
  (∑ i,Fintype.card (Seeds (primary p f i) S q T))+
    (∑ i : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) S (missed p f i.val) J (T+S*H)))+
    Fintype.card (ExceptionalRows E S (J+S) T H (fun e => missed p f e.val))+
    Fintype.card (ExteriorTests 920 J S (T+S*H) rho.natDegree)+
    Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
    Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (S-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E S (J+S) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val))

def NativeExteriorFactor641112 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (d : K[X][X]) (rho : K[X]) : Prop :=
  ∀ u : Global K wY (spatialCap12 p f+1840*rho.natDegree) p.s q (q*p.seed),
    (changedOrdinate (shearRatio d) (source q (q*p.seed) u)).natDegree≤p.J →
    exteriorTests6411 f.F rho 920 p.J (q*p.seed+p.s*mixed q f.F) u=0 →
    spatialEmbed6411 (rho^1840) ∣ resultant f.F (source q (q*p.seed) u) 1 p.s

def NativeExteriorSurplus6419 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (d : K[X][X]) (rho : K[X]) : Prop :=
  let S := p.s
  let J := p.J
  let T := q*p.seed
  let H := mixed q f.F
  let W := spatialCap12 p f+3190*rho.natDegree
  let R := ↥(regularSites f)
  let E := ↥(exceptionalSites f)
  (∑ i,Fintype.card (Seeds (primary p f i) S q T))+
    (∑ i : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) S (missed p f i.val) J (T+S*H)))+
    Fintype.card (ExceptionalRows E S (J+S) T H (fun e => missed p f e.val))+
    Fintype.card (ExteriorTests2 1595 J S (T+S*H) rho.natDegree)+
    Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
    Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (S-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E S (J+S) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val))

def NativeExteriorFactor6419 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (d : K[X][X]) (rho : K[X]) : Prop :=
  ∀ u : Global K wY (spatialCap12 p f+3190*rho.natDegree) p.s q (q*p.seed),
    (changedOrdinate (shearRatio d) (source q (q*p.seed) u)).natDegree≤p.J →
    exteriorTests2 f.F rho 1595 p.J (q*p.seed+p.s*mixed q f.F) u=0 →
    spatialEmbed6411 (rho^3190) ∣ resultant f.F (source q (q*p.seed) u) 1 p.s

private theorem ext_tail_at6411 {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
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

private theorem ext_tests_zero_b6411 (m s J cap : ℕ) :
    Fintype.card (B6402RegularSystem.Tests m s 0 J cap)=0 := by
  simp [B6402RegularSystem.Tests,B6402RegularSystem.Slice]

private theorem ext_regular_sum_r06411 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (hr : p.r=0)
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
        rw [hm,ext_tests_zero_b6411]
      · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩)).elim

theorem model_exterior_capture_r0641112 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (hr : p.r=0) (f : Model u₀ u₁ q)
    (mid : (f.F.coeff 1).coeff 2=0) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (hs : 1≤p.s) (hH : mixed q f.F≤q*p.seed) (room : 4≤p.J+p.s) (wf : wY-1≤f.WF)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i : I,rho.eval (BinaryIRSProfile.domain i)≠0)
    (jetFactor : NativeExteriorFactor641112 p f d rho) (test : NativeExteriorSurplus641112 p f d rho) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤p.J+4*p.s ∧
      E.card≤2097152*(mixed q f.F) ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤q*p.seed+p.s*(mixed q f.F)) ∧
      weightedSupportDegree Q wY+2*p.b*(regular f).card ≤ spatialCap12 p f+p.s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primary p f i) (f.k i) p.s≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.b else 0)) ∧
      ∀ z∉E,∀ (P : K[X]) (fits : Finset I),P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        IsCoprime rho (((evalZContact f.F z).coeff 1).eval P) →
        spatialCap12 p f<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let R := ↥(regular f)
  let E := ↥(exceptionalSites f)
  let reg : R→I := Subtype.val
  let ex : E→I := Subtype.val
  choose L Ln Lb Lf using fun e : E => ext_tail_at6411 f le_rfl mid e.val e.property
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
      Fintype.card (ExteriorTests 920 p.J p.s (q*p.seed+p.s*(mixed q f.F)) rho.natDegree)+
      Fintype.card (GradedSlots wY (spatialCap12 p f+1840*rho.natDegree-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4)
        d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (spatialCap12 p f+1840*rho.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F)))+
      Fintype.card (ExceptionalColumns E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e => missed p f e.val)
        (fun e => tailDegree f e.val)) := by
    rw [ext_regular_sum_r06411 p hr f (q*p.seed) (mixed q f.F),f.fw]
    exact test
  have cap := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q,drop,qn,qd,loss,seed,wt,ord,capture⟩ := interpolate_cleared_exterior6411
    (w:=wY) (W:=spatialCap12 p f+1840*rho.natDegree) (WF:=f.WF) (s:=p.s) (T:=q*p.seed) (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s)
    (by decide) hs hH (Or.inr le_rfl) BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
    (regular f) p.b f.k (primary p f) (missed p f) (fun _ => p.b) (fun e => missed p f e.val)
    (fun e => tailPower f e.val) cover mark f.fc f.F f.eq le_rfl f.irreducible
    f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) d red.1 red.2.1 cap
    (fun r => (Finset.mem_filter.mp r.property).2.1) (fun r => (Finset.mem_filter.mp r.property).2.2)
    L (fun e => tailDegree f e.val)
    (fun e => (show tailDegree f e.val≤4 by unfold tailDegree; split_ifs <;> decide).trans room)
    Ln (fun e => by unfold tailPower; split_ifs <;> decide) Lb Lf rho pn away 920 (spatialCap12 p f) rfl jetFactor budget
  have card : Fintype.card R≤2097152 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact ⟨Q,drop,qn,qd,loss.trans (Nat.mul_le_mul_right _ card),seed,wt,ord,capture⟩

theorem model_exterior_capture_r06419 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (hr : p.r=0) (f : Model u₀ u₁ q)
    (mid : (f.F.coeff 1).coeff 2=0) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (hs : 1≤p.s) (hH : mixed q f.F≤q*p.seed) (room : 4≤p.J+p.s) (wf : wY-1≤f.WF)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i : I,rho.eval (BinaryIRSProfile.domain i)≠0)
    (jetFactor : NativeExteriorFactor6419 p f d rho) (test : NativeExteriorSurplus6419 p f d rho) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤p.J+4*p.s ∧
      E.card≤2097152*(mixed q f.F) ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤q*p.seed+p.s*(mixed q f.F)) ∧
      weightedSupportDegree Q wY+2*p.b*(regular f).card ≤ spatialCap12 p f+p.s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primary p f i) (f.k i) p.s≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.b else 0)) ∧
      ∀ z∉E,∀ (P : K[X]) (fits : Finset I),P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        IsCoprime rho (((evalZContact f.F z).coeff 1).eval P) →
        spatialCap12 p f<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let R := ↥(regular f)
  let E := ↥(exceptionalSites f)
  let reg : R→I := Subtype.val
  let ex : E→I := Subtype.val
  choose L Ln Lb Lf using fun e : E => ext_tail_at6411 f le_rfl mid e.val e.property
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
      Fintype.card (ExteriorTests2 1595 p.J p.s (q*p.seed+p.s*(mixed q f.F)) rho.natDegree)+
      Fintype.card (GradedSlots wY (spatialCap12 p f+3190*rho.natDegree-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4)
        d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (spatialCap12 p f+3190*rho.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F)))+
      Fintype.card (ExceptionalColumns E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e => missed p f e.val)
        (fun e => tailDegree f e.val)) := by
    rw [ext_regular_sum_r06411 p hr f (q*p.seed) (mixed q f.F),f.fw]
    exact test
  have cap := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q,drop,qn,qd,loss,seed,wt,ord,capture⟩ := interpolate_cleared_exterior6419
    (w:=wY) (W:=spatialCap12 p f+3190*rho.natDegree) (WF:=f.WF) (s:=p.s) (T:=q*p.seed) (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s)
    (by decide) hs hH (Or.inr le_rfl) BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
    (regular f) p.b f.k (primary p f) (missed p f) (fun _ => p.b) (fun e => missed p f e.val)
    (fun e => tailPower f e.val) cover mark f.fc f.F f.eq le_rfl f.irreducible
    f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) d red.1 red.2.1 cap
    (fun r => (Finset.mem_filter.mp r.property).2.1) (fun r => (Finset.mem_filter.mp r.property).2.2)
    L (fun e => tailDegree f e.val)
    (fun e => (show tailDegree f e.val≤4 by unfold tailDegree; split_ifs <;> decide).trans room)
    Ln (fun e => by unfold tailPower; split_ifs <;> decide) Lb Lf rho pn away 1595 (spatialCap12 p f) rfl jetFactor budget
  have card : Fintype.card R≤2097152 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact ⟨Q,drop,qn,qd,loss.trans (Nat.mul_le_mul_right _ card),seed,wt,ord,capture⟩


end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
