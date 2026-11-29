import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407
set_option Elab.async false

-- merged module H16TotalProfilePayment6407
section Merged_H16TotalProfilePayment6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407HybridP64 (A linePow arklibBoundPowQ)
open scoped Classical BigOperators
open B6407MixedTotal (regular three regular_capture)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600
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
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primaryDepth f i=2200 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i∉three f := fun hd => by
    have eq := fibre.1.symm.trans (Finset.mem_filter.mp hd).2
    exact (by decide : (2:ℕ)≠3) eq
  exact ⟨fibre.1,fibre.2,by (simp only [primaryDepth,ite_eq_left h,ite_eq_right nt] <;> rfl)⟩

private theorem tests_const {R : Type} [Fintype R] (m : R→ℕ) (s J T : ℕ)
    (h : ∀ i,m i=2200) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 107 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 2200 s 107 J T) := by
  simp only [h,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]

private theorem model_equation {u₀ u₁ : I→K} {q : ℕ}
    (f : Model u₀ u₁ q) (s J T H : ℕ) (hs : 1≤s) (hT : H≤T) (height : mixed q f.F≤H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryDepth f i) s q T))+
      (regular f).card*Fintype.card (B6402RegularSystem.Tests 2200 s 107 J (T+s*H))+
      Fintype.card (TotalSlots wY (weight f-f.WF) (s-1) q (T-mixed q f.F) (J-5)) <
      Fintype.card (TotalSlots wY (weight f) s q T J)+
      ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) (s-1) q (T-H))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
      E.card≤2097152*H ∧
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
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) s 107 J (T+s*H)))+
        Fintype.card (TotalSlots wY (weight f-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-5)) <
      Fintype.card (TotalSlots wY (weight f) s q T J)+
        (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) (s-1) q (T-H))) := by
    have eq := tests_const (fun r : R => primaryDepth f (reg r)) s J (T+s*H) (fun r => (facts r).2.2)
    rw [eq,show Fintype.card R=(regular f).card from Fintype.card_fin _,f.fw]
    exact surplus
  have marks (i : I) (hi : missDepth f i≠0) :
      ∃ r : R,reg r=i ∧ 107=missDepth f i := by
    by_cases hh : i∈regular f
    · obtain ⟨r,hr⟩ := onto i hh
      exact ⟨r,hr,by simp only [missDepth,ite_eq_left hh]⟩
    · exact (hi (by simp only [missDepth,ite_eq_right hh])).elim
  obtain ⟨Q,E,proper,qcap,sc,ec,cap⟩ := regular_capture
    (w:=wY) (W:=weight f) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H) (J:=J)
    (by decide) hs hT BinaryIRSProfile.domain y
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (primaryDepth f) (missDepth f)
    reg (fun _ => 107) marks (regular f) (three f) 2093 107 576 A
    (by decide) (by decide) (fun _ => rfl) (fun _ => rfl) le_rfl f.fc f.F f.eq height f.irreducible f.slope f.invariant f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have r := Finset.card_le_univ (regular f)
  rw [BinaryLargeGap.index_card] at r
  rw [show Fintype.card R=(regular f).card from Fintype.card_fin _] at ec
  have exc : E.card≤2097152*H := ec.trans (Nat.mul_le_mul_right H r)

  have capture (z : K) (P : K[X]) (Az : Finset I) (safe : z∉E) :
      P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
      (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
      A≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := cap z safe P Az
  refine ⟨Q,E,proper,qcap,sc,exc,?_⟩
  intro z P Az safe
  exact capture z P Az safe

/-- Native interpolation and capture with the ordinary total-degree cap. -/
theorem capturing_equation {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (surplus : Surplus f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤7574 ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤78095753*q+392*(106*q)) ∧
      E.card≤2097152*(106*q) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        A≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  let H := mixed q f.F
  let T := 78095753*q
  have ht : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  obtain ⟨Q,E,n,d,sc,loss,cap⟩ := model_equation f 392 6006 T H (by decide) ht le_rfl surplus
  refine ⟨Q,E,n,d,?_,loss.trans (Nat.mul_le_mul_left _ height),cap⟩
  intro j a
  exact (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 392 height) T)

end ProximityPrize.SubmissionBinaryLower.B6407H16Total

end Merged_H16TotalProfilePayment6407

-- merged module H16TotalFamily6407
section Merged_H16TotalFamily6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407HybridP64 (A linePow arklibBoundPowQ)
open scoped Classical BigOperators
open B6407MixedTotal (regular three)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem price {q : ℕ} (hq : q=1 ∨ q=2) :
    max ((78095753*q+392*(106*q):ℕ):ℚ)
      (arklibBoundPowQ q 7574 (78095753*q+392*(106*q)))≤((5999999900000000000*q:ℕ):ℚ) := by
  rcases hq with rfl|rfl <;> decide +kernel

/-- A positive mixed total-degree dimension margin pays the entire
retained-label family using the native contact and regular-miss equations. -/
theorem payment_of_surplus_with_budget {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (capBudget : ℕ) (room : 2097152*(106*q)+5999999900000000000*q≤capBudget)
    (surplus : Surplus f) : FamilyPayment u₀ u₁ q S P Az capBudget := by
  classical
  obtain ⟨Q,E,proper,qcap,upper,exc,cap⟩ := capturing_equation hq f height surplus
  let cost := 5999999900000000000*q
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
    have forced : three f⊆Az z := by
      intro i hi
      rw [←d.fitSet]
      apply d.forcedFits i
      rw [d.orders]
      exact (Finset.mem_filter.mp hi).2
    exact cap z (P z) (Az z) (Finset.mem_sdiff.mp hz).2 pd root fit many forced
  have ticket : SliceTicket u₀ u₁ q (S\E) P Az cost :=
    SliceTicket.ordinary Q 7574 (78095753*q+392*(106*q)) proper qcap upper roots (price hq)
  refine ⟨E,1,fun _ => S\E,fun _ => cost,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases zz : z∈E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right exc _).trans room

private theorem paid_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(106*q)+5999999900000000000*q≤
      available f-500000000*q-escapeReserve q-2000000000*q := by
  unfold available escapeReserve
  split_ifs <;> omega

theorem payment_with_denominator_reserve {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (surplus : Surplus f) : FamilyPayment u₀ u₁ q S P Az
      (available f-500000000*q-escapeReserve q-2000000000*q) :=
  payment_of_surplus_with_budget hq f height S P Az native _ (paid_room f) surplus


end ProximityPrize.SubmissionBinaryLower.B6407H16Total

end Merged_H16TotalFamily6407
