import ProximityPrize.SubmissionLower.Peel92
import ProximityPrize.SubmissionLower.Band78A1_ClassIntro
import ProximityPrize.SubmissionLower.Gather80
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false


noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.Helper5
  (helperBank helperReserve helperCutoff helper_rect_nonzero helper_rect_not_two helper_cutoff_fit
   helper_rect_common_caps)
open Koala6978.Band78A1.WideData
  (count bank freeShape reserve copies helperIdx free_checked cutoff cutoff_fit copies_fit
   terminalShape reserve_small introIndices free_ode_guard free_seed_small reserve_pos contentLimit)
open Koala6978.Band78A1.Wide (TerminalPass SurfacePass terminal_failure)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6978.Band2429.ExactRank
open K1 (I K p)
open K1_14 (L Shape Jet Seeds FX jetAt seedHasse atX graphEval)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL poleProduct)
open K1_14_2 (Ambient toJet jetMarkHom OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn Fits mass mass_mono sectionDegree
  sum_union_le ordinateIncl ODECaps CutCover weight dot emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points
  Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P0_10R_1 (seed_projection)
open HelperPrefix (timesShape)
open MainPrefixSource (hasse_at_mark)
open Far6969RescueGeometry (Model Family word OnMark OnSurface contact_at_mark zero_of_contact
  label_injective proper_cut)
open HighCore82258_3 (envelope_caps)
open DifferentialContact (Native)
open PrefixRows (Common Prepared)
open P1_7_4 (ODEGuard Mass massQ massQ_mono dotQ dotQ_mono_mass dotQ_mono_weight dotQ_scale_add
  pairedCap running weightedBill bill_bound bill_bound_with_final final_credit_nonneg
  degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B
  own_caps retained_mass Stripped initial_factors strip irreducible_cut terminal_piece)
open P1_7_4_3 (mix)
open Research6970.Height2313.Lower6960.Prefix6969Rates (curveMarks mem_curveMarks)
open scoped Classical BigOperators
open Koala6978.Band78A1.WideShrink


open Band78A1.C10
open K1_14_3_2 (ProperPair)
open K1_14_2_2_2 (residualBudget)
open P0_10R_1 (section_bound component_height)
abbrev test121 : Shape := ⟨342,475,105,7053⟩
def end121 : Fin 3 → ℕ := ![11,2,128]
def Outer121 (t:Shape) : Prop := 475 ≤ t.B ∧ 105 ≤ t.J ∧ 370 ≤ t.B - t.J ∧ 7053 ≤ t.U

instance (t:Shape) : Decidable (Outer121 t) := by unfold Outer121; infer_instance

def Access121 (Z121 : K → K[X] → Prop) : Prop :=
  ∀ {P : Jet} {U : Finset Jet}, IntroFactors P U →
    ∃ T ⊆ U, (∀j,factorMass T j ≤ end121 j) ∧ ∀f∈U \ T, f.natDegree=0 ∨
       ∃ Q : Jet, ¬f∣Q ∧ RowCaps Q test121 ∧ ∀z W,Z121 z W → jetAt Q z W=0

def Tip121 (t : Shape) (d : Fin 3 → ℕ) (S : Finset (Ideal Ambient)) : Prop :=
  ∃ (A B : Finset (Ideal Ambient)) (d₁ d₂ : Fin 3 → ℕ),
      S=A∪B ∧ (∀j,d₁ j + d₂ j = d j) ∧ (∀j,d₂ j ≤ end121 j) ∧
      Fits A (classMass test121 d₁) ∧ Fits B (terminalMass t d₂)

abbrev test103 : Shape := ⟨253,351,78,4788⟩
def end103 : Fin 3 → ℕ := ![15,3,163]
def Outer103 (t:Shape) : Prop := 351 ≤ t.B ∧ 78 ≤ t.J ∧ 273 ≤ t.B - t.J ∧ 4788 ≤ t.U ∧ Outer121 t

instance (t:Shape) : Decidable (Outer103 t) := by unfold Outer103; infer_instance

def Access120 (Z103 : K → K[X] → Prop) : Prop :=
  ∀ {P : Jet} {U : Finset Jet}, IntroFactors P U →
    ∃ T ⊆ U, (∀j,factorMass T j ≤ end103 j) ∧ ∀f∈U \ T, f.natDegree=0 ∨
       ∃ Q : Jet, ¬f∣Q ∧ RowCaps Q test103 ∧ ∀z W,Z103 z W → jetAt Q z W=0

def Tip103 (t : Shape) (d : Fin 3 → ℕ) (S : Finset (Ideal Ambient)) : Prop :=
  ∃ (A B : Finset (Ideal Ambient)) (d₁ d₂ : Fin 3 → ℕ),
      S=A∪B ∧ (∀j,d₁ j + d₂ j = d j) ∧ (∀j,d₂ j ≤ end103 j) ∧
      Fits A (classMass test103 d₁) ∧ Tip121 t d₂ B

def Access103 (Z103 : K → K[X] → Prop) : Prop := Access120 Z103 ∧ Access121 Z103

def Zmarks103 {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (z : K) (W : K[X]) : Prop :=
  ∃ γ∈R.marks, z = M.label γ ∧ W = R.family.scalar γ

theorem Outer121.caps {t : Shape} (h : Outer121 t) {Q : Jet} (c : RowCaps Q test121) : RowCaps Q t := by
  apply (P1_7_4_1.caps_iff _ _).mpr
  intro j
  refine ((P1_7_4_1.caps_iff _ _).mp c j).trans ?_
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.2

theorem Tip121.weak {t : Shape} {d : Fin 3 → ℕ} {S : Finset (Ideal Ambient)}
    (h : Tip121 t d S) (ext : Outer121 t) : Fits S (terminalMass t d) := by
  obtain ⟨A,B,a,b,rfl,eq,_,ha,hb⟩ := h
  intro k
  refine (sum_union_le (fun I=>sectionDegree I k) A B).trans ((Nat.add_le_add (ha k) (hb k)).trans ?_)
  have grow (j : Fin 3) : introWeight test121 k j ≤ introWeight t k j := by
    rcases ext with ⟨x,y,z,u⟩
    fin_cases k <;> fin_cases j <;> simp [introWeight,test121] <;> omega
  unfold terminalMass
  rw [← Nat.add_assoc]
  apply Nat.add_le_add
  · unfold classMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← eq, Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (grow j)) _
  · have h2 : b 2 ≤ d 2 := (Nat.le_add_left _ _).trans_eq (eq 2)
    have h0 : b 0 ≤ d 0 := (Nat.le_add_left _ _).trans_eq (eq 0)
    fin_cases k
    · exact h0
    · exact h2
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h0
    · exact Nat.mul_le_mul h2 h2

theorem Outer103.caps {t : Shape} (h : Outer103 t) {Q : Jet} (c : RowCaps Q test103) : RowCaps Q t := by
  apply (P1_7_4_1.caps_iff _ _).mpr
  intro j
  refine ((P1_7_4_1.caps_iff _ _).mp c j).trans ?_
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.2.1

theorem Tip103.weak {t : Shape} {d : Fin 3 → ℕ} {S : Finset (Ideal Ambient)}
    (h : Tip103 t d S) (ext : Outer103 t) : Fits S (terminalMass t d) := by
  obtain ⟨A,B,a,b,rfl,eq,_,ha,hb⟩ := h
  have hb:=hb.weak ext.2.2.2.2
  intro k
  refine (sum_union_le (fun I=>sectionDegree I k) A B).trans ((Nat.add_le_add (ha k) (hb k)).trans ?_)
  have grow (j : Fin 3) : introWeight test103 k j ≤ introWeight t k j := by
    rcases ext with ⟨x,y,z,u,_⟩
    fin_cases k <;> fin_cases j <;> simp [introWeight,test103] <;> omega
  unfold terminalMass
  rw [← Nat.add_assoc]
  apply Nat.add_le_add
  · unfold classMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← eq, Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (grow j)) _
  · have h2 : b 2 ≤ d 2 := (Nat.le_add_left _ _).trans_eq (eq 2)
    have h0 : b 0 ≤ d 0 := (Nat.le_add_left _ _).trans_eq (eq 0)
    fin_cases k
    · exact h0
    · exact h2
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h0
    · exact Nat.mul_le_mul h2 h2
end
end Band78A1.Early80
