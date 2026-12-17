import ProximityPrize.SubmissionLower.Tip103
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
def Breaks (later : Fin 25 → Jet) (i : Fin 25) (g : Jet) : Prop :=
  ∃ j a, a ≤ reserve i ∧ ¬ g ∣ seedHasse j a (later i)

def Through (later : Fin 25 → Jet) (D : Finset Jet) (i : Fin 25) (I : Ideal Ambient) : Prop :=
  ∃ f ∈ D, toJet f ∈ I ∧ Breaks later i f

def tracedMass : List ClassCover → Fin 3 → ℕ
  | [] => fun _=>0
  | (_,d)::cs => fun j=>d j + tracedMass cs j

theorem tracedMass_eq {t:Shape} {is:List (Fin 25)} {total} {cs} (hs:Split t is total cs) :
    tracedMass cs = total := by
  induction hs with
  | nil d S g f => funext j; simp [tracedMass]
  | cons i is tot d r S cs eq cap geom fit tail ih =>
    funext j
    rw [tracedMass,ih]
    exact eq j

def Traces (prof:Profile) (later : Fin 25 → Jet) (D : Finset Jet) :
    List (Fin 25) → List ClassCover → Prop
  | [], cs => ∀ S d, cs=[(S,d)] → Tip103 (prof.movingShape 0) d S
  | i :: is, (S,d) :: cs => (∀ I ∈ S, Through later D i I) ∧
      (∀ k, mass S k + Peel92.coupon (reserve i+1) d (tracedMass cs) k ≤ classMass (freeShape i) d k) ∧
      Traces prof later D is cs
  | _::_, [] => False

theorem trace_mono {prof:Profile} {later : Fin 25 → Jet} {D E : Finset Jet} (sub : D ⊆ E) :
    ∀ is cs, Traces prof later D is cs → Traces prof later E is cs := by
  intro is
  induction is with
  | nil => exact fun _ h => h
  | cons i is ih =>
    intro cs hh
    cases cs with
    | nil => exact False.elim hh
    | cons c cs =>
      rcases c with ⟨S,d⟩
      refine ⟨?_,hh.2.1,ih cs hh.2.2⟩
      intro I hi
      obtain ⟨f,h,a,b⟩ := hh.1 I hi
      exact ⟨f,sub h,a,b⟩

theorem traced_cover {P Q : Jet} (hp : ProperPair P Q) {s t : Shape}
    (hs : s.J ≤ s.B) (ht : t.J ≤ t.B) (hP : RowCaps P s) (hQ : RowCaps Q t) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧ (∀ I ∈ S, toJet P ∈ I ∧ toJet Q ∈ I) ∧ Fits S (residualBudget s t) ∧
      ∀ z R, jetAt P z R = 0 → jetAt Q z R = 0 → ∃ I ∈ S, OnJet I z R := by
  obtain ⟨S, hS, hcover⟩ := K1_14_2_2_2_3.proof _ _ hp
  obtain ⟨hfinite, hfits⟩ := section_bound _ _ hp s t hs ht hP hQ S hS
  refine ⟨S, ?_, fun I m => (hS I m).2.2, hfits, hcover⟩
  intro I hI
  obtain ⟨hprime, hdim, hrow, hcut⟩ := hS I hI
  exact ⟨hprime, hdim, component_height hp hprime hdim hrow hcut, hfinite I hI⟩
theorem trace_collect (W : Ideal Ambient → Prop) {α : Type*} (D : Finset α)
    (budget : α → Fin 4 → ℕ) (T : α → K → (Polynomial K) → Prop)
    (h : ∀ d ∈ D, ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧ Fits S (budget d) ∧ (∀ I ∈ S, W I) ∧
      ∀ z R, T d z R → ∃ I ∈ S, OnJet I z R) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧ Fits S (fun k => ∑ d ∈ D, budget d k) ∧ (∀ I ∈ S, W I) ∧
      ∀ d ∈ D, ∀ z R, T d z R → ∃ I ∈ S, OnJet I z R := by
  classical
  let C (d : α) := if hd : d ∈ D then Classical.choose (h d hd) else ∅
  have hC (d : α) (hd : d ∈ D) :
      SectionGeometry (C d) ∧ Fits (C d) (budget d) ∧ (∀ I ∈ C d, W I) ∧
      ∀ z R, T d z R → ∃ I ∈ C d, OnJet I z R := by
    simpa only [C, dite_eq_left hd] using Classical.choose_spec (h d hd)
  refine ⟨D.biUnion C, ?_, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨d, hd, hi⟩ := Finset.mem_biUnion.mp hI
    exact (hC d hd).1 I hi
  · intro k
    exact (K1_14_2_2.sum_biUnion_le D C (fun I => sectionDegree I k)).trans
      (Finset.sum_le_sum fun d hd => (hC d hd).2.1 k)
  · intro I hI
    obtain ⟨d, hd, hi⟩ := Finset.mem_biUnion.mp hI
    exact (hC d hd).2.2.1 I hi
  · intro d hd z R hr
    obtain ⟨I, hI, hone⟩ := (hC d hd).2.2.2 z R hr
    exact ⟨I, Finset.mem_biUnion.mpr ⟨d, hd, hI⟩, hone⟩

open K1_14 (Equation atMark)
open K1_14_2_2_2_1 (divisor_caps jetDegree_C seedDegree_C)
open K1_14_3_2_1 (ordinary_factor)
open P1_7_4_1 (factorDegree_dvd ordinary_component_cover caps_iff)
open K1_14_3_2 (ordinarySeedDegree)

/-- An actual pair of defining equations survives on every introduced component.
Ordinary components at the terminal class instead use the last retention cap. -/
def Lift88 (prof : Profile) (I : Ideal Ambient) : Prop :=
  (∃ P Q : Jet, ProperPair P Q ∧ toJet P ∈ I ∧ toJet Q ∈ I ∧
   RowCaps P (freeShape 0) ∧
   (RowCaps Q (prof.movingShape 0) ∨ ∃ i∈introIndices, RowCaps Q (freeShape i))) ∨
  (∀ k, sectionDegree I k ≤ ordinaryBudget (retainCap 18 2) (retainCap 18 0) k)

theorem trace_terminal88 (prof:Profile) {P Q : Jet} {t : Shape} {D : Finset Jet}
    (hD : IntroFactors P D) (hnc : NoMovingCommon P Q)
    (hQc : RowCaps Q t) (hJB : t.J ≤ t.B) (hB : t.B < p) (hQ : Q ≠ 0)
    (pn:P ≠ 0) (pc:RowCaps P (freeShape 0)) (tm:t = prof.movingShape 0)
    (last:∀ j, factorMass D j ≤ retainCap 18 j)
    (f : Jet) (hf : f ∈ D) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      Fits S (fun k => factorTariff t k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k) ∧
      (∀ I ∈ S, Lift88 prof I) ∧
      ∀ z R, (jetAt f z R = 0 ∧ jetAt Q z R = 0) → ∃ I ∈ S, OnJet I z R := by
  obtain ⟨hi, hPf, _, hs, hfix⟩ := hD.factors f hf
  by_cases hd : f ∣ Q
  · have hv : f.natDegree = 0 := by
      by_contra h
      exact hfix (hnc f hi hPf hd (Nat.pos_of_ne_zero h))
    obtain ⟨hc, hirr, hpos⟩ := ordinary_factor hi hv hs
    have hdegrees : factorDegree f 0 = (f.coeff 0).natDegree ∧
        factorDegree f 2 = ordinarySeedDegree (f.coeff 0) :=
      ⟨(congrArg K1_14_2_2_2_1.jetDegree hc).symm.trans (jetDegree_C _),
       (congrArg K1_14_2_2_2_1.seedDegree hc).symm.trans (seedDegree_C _)⟩
    have hsmall : (f.coeff 0).natDegree < p := by
      rw [← hdegrees.1]
      exact ((factorDegree_dvd hQ hd 0).trans ((caps_iff _ _).mp hQc 0)).trans_lt hB
    obtain ⟨S, hG, hF, hC⟩ := ordinary_component_cover _ hirr hpos hsmall
    refine ⟨S, hG, fun k => (hF k).trans ?_, ?_, fun z R h => hC z R ?_⟩
    · rw [hdegrees.1, hdegrees.2]
      exact Nat.le_add_left _ _
    · intro I m
      right
      rw [← hdegrees.1, ← hdegrees.2] at hF
      have b (j:Fin 3) : factorDegree f j ≤ retainCap 18 j :=
        (Finset.single_le_sum (f:=fun f=>factorDegree f j) (fun _ _=>Nat.zero_le _) hf).trans (last j)
      intro k
      refine (length_le_mass m k).trans ((hF k).trans ?_)
      fin_cases k
      · exact b 0
      · exact b 2
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (b 2)) (b 0)
      · exact Nat.mul_le_mul (b 2) (b 2)
    · have hz := h.1
      rw [← hc] at hz
      simpa [jetAt, atMark] using hz
  · obtain ⟨S, hG, thru, hF, hC⟩ :=
      traced_cover (irreducible_cut hi hd) (own_J_le_B hi.ne_zero) hJB (own_caps f) hQc
    refine ⟨S, hG, fun k => (hF k).trans ?_, fun I m => Or.inl
      ⟨f,Q,irreducible_cut hi hd,(thru I m).1,(thru I m).2,divisor_caps pn pc hPf,
        Or.inl (tm ▸ hQc)⟩, fun z R h => hC z R h.1 h.2⟩
    rw [residual_tariff f t hJB]
    exact Nat.le_add_right _ _


theorem trace_small103 (prof:Profile) {P:Jet} {D:Finset Jet} {Z103:K→K[X]→Prop}
    (hD:IntroFactors P D) (pn:P≠0) (pc:RowCaps P (freeShape 0))
    (ext:Outer103 (prof.movingShape 0))
    (last:∀ j, factorMass D j ≤ retainCap 18 j)
    (f:Jet) (hf:f∈D)
    (access : f.natDegree=0 ∨ ∃Q:Jet, ¬f∣Q ∧ RowCaps Q test103 ∧ ∀z W,Z103 z W → jetAt Q z W = 0) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      Fits S (fun k => factorTariff test103 k f) ∧
      (∀ I ∈ S, Lift88 prof I) ∧
      ∀ z R, (jetAt f z R = 0 ∧ Z103 z R) → ∃ I ∈ S, OnJet I z R := by
  obtain ⟨hi,hPf,_,hs,_⟩:=hD.factors f hf
  have b (j:Fin 3) : factorDegree f j ≤ retainCap 18 j :=
    (Finset.single_le_sum (f:=fun f=>factorDegree f j) (fun _ _=>Nat.zero_le _) hf).trans (last j)
  rcases access with hv | ⟨Q,hd,hQc,contact⟩
  · obtain ⟨hc, hirr, hpos⟩ := ordinary_factor hi hv hs
    have hdegrees : factorDegree f 0 = (f.coeff 0).natDegree ∧
        factorDegree f 2 = ordinarySeedDegree (f.coeff 0) :=
      ⟨(congrArg K1_14_2_2_2_1.jetDegree hc).symm.trans (jetDegree_C _),
       (congrArg K1_14_2_2_2_1.seedDegree hc).symm.trans (seedDegree_C _)⟩
    have hsmall : (f.coeff 0).natDegree < p := by
      rw [← hdegrees.1]
      exact (b 0).trans_lt (by decide)
    obtain ⟨S, hG, hF, hC⟩ := ordinary_component_cover _ hirr hpos hsmall
    rw [← hdegrees.1, ← hdegrees.2] at hF
    refine ⟨S,hG,fun k => (hF k).trans ?_, ?_,fun z R h => hC z R ?_⟩
    · have l : factorDegree f 2 ≤ 2394 := (b 2).trans (by decide)
      fin_cases k <;> simp only [factorTariff, Fin.sum_univ_three]
      · change factorDegree f 0 ≤ 78*factorDegree f 0+273*factorDegree f 1+0*factorDegree f 2
        omega
      · change factorDegree f 2 ≤ 0*factorDegree f 0+4788*factorDegree f 1+78*factorDegree f 2
        omega
      · change 2*factorDegree f 2*factorDegree f 0 ≤ 4788*factorDegree f 0+0*factorDegree f 1+351*factorDegree f 2
        exact le_trans (Nat.mul_le_mul_right _ (by omega:2*factorDegree f 2≤4788))
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      · change factorDegree f 2*factorDegree f 2 ≤ 0*factorDegree f 0+0*factorDegree f 1+4788*factorDegree f 2
        exact (Nat.mul_le_mul_right _ (by omega :factorDegree f 2 ≤4788)).trans (Nat.le_add_left _ _)
    · intro I m
      right
      intro k
      refine (length_le_mass m k).trans ((hF k).trans ?_)
      fin_cases k
      · exact b 0
      · exact b 2
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (b 2)) (b 0)
      · exact Nat.mul_le_mul (b 2) (b 2)
    · have hz := h.1
      rw [← hc] at hz
      simpa [jetAt, atMark] using hz
  · obtain ⟨S, hG, thru, hF, hC⟩ :=
      traced_cover (irreducible_cut hi hd) (own_J_le_B hi.ne_zero)
        (by decide:test103.J≤test103.B) (own_caps f) hQc
    refine ⟨S, hG, ?_, fun I m => Or.inl
      ⟨f,Q,irreducible_cut hi hd,(thru I m).1,(thru I m).2,divisor_caps pn pc hPf,
        Or.inl (ext.caps hQc)⟩, fun z R h => hC z R h.1 (contact _ _ h.2)⟩
    intro k
    exact (hF k).trans_eq (residual_tariff f test103 (by decide) k)

theorem trace_small121 (prof:Profile) {P:Jet} {D:Finset Jet} {Z121:K→K[X]→Prop}
    (hD:IntroFactors P D) (pn:P≠0) (pc:RowCaps P (freeShape 0))
    (ext:Outer121 (prof.movingShape 0))
    (last:∀ j, factorMass D j ≤ retainCap 18 j)
    (f:Jet) (hf:f∈D)
    (access : f.natDegree=0 ∨ ∃Q:Jet, ¬f∣Q ∧ RowCaps Q test121 ∧ ∀z W,Z121 z W → jetAt Q z W = 0) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      Fits S (fun k => factorTariff test121 k f) ∧
      (∀ I ∈ S, Lift88 prof I) ∧
      ∀ z R, (jetAt f z R = 0 ∧ Z121 z R) → ∃ I ∈ S, OnJet I z R := by
  obtain ⟨hi,hPf,_,hs,_⟩:=hD.factors f hf
  have b (j:Fin 3) : factorDegree f j ≤ retainCap 18 j :=
    (Finset.single_le_sum (f:=fun f=>factorDegree f j) (fun _ _=>Nat.zero_le _) hf).trans (last j)
  rcases access with hv | ⟨Q,hd,hQc,contact⟩
  · obtain ⟨hc, hirr, hpos⟩ := ordinary_factor hi hv hs
    have hdegrees : factorDegree f 0 = (f.coeff 0).natDegree ∧
        factorDegree f 2 = ordinarySeedDegree (f.coeff 0) :=
      ⟨(congrArg K1_14_2_2_2_1.jetDegree hc).symm.trans (jetDegree_C _),
       (congrArg K1_14_2_2_2_1.seedDegree hc).symm.trans (seedDegree_C _)⟩
    have hsmall : (f.coeff 0).natDegree < p := by
      rw [← hdegrees.1]
      exact (b 0).trans_lt (by decide)
    obtain ⟨S, hG, hF, hC⟩ := ordinary_component_cover _ hirr hpos hsmall
    rw [← hdegrees.1, ← hdegrees.2] at hF
    refine ⟨S,hG,fun k => (hF k).trans ?_, ?_,fun z R h => hC z R ?_⟩
    · have l : factorDegree f 2 ≤ 3526 := (b 2).trans (by decide)
      fin_cases k <;> simp only [factorTariff, Fin.sum_univ_three]
      · change factorDegree f 0 ≤ 105*factorDegree f 0+370*factorDegree f 1+0*factorDegree f 2
        omega
      · change factorDegree f 2 ≤ 0*factorDegree f 0+7053*factorDegree f 1+105*factorDegree f 2
        omega
      · change 2*factorDegree f 2*factorDegree f 0 ≤ 7053*factorDegree f 0+0*factorDegree f 1+475*factorDegree f 2
        exact le_trans (Nat.mul_le_mul_right _ (by omega:2*factorDegree f 2≤7053))
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      · change factorDegree f 2*factorDegree f 2 ≤ 0*factorDegree f 0+0*factorDegree f 1+7053*factorDegree f 2
        exact (Nat.mul_le_mul_right _ (by omega :factorDegree f 2 ≤7053)).trans (Nat.le_add_left _ _)
    · intro I m
      right
      intro k
      refine (length_le_mass m k).trans ((hF k).trans ?_)
      fin_cases k
      · exact b 0
      · exact b 2
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (b 2)) (b 0)
      · exact Nat.mul_le_mul (b 2) (b 2)
    · have hz := h.1
      rw [← hc] at hz
      simpa [jetAt, atMark] using hz
  · obtain ⟨S, hG, thru, hF, hC⟩ :=
      traced_cover (irreducible_cut hi hd) (own_J_le_B hi.ne_zero)
        (by decide:test121.J≤test121.B) (own_caps f) hQc
    refine ⟨S, hG, ?_, fun I m => Or.inl
      ⟨f,Q,irreducible_cut hi hd,(thru I m).1,(thru I m).2,divisor_caps pn pc hPf,
        Or.inl (ext.caps hQc)⟩, fun z R h => hC z R h.1 (contact _ _ h.2)⟩
    intro k
    exact (hF k).trans_eq (residual_tariff f test121 (by decide) k)

theorem intro_traced (prof : Profile)
    (Z103:K→K[X]→Prop) (ac:Access103 Z103) (ext:Outer103 (prof.movingShape 0))
    (hmov0 : ODEGuard (prof.movingShape 0).B (prof.movingShape 0).J)
    {P Q : Jet} (hQ : Q ≠ 0) (hnc : NoMovingCommon P Q)
    (hQc : RowCaps Q (prof.movingShape 0)) (later : Fin 25 → Jet)
    (rows : ∀ i, later i ≠ 0 ∧ RowCaps (later i) (freeShape i))
    (pn:P ≠ 0) (pc:RowCaps P (freeShape 0)) :
    ∀ (is : List (Fin 25)), (∀ i∈is, i∈introIndices) →
    ∀ (D : Finset Jet) (cap : Fin 3 → ℕ), IntroFactors P D → (∀ j, factorMass D j ≤ cap j) →
    (18 ∈ is ∨ ∀ j, cap j ≤ retainCap 18 j) →
    ∃ cs : List ClassCover, Split (prof.movingShape 0) is (fun j => factorMass D j) cs ∧ Traces prof later D is cs ∧
      (∀ I ∈ unionAll cs, Lift88 prof I) ∧
      (∀ k old, mass (unionAll cs) k ≤ prof.introAccount k is cap old + weightedDegree old D) ∧
      ∀ z R, Z103 z R → (∀ i ∈ is, ∀ j a, a ≤ reserve i →
        jetAt (seedHasse j a (later i)) z R = 0) →
        jetAt Q z R = 0 → (∃ f ∈ D, jetAt f z R = 0) → ∃ I ∈ unionAll cs, OnJet I z R := by
  classical
  intro is
  induction is with
  | nil =>
    intro incl D cap hD hcap last
    let t := prof.movingShape 0
    have gt := hmov0
    obtain ⟨E,es,ec,avoid⟩:=ac.1 hD
    obtain ⟨T,te,tc,avoid2⟩:=ac.2 (hD.mono es)
    have ts:=te.trans es
    have hlast (j:Fin 3) := (hcap j).trans ((last.resolve_left (by simp)) j)
    obtain ⟨A,ga,fa,la,ca⟩ := trace_collect (Lift88 prof) (D\E)
      (fun f k => factorTariff test103 k f) (fun f z W => jetAt f z W = 0 ∧ Z103 z W)
      (fun f hf=>trace_small103 prof hD pn pc ext hlast f (mem_sdiff.mp hf).1 (avoid f hf))
    obtain ⟨E2,ge2,fe2,le2,ce2⟩ := trace_collect (Lift88 prof) (E\T)
      (fun f k => factorTariff test121 k f) (fun f z W => jetAt f z W = 0 ∧ Z103 z W)
      (fun f hf=>trace_small121 prof hD pn pc ext.2.2.2.2 hlast f (es (mem_sdiff.mp hf).1) (avoid2 f hf))
    obtain ⟨B,gb,fb,lb,cb⟩ := trace_collect (Lift88 prof) T
      (fun f k => factorTariff t k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k)
      (fun f z R => jetAt f z R = 0 ∧ jetAt Q z R = 0)
      (trace_terminal88 prof (hD.mono ts) hnc hQc gt.jb gt.small hQ pn pc rfl
        (fun j => (factorMass_mono ts j).trans (hlast j)))
    let S:=A ∪ (E2 ∪ B)
    have tip:Tip103 t (factorMass D) S := by
      refine ⟨A,E2 ∪ B,factorMass (D\E),factorMass E,rfl,?_,ec,?_,?_⟩
      · intro j
        exact Finset.sum_sdiff es
      · intro k
        exact (fa k).trans_eq (tariff_sum test103 k (D\E))
      refine ⟨E2,B,factorMass (E\T),factorMass T,rfl,?_,tc,?_,?_⟩
      · intro j
        exact Finset.sum_sdiff te
      · intro k
        exact (fe2 k).trans_eq (tariff_sum test121 k (E\T))
      · intro k
        refine (fb k).trans ?_
        simp only [Finset.sum_add_distrib]
        exact Nat.add_le_add (tariff_sum t k T).le
          (ordinary_charge T (fun j => factorMass T j) (fun _ => le_rfl) k)
    have hU : unionAll [(S, fun j => factorMass D j)] = S := by simp [unionAll]
    have hG : SectionGeometry S := by
      intro I mem
      exact (mem_union.mp mem).elim (ga I) (fun v=>(mem_union.mp v).elim (ge2 I) (gb I))
    refine ⟨[(S, fun j => factorMass D j)], Split.nil _ S hG (tip.weak ext), ?_, ?_, ?_, ?_⟩
    · rw [Traces]
      intro S' d' eq
      cases eq
      exact tip
    · rw [hU]
      intro I mem
      exact (mem_union.mp mem).elim (la I) (fun v=>(mem_union.mp v).elim (le2 I) (lb I))
    · intro k old
      rw [hU]
      have hstep := tariff_step (Finset.empty_subset D) cap old t k hcap
      simp only [Finset.sdiff_empty, weightedDegree, factorMass, Finset.sum_empty,
        mul_zero, Finset.sum_const_zero, Nat.add_zero] at hstep
      have hsum : ordinaryBudget (factorMass D 2) (factorMass D 0) k ≤ ordinaryBudget (cap 2) (cap 0) k := by
        fin_cases k
        · exact hcap 0
        · exact hcap 2
        · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hcap 2)) (hcap 0)
        · exact Nat.mul_le_mul (hcap 2) (hcap 2)
      calc
        _ ≤ terminalMass t (factorMass D) k := tip.weak ext k
        _ ≤ (weightedDegree old D + introJump cap old t k) +
            ordinaryBudget (cap 2) (cap 0) k := by
          exact Nat.add_le_add ((tariff_sum t k D).symm.trans_le hstep) hsum
        _ = _ := by
          simp only [Profile.introAccount]
          ac_rfl
    · intro z R zmark _ hq ⟨f, hf, hz⟩
      rw [hU]
      by_cases u : f ∈ E
      · by_cases h : f ∈ T
        · obtain ⟨I,m,c⟩:=cb f h z R ⟨hz,hq⟩
          exact ⟨I,mem_union_right A (mem_union_right E2 m),c⟩
        · obtain ⟨I,m,c⟩:=ce2 f (mem_sdiff.mpr ⟨u,h⟩) z R ⟨hz,zmark⟩
          exact ⟨I,mem_union_right A (mem_union_left B m),c⟩
      · obtain ⟨I,m,c⟩:=ca f (mem_sdiff.mpr ⟨hf,u⟩) z R ⟨hz,zmark⟩
        exact ⟨I,mem_union_left (E2 ∪ B) m,c⟩
  | cons i is ih =>
    intro incl D cap hD hcap last
    let s := freeShape i
    let r := reserve i
    let T := D.filter fun f => ∀ j a, a ≤ r → f ∣ seedHasse j a (later i)
    have hT : T ⊆ D := Finset.filter_subset _ _
    have gt := free_ode_guard i
    obtain ⟨hrow, hc⟩ := rows i
    have hTret (j : Fin 3) : factorMass T j ≤ degreeVector s j / (r+1) :=
      retained_mass (hD.mono hT) hrow hc (free_seed_small i) r
        (fun f hf => (Finset.mem_filter.mp hf).2) j
    have hTcap (j : Fin 3) :
        factorMass T j ≤ min (cap j) (degreeVector s j / (r+1)) :=
      le_min ((factorMass_mono hT j).trans (hcap j)) (hTret j)
    have limit : 18 ∈ is ∨ ∀ j, min (cap j) (degreeVector s j / (r+1)) ≤ retainCap 18 j := by
      rcases last with h|h
      · rcases List.mem_cons.mp h with e|h
        · subst i; exact Or.inr fun j => min_le_right _ _
        · exact Or.inl h
      · exact Or.inr fun j => (min_le_left _ _).trans (h j)
    obtain ⟨cs, hSplit, trace, lift, hLaterCap, hLater⟩ :=
      ih (fun i h => incl i (List.mem_cons_of_mem _ h)) T _ (hD.mono hT) hTcap limit
    obtain ⟨U, un, cut, bound⟩ := Peel92.strip (hD.mono hT) hrow hc (free_seed_small i) r
      (fun f hf => (Finset.mem_filter.mp hf).2)
    let u := P1_7_4_1.ownShape U
    have ub : u.J≤u.B := own_J_le_B un
    have ur : RowCaps U s := divisor_caps hrow hc ⟨(∏ f ∈ T, f^(r+1)), by rw [mul_comm];exact cut⟩
    have clr : ∀j, P1_7_4.degreeVector u j+(r+1)*factorMass T j≤P1_7_4.degreeVector s j := by
      intro j
      fin_cases j
      · exact bound 0
      · exact bound 1
      · exact bound 2
    obtain ⟨discard, hDiscardGeom, billed, hTrace, hDiscard⟩ :=
      trace_collect (fun I=>Through later D i I ∧ Lift88 prof I) (D \ T) (fun f k => factorTariff u k f)
        (fun f z R => jetAt f z R = 0 ∧
          ∀ j a, a ≤ r → jetAt (seedHasse j a U) z R = 0) (by
        intro f hf
        obtain ⟨hfD, hfT⟩ := Finset.mem_sdiff.mp hf
        have hn : ¬ ∀ j a, a ≤ r → f ∣ seedHasse j a (later i) :=
          fun hall => hfT (Finset.mem_filter.mpr ⟨hfD, hall⟩)
        push Not at hn
        obtain ⟨j, a, ha, hd⟩ := hn
        have hirr := (hD.factors f hfD).1
        have hd' := hd
        rw [cut] at hd'
        obtain ⟨b,hb,hu⟩ := Peel92.cut hd'
        obtain ⟨S, hG, thru, hF, hC⟩ := traced_cover (irreducible_cut hirr hu)
          (own_J_le_B hirr.ne_zero) ub (own_caps f) (P1_7_4_1_2.proof u U (own_caps U) j b)
        let W := S.filter (fun I=>Through later D i I ∧ Lift88 prof I)
        refine ⟨W, fun I h => hG I (mem_filter.mp h).1, fun k =>
          (mass_mono (filter_subset _ S) k).trans ((hF k).trans_eq (residual_tariff f u ub k)), fun I hi => (mem_filter.mp hi).2, ?_⟩
        intro z R hr
        obtain ⟨I,hI,hon⟩ := hC z R hr.1 (hr.2 j b (hb.trans ha))
        exact ⟨I,mem_filter.mpr ⟨hI,⟨f,hfD,(thru I hI).1,j,a,ha,hd⟩,
          Or.inl ⟨_,_,irreducible_cut hirr hu,(thru I hI).1,(thru I hI).2,
          divisor_caps pn pc (hD.factors f hfD).2.1,Or.inr ⟨i,incl i (List.mem_cons_self ..),P1_7_4_1_2.proof s U ur j b⟩⟩⟩,hon⟩)
    have disc := hD.mono (show D \ T ⊆ D from Finset.sdiff_subset)
    have tight (k:Fin 4) :
        mass discard k + Peel92.coupon (r+1) (fun j=>factorMass (D \ T) j) (fun j=>factorMass T j) k ≤ classMass s (fun j=>factorMass (D \ T) j) k := by
      exact (Nat.add_le_add_right ((billed k).trans (tariff_sum u k (D \ T)).le) _).trans
        (Peel92.saved s u _ _ (r+1) gt.jb ub (Peel92.ordered disc) (Peel92.ordered (hD.mono hT)) clr k)
    have hDiscardCap (k:Fin 4) : mass discard k ≤ ∑ f∈D \ T, factorTariff s k f := by
      rw [tariff_sum]
      exact (Nat.le_add_right _ _).trans (tight k)
    refine ⟨(discard, fun j => factorMass (D \ T) j) :: cs,
      Split.cons i is _ _ (fun j => factorMass T j) discard cs ?_ hTret hDiscardGeom ?_ hSplit,
      ⟨fun I h => (hTrace I h).1,by rw [tracedMass_eq hSplit];exact tight,trace_mono hT _ _ trace⟩, ?_, ?_, ?_⟩
    · intro j
      exact Finset.sum_sdiff hT
    · intro k
      exact (hDiscardCap k).trans (tariff_sum s k (D \ T)).le
    · intro I h
      exact (mem_union.mp h).elim (fun hi => (hTrace I hi).2) (fun hi => lift I hi)
    · intro k old
      let w := fun j => max (old j) (introWeight s k j)
      let newCap := fun j => min (cap j) (degreeVector s j / (r+1))
      have hstep := tariff_step hT cap old s k hcap
      show mass (discard ∪ unionAll cs) k ≤ _
      calc
        _ ≤ mass discard k + mass (unionAll cs) k := sum_union_le (fun I => sectionDegree I k) _ _
        _ ≤ (∑ f ∈ D \ T, factorTariff s k f) +
            (prof.introAccount k is newCap w + weightedDegree w T) :=
          Nat.add_le_add (hDiscardCap k) (hLaterCap k w)
        _ = prof.introAccount k is newCap w +
            ((∑ f ∈ D \ T, factorTariff s k f) + weightedDegree w T) := by ac_rfl
        _ ≤ prof.introAccount k is newCap w + (weightedDegree old D + introJump cap old s k) :=
          Nat.add_le_add_left hstep _
        _ = _ := by
          change _ = (introJump cap old s k + prof.introAccount k is newCap w) + weightedDegree old D
          ac_rfl
    · intro z R zmark hder hq ⟨f, hf, hz⟩
      show ∃ I ∈ discard ∪ unionAll cs, OnJet I z R
      by_cases h : ∃ f∈T,jetAt f z R=0
      · obtain ⟨I, hI, hMark⟩ := hLater z R zmark
          (fun l hl => hder l (List.mem_cons_of_mem _ hl)) hq h
        exact ⟨I, Finset.mem_union_right _ hI, hMark⟩
      · have hr : ∀ j a, a ≤ r → jetAt (seedHasse j a U) z R = 0 := by
          intro j a ha
          refine Peel92.peel (r:=r) (i:=j) (Peel92.avoids (r:=r) h) ?_ a ha
          rw [← cut]
          exact hder i (List.mem_cons_self ..) j
        obtain ⟨I, hI, hMark⟩ := hDiscard f (Finset.mem_sdiff.mpr ⟨hf,fun m=>h ⟨f,m,hz⟩⟩) z R ⟨hz,hr⟩
        exact ⟨I, Finset.mem_union_left _ hI, hMark⟩

theorem sections_traced {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt) (ac : Access103 (Zmarks103 R))
    (ext : Outer103 (prof.movingShape 0)) :
    ∃ (A : Finset Jet) (total : Fin 3 → ℕ) (cs : List ClassCover),
      IntroFactors ((R.slot (helperIdx 0)).out.free 0) A ∧
      Traces prof (fun i => (R.slot (helperIdx i)).out.free i) A introIndices cs ∧
      (∀ I ∈ unionAll cs, Lift88 prof I) ∧
      (∀ j, total j ≤ degreeVector (freeShape 0) j) ∧
      Split (prof.movingShape 0) introIndices total cs ∧ Fits (unionAll cs) prof.initialCap ∧
      ∃ content : Seeds, content≠0 ∧ content.totalDegree≤(freeShape 0).U ∧
      ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨
        ∃ J∈unionAll cs,OnMark R.family J γ := by
  obtain ⟨a⟩ := strip (((R.slot (helperIdx 0)).out).free_ne 0) (((R.slot (helperIdx 0)).out).free_caps 0) (R.fixedFree 0)
  obtain ⟨A,hA,hcap,hroot⟩ := initial_factors a
  obtain ⟨cs,split,trace,lift,fit,cover⟩ := intro_traced prof (Zmarks103 R) ac ext (R.valid.moving_ode_guard 0) (pow_ne_zero _ ((R.slot (helperIdx 0)).out).helper_ne)
    (((R.slot (helperIdx 0)).out).no_moving 0) (((R.slot (helperIdx 0)).out).moving_caps 0) (fun i => ((R.slot (helperIdx i)).out).free i)
    (fun i=>⟨((R.slot (helperIdx i)).out).free_ne i,((R.slot (helperIdx i)).out).free_caps i⟩)
    (((R.slot (helperIdx 0)).out).free_ne 0) (((R.slot (helperIdx 0)).out).free_caps 0)
    introIndices (fun _ m=>m) A _ hA hcap (Or.inl (by decide))
  refine ⟨A,_,cs,hA,trace,lift,hcap,split,?_,a.content,a.content_ne,a.content_le,?_⟩
  · intro k
    simpa only [Profile.initialCap,weightedDegree,zero_mul,Finset.sum_const_zero,Nat.add_zero] using fit k (fun _=>0)
  · intro γ hγ
    obtain ⟨p,q⟩ := R.main_contact 0 γ hγ
    rcases a.covers _ _ (zero_of_contact p) with hs | hf | hp
    · exact Or.inr (Or.inl hs)
    · exact Or.inl (R.mem_fixed_free hγ 0 hf)
    · exact Or.inr (Or.inr (cover _ _ ⟨γ,hγ,rfl,rfl⟩ (fun i _ j r hr=>R.intro_tests i j r hr γ hγ)
        (zero_of_contact q) (hroot _ _ hp)))

end
end Band78A1.Early80

