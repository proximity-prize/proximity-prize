import ProximityPrize.SubmissionLower.Passes7039
import ProximityPrize.SubmissionLower.Blend7039
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7039
open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous diagonal_hilbert)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.IsolatedJet22J (T7014 H7014 n7014 b7014 lamMode1 Kcost1
  IsolatedCurve22J_7014 IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray1 ray2 ray3 ray4
  leCap4 leClass4 maxCap4 maxClass4 env4 J4 M4 M4Z cap4Z I4
  chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_Y0
  chamber4_ray1 chamber4_ray2 chamber4_ray3 chamber4_ray4
  chamber4_add chamber4_scale chamber4_max chamber4_env4 env4_ge
  leCap4_refl leCap4_trans leClass4_refl leClass4_trans
  leClass4_max_left leClass4_max_right M4_diag M4_symm12 M4_symm23 M4_add_left M4_scale_left
  M4Z_axis_nonneg M4_nonneg M4_mono_right M4_mono J4_nonneg J4_mono I4_nonneg I4_symm01 I4_symm12
  I4_symm23 I4_add_left I4_scale_left I4_mono_left I4_mono
  Support4Cap5 family4 family4_castSucc family4_last zero_mem_family4
  CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_pow
  sumClass4 chamber4_sumClass4 mixedDeg4_bot_eq_I4 mixedDeg4_nonneg
  properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4
  mixedDeg4_pointKer4 curveDeg4 mixedDeg4_curve_eq_curveDeg4
  curveDeg4_add curveDeg4_zero curveDeg4_scale curveDeg4_mono deg4Cap_eq_curveDeg4)
open Koala7000.Bezout3Cap (ext5 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section
  one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst Cstat_le_cpConst
  jetPoint_injOn mixedDeg4_comp_equiv
  vertical_prime_count constY_prime_count dimLE4_iff_hilbert_le natDegree_ext5_principalCut
  one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ
  one_le_mixedDeg4_J0J0_of_vertical_surf zCoeff IsProductZ product_1D_surface_count
  algY_surface_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 Z0Class4 K0Class4 chamber4_Z0 chamber4_K0
  emb34 hasseZ4 hasseZ5 hasseDeriv_C_mul_poly5 specFrob swapZVConj hasseDeriv_swapZVConj
  aeval_jetPoint_specFrob_swapZVConj IsResidualSurf IsTypeI select_typeI_typeII
  not_dimLE4_zero_of_domZ isolatedCurve22J_of_minimalPrime exists_combined_H0_cut
  surface_proper_cut FiveSliceData exists_five_slice_data CurveFull CurveGood
  hasCap4_specFrob surface_cycle_mult_gen surface_25V_exc_gen surface_26F_good_gen
  curve_nonfull_count)
open scoped Polynomial BigOperators Pointwise

noncomputable local instance : CommRing Poly4 := inferInstance

open Koala7014.CascadePair Koala7014.CascadePair.Surface
open Koala7024 Koala7024.Contact Koala7014.ReverseCheck
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7014.Bezout4Cap

/-- Locked `70.40` middle window budget (`midBudget7000`). -/
def middleCap7040 : ℕ := 273376363079356323

/-- Each auxiliary polynomial supplies a coefficient test and, if this test
fails, a new first row. A vanishing second-order degree permits the shorter
charge using just the slope partner. -/
structure Stage where
  r : BankRow
  m : ℕ
  next : ℕ
  quick : Bool

def lastRow (W : WindowCert) (f : ℕ) := { W.skI with A := f }

def runAt (W : WindowCert) (s : Stage) :=
  replaceFirst W (coeffRow s.r s.m) (lastRow W s.next) true

def afterCost (W : WindowCert) (e : Reserve) (s : Stage) :=
  if s.quick then slopeCost (runAt W s) .plain else cost (runAt W s) e

def canPay (W : WindowCert) (e : Reserve) (s : Stage) : Prop :=
  if s.quick then slopeChecks (runAt W s) .plain else checks (runAt W s) e

instance (W : WindowCert) (e : Reserve) (s : Stage) : Decidable (canPay W e s) := by
  unfold canPay; split <;> infer_instance

def priceList (W : WindowCert) (e : Reserve) (f : ℕ) : List Stage → ℕ
  | [] => 0
  | s :: ss => toll W.skI.g f s.next (afterCost W e s) + priceList W e s.next ss

def inside (W : WindowCert) (r : BankRow) (f : ℕ) : Prop :=
  leCap4 (rowClass4 r).1 (rowClass4 W.skI).1 ∧
  1 ≤ r.A ∧ r.A < p7000 ∧ 1 ≤ r.g ∧ room W.h0.A W.h0.g r.A ∧ r.A / (r.g+1) ≤ f

instance (W : WindowCert) (r : BankRow) (f : ℕ) : Decidable (inside W r f) := by
  unfold inside leCap4; infer_instance

def stageOK (W : WindowCert) (e : Reserve) (f : ℕ) (s : Stage) : Prop :=
  inside W s.r f ∧ f ≤ s.next ∧ 0 < multAt W.skI.g s.next ∧
  common (runAt W s) ∧ canPay W e s

instance (W : WindowCert) (e : Reserve) (f : ℕ) (s : Stage) :
    Decidable (stageOK W e f s) := by unfold stageOK; infer_instance

def listOK (W : WindowCert) (e : Reserve) (f : ℕ) : List Stage → Prop
  | [] => inside W W.h0 f
  | s :: ss => stageOK W e f s ∧ listOK W e s.next ss

def payTotal (W : WindowCert) (e : Reserve) (ss : List Stage) :=
  staticPrice W + cost (xPlan W) e + priceList W e W.skI.A ss

/-- Leaf certificate for decoupled static/moving verification (`DEC-NL`). -/
structure BoxLeaf where
  dropK : ℕ
  qd : ℕ
  qt : ℕ
  qu : ℕ
  qw : ℕ
  qa : ℕ

def BoxLeaf.qRate (b : BoxLeaf) : Class4 := ((b.qd, b.qt, b.qu, b.qw), b.qa)

/-- Binary space partition tree over `(d, w)` of the `P_0`-dividing static volume. -/
inductive BoxTree where
  | leaf (b : BoxLeaf)
  | splitD (mid : ℕ) (lo hi : BoxTree)
  | splitW (mid : ℕ) (lo hi : BoxTree)

def floorAfter (f : ℕ) : List Stage → ℕ → ℕ
  | _, 0 => f
  | [], _ + 1 => f
  | s :: ss, k + 1 => floorAfter s.next ss k

def pricingAt (W : WindowCert) (fl : ℕ) : Pricing :=
  { pricing (xPlan W) with fl := fl }

def divMax (W : WindowCert) (e : Reserve) : Class4 :=
  trim (minClass (firstCap (xPlan W) e) ((rowClass4 (W.ones 0)).1, 0))

def vdivHi (W : WindowCert) (e : Reserve) (dHi wHi : ℕ) : Class4 :=
  let dm := divMax W e
  trim ((min dHi dm.1.1, dm.1.2.1, dm.1.2.2.1, min wHi dm.1.2.2.2), 0)

def vmHi (W : WindowCert) (e : Reserve) (dLo dHi wLo wHi : ℕ) : Class4 :=
  let Q0 := firstCap (xPlan W) e
  let dm := divMax W e
  let tLo := (wLo + 1) / 2
  let tHi := min dHi (min wHi dm.1.2.1)
  let uLo := max 1 (wLo - tHi)
  trim ((Q0.1.1 - dLo, Q0.1.2.1 - tLo, Q0.1.2.2.1 - uLo, Q0.1.2.2.2 - wLo), Q0.2)

def leafTotal (W : WindowCert) (e : Reserve) (ss : List Stage) (vdiv vm : Class4) (b : BoxLeaf) : ℕ :=
  let fl := floorAfter W.skI.A ss b.dropK
  let R := pricingAt W fl
  staticPrice W + csConst (b7000 + W.hi) * (J4 vdiv.1).toNat +
    movCostAt (xPlan W) e R b.qRate vm + priceList W e fl (ss.drop b.dropK)

def leafOK (W : WindowCert) (e : Reserve) (ss : List Stage) (cap : ℕ) (vdiv vm : Class4) (b : BoxLeaf) : Bool :=
  let fl := floorAfter W.skI.A ss b.dropK
  let R := pricingAt W fl
  cellChecksBool (xPlan W) e R b.qRate vm &&
  decide (leafTotal W e ss vdiv vm b + cap ≤ middleCap7040)

def treeOK (W : WindowCert) (e : Reserve) (ss : List Stage) (cap : ℕ)
    (dLo dHi wLo wHi : ℕ) : BoxTree → Bool
  | .leaf b =>
    if decide (dHi < dLo) || decide (wHi < wLo) || decide (2 * dHi < wLo) then true
    else leafOK W e ss cap (vdivHi W e dHi wHi) (vmHi W e dLo dHi wLo wHi) b
  | .splitD mid lo hi =>
    if decide (dHi < dLo) || decide (wHi < wLo) || decide (2 * dHi < wLo) then true
    else decide (dLo ≤ mid) && decide (mid < dHi) &&
      treeOK W e ss cap dLo mid wLo wHi lo &&
      treeOK W e ss cap (mid + 1) dHi wLo wHi hi
  | .splitW mid lo hi =>
    if decide (dHi < dLo) || decide (wHi < wLo) || decide (2 * dHi < wLo) then true
    else decide (wLo ≤ mid) && decide (mid < wHi) &&
      treeOK W e ss cap dLo dHi wLo mid lo &&
      treeOK W e ss cap dLo dHi (mid + 1) wHi hi

def ep0OK (W : WindowCert) (e : Reserve) (ss : List Stage) (cap : ℕ) (ep0 : BoxLeaf) : Bool :=
  leafOK W e ss cap zeroClass4 (firstCap (xPlan W) e) ep0

def decoupledBool (W : WindowCert) (e : Reserve) (ss : List Stage) (cap : ℕ)
    (ep0 : BoxLeaf) (tree : BoxTree) : Bool :=
  let dm := divMax W e
  decide ((W.ones 0).A < p7000) &&
  ep0OK W e ss cap ep0 &&
  treeOK W e ss cap 1 dm.1.1 2 dm.1.2.2.2 tree

def decoupledChecks (W : WindowCert) (e : Reserve) (ss : List Stage) (cap : ℕ)
    (ep0 : BoxLeaf) (tree : BoxTree) : Prop :=
  decoupledBool W e ss cap ep0 tree = true

instance (W : WindowCert) (e : Reserve) (ss : List Stage) (cap : ℕ)
    (ep0 : BoxLeaf) (tree : BoxTree) : Decidable (decoupledChecks W e ss cap ep0 tree) := by
  unfold decoupledChecks; infer_instance

lemma decoupledChecks_mk {W : WindowCert} {e : Reserve} {ss : List Stage} {cap : ℕ}
    {ep0 : BoxLeaf} {tree : BoxTree}
    (hA : (W.ones 0).A < p7000)
    (h0 : ep0OK W e ss cap ep0 = true)
    (ht : treeOK W e ss cap 1 (divMax W e).1.1 2 (divMax W e).1.2.2.2 tree = true) :
    decoupledChecks W e ss cap ep0 tree := by
  unfold decoupledChecks decoupledBool
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hA, h0⟩, ht⟩

lemma treeOK_splitD {W : WindowCert} {e : Reserve} {ss : List Stage} {cap dLo dHi wLo wHi mid : ℕ}
    {lo hi : BoxTree} (h1 : dLo ≤ mid) (h2 : mid < dHi)
    (hlo : treeOK W e ss cap dLo mid wLo wHi lo = true)
    (hhi : treeOK W e ss cap (mid + 1) dHi wLo wHi hi = true) :
    treeOK W e ss cap dLo dHi wLo wHi (.splitD mid lo hi) = true := by
  unfold treeOK
  split_ifs
  · rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h1, h2⟩, hlo⟩, hhi⟩

lemma treeOK_splitW {W : WindowCert} {e : Reserve} {ss : List Stage} {cap dLo dHi wLo wHi mid : ℕ}
    {lo hi : BoxTree} (h1 : wLo ≤ mid) (h2 : mid < wHi)
    (hlo : treeOK W e ss cap dLo dHi wLo mid lo = true)
    (hhi : treeOK W e ss cap dLo dHi (mid + 1) wHi hi = true) :
    treeOK W e ss cap dLo dHi wLo wHi (.splitW mid lo hi) = true := by
  unfold treeOK
  split_ifs
  · rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h1, h2⟩, hlo⟩, hhi⟩

lemma leafOK_mono {W : WindowCert} {e : Reserve} {ss : List Stage} {cap' cap : ℕ}
    {vdiv vm : Class4} {b : BoxLeaf} (h : leafOK W e ss cap vdiv vm b = true) (hle : cap' ≤ cap) :
    leafOK W e ss cap' vdiv vm b = true := by
  unfold leafOK at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, by omega⟩

lemma treeOK_mono {W : WindowCert} {e : Reserve} {ss : List Stage} {cap' cap : ℕ}
    {dLo dHi wLo wHi : ℕ} {t : BoxTree}
    (h : treeOK W e ss cap dLo dHi wLo wHi t = true) (hle : cap' ≤ cap) :
    treeOK W e ss cap' dLo dHi wLo wHi t = true := by
  induction t generalizing dLo dHi wLo wHi with
  | leaf b =>
    unfold treeOK at h ⊢
    split_ifs at h ⊢
    · rfl
    · exact leafOK_mono h hle
  | splitD mid lo hi ihlo ihhi =>
    unfold treeOK at h ⊢
    split_ifs at h ⊢
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ihlo h.1.2⟩, ihhi h.2⟩
  | splitW mid lo hi ihlo ihhi =>
    unfold treeOK at h ⊢
    split_ifs at h ⊢
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ihlo h.1.2⟩, ihhi h.2⟩

lemma decoupledChecks_mono {W : WindowCert} {e : Reserve} {ss : List Stage} {cap' cap : ℕ}
    {ep0 : BoxLeaf} {tree : BoxTree}
    (h : decoupledChecks W e ss cap ep0 tree) (hle : cap' ≤ cap) :
    decoupledChecks W e ss cap' ep0 tree := by
  unfold decoupledChecks decoupledBool ep0OK at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1, leafOK_mono h.1.2 hle⟩, treeOK_mono h.2 hle⟩

lemma listOK_drop (W : WindowCert) (e : Reserve) (f : ℕ) (ss : List Stage) (k : ℕ)
    (h : listOK W e f ss) : listOK W e (floorAfter f ss k) (ss.drop k) := by
  induction ss generalizing f k with
  | nil =>
    cases k <;> simpa [floorAfter] using h
  | cons s ss ih =>
    cases k with
    | zero => exact h
    | succ k => exact ih s.next k h.2

lemma tree_covers {W : WindowCert} {e : Reserve} {ss : List Stage} {cap : ℕ}
    {dLo dHi wLo wHi d w : ℕ} {t : BoxTree}
    (ht : treeOK W e ss cap dLo dHi wLo wHi t = true)
    (hd1 : dLo ≤ d) (hd2 : d ≤ dHi) (hw1 : wLo ≤ w) (hw2 : w ≤ wHi) (hwd : w ≤ 2 * d) :
    ∃ d1 d2 w1 w2 b, d1 ≤ d ∧ d ≤ d2 ∧ w1 ≤ w ∧ w ≤ w2 ∧
      leafOK W e ss cap (vdivHi W e d2 w2) (vmHi W e d1 d2 w1 w2) b = true := by
  induction t generalizing dLo dHi wLo wHi with
  | leaf b =>
    unfold treeOK at ht
    have hok : (decide (dHi < dLo) || decide (wHi < wLo) || decide (2 * dHi < wLo)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hok, Bool.false_eq_true, ↓reduceIte] at ht
    exact ⟨dLo, dHi, wLo, wHi, b, hd1, hd2, hw1, hw2, ht⟩
  | splitD mid lo hi ihlo ihhi =>
    unfold treeOK at ht
    have hok : (decide (dHi < dLo) || decide (wHi < wLo) || decide (2 * dHi < wLo)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hok, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨⟨⟨h1, h2⟩, hlo⟩, hhi⟩
    by_cases hdm : d ≤ mid
    · exact ihlo hlo hd1 hdm hw1 hw2
    · exact ihhi hhi (by omega) hd2 hw1 hw2
  | splitW mid lo hi ihlo ihhi =>
    unfold treeOK at ht
    have hok : (decide (dHi < dLo) || decide (wHi < wLo) || decide (2 * dHi < wLo)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hok, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨⟨⟨h1, h2⟩, hlo⟩, hhi⟩
    by_cases hwm : w ≤ mid
    · exact ihlo hlo hd1 hd2 hw1 hwm
    · exact ihhi hhi hd1 hd2 (by omega) hw2

noncomputable section
open scoped Classical

variable {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A B C : Finset K} {W : WindowCert} {e : Reserve} {s : Stage} {f : ℕ}

abbrev kernels {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) : Marks := fun γ => pointKer4 (jetPoint M F γ)

/-- A stage can offer a section at any of its surviving marks. -/
def Detected (M : P1.ModelAt 35115 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A : Finset K) (W : WindowCert) (s : Stage) : Prop :=
  ∃ a : Helper s.r s.m, startingPrice W A (kernels M F) a.q ∧
    WitnessAt M F A (A.filter (fun γ => ¬ jetZero s.m (kernels M F) a.q γ))
      (rowClass4 s.r).1 s.r.A s.r.g

def Package (M : P1.ModelAt 35115 u del) {Γ : Finset K} (F : P1.FamilyAt T7000 M Γ)
    (A : Finset K) (W : WindowCert) (ss : List Stage) : Prop :=
  LastCut M F A (rowClass4 W.h0).1 W.h0.A W.h0.g ∧
  (∀ s ∈ ss, Detected M F A W s) ∧
  ∀ B ⊆ A, ∀ (σ : Share) (n d : ℕ), 1 ≤ d →
    Offer M F B σ W.skI.g n W.h0.A W.h0.g (rowClass4 W.skI).1 →
    Estimates σ { pricing (xPlan W) with fl := n, depth := d } B (kernels M F)

lemma Package_drop {ss : List Stage} (src : Package M F A W ss) (k : ℕ) :
    Package M F A W (ss.drop k) :=
  ⟨src.1, fun s hs => src.2.1 s (List.mem_of_mem_drop hs), src.2.2⟩

lemma lastLevel (hl : LastCut M F A (rowClass4 W.h0).1 W.h0.A W.h0.g)
    (hs : B ⊆ A) (hk : inside W W.h0 f) :
    Offer M F B unitShare W.skI.g f W.h0.A W.h0.g (rowClass4 W.skI).1 := by
  obtain ⟨hcap,hb,hb',hg,hr,hi⟩ := hk
  intro S hS
  obtain ⟨H,hn,hc,hj,hv⟩ := hl S hS
  refine ⟨_,_,1,hb,hb',hg,hr,zero_le_one,le_rfl,?_,fun _ _ _ => le_rfl,H,hn,?_,hj,?_⟩
  · rw [one_mul, floorV]
    exact add_le_add_left (Nat.cast_le.mpr hi) _
  · exact fun i => hasCap4_mono (c1 := ((rowClass4 W.h0).1,25000)) ⟨hcap,le_rfl⟩ (hc i)
  · exact fun γ hγ => hv γ (hs hγ)

def rest (B : Finset K) (a : Helper s.r s.m) (J : Marks) :=
  B.filter fun γ => jetZero s.m J a.q γ

lemma witness_step (hsub : B ⊆ A)
    (a : Helper s.r s.m)
    (hw : WitnessAt M F A (A.filter (fun γ => ¬ jetZero s.m (kernels M F) a.q γ))
      (rowClass4 s.r).1 s.r.A s.r.g)
    (hi : inside W s.r f) :
    WitnessAt M F B (B \ rest (s := s) B a (kernels M F)) (rowClass4 W.skI).1 s.r.A s.r.g := by
  intro S hS hx
  obtain ⟨γ,hγ,ht⟩ := hx
  obtain ⟨hb,hc⟩ := Finset.mem_sdiff.mp hγ
  have hn : ¬ jetZero s.m (kernels M F) a.q γ :=
    fun h => hc (Finset.mem_filter.mpr ⟨hb,h⟩)
  obtain ⟨H,hd,hp,hj,hv⟩ := hw S hS ⟨γ,Finset.mem_filter.mpr ⟨hsub hb,hn⟩,ht⟩
  exact ⟨H,hd,fun i => hasCap4_mono (c1 := ((rowClass4 s.r).1,25000)) ⟨hi.1, le_rfl⟩ (hp i),
    hj,fun γ hγ => hv γ (hsub hγ)⟩


end
end Koala7039
