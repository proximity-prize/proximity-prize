import ProximityPrize.SubmissionLower.CP_Batch_LightPacketRates_5267db97e8e24eda
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinRates_12e2a37960c09fbd
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.R6960MarkedEvaluationLedger
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.CP_Graph24
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.R6960QuadraticProjection
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.DegreeLT
set_option Elab.async false

-- merge9 module CP_LightPacketCore
section Merged_CP_LightPacketCore

open Lower6960
open Lower6960.Prefix6969Main (Plan terminalShape)
open Lower6960.Far6969RescueGeometry (zero_of_contact beforeCuts)

namespace Checkpoint.LightPacket
open Research6966.HelperWindowIntervals (cutoff)
def headCutoff (s : Plan) (h : ℕ) := cutoff s.head.bank.shape 179720 h s.head.reserve - 1
def freeCutoff (s : Plan) (h : ℕ) (i : Fin s.count) := cutoff (s.freeShape i) 179720 h (s.reserve i) - 1
end Checkpoint.LightPacket

section Z6969Source0608
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000

namespace Checkpoint.LightPacket
noncomputable section

open Finset
open K1 (K p)
open K1_14_2 (ODE fixedAt)
open K1_14_2_2 (ODECaps CutCover)
open P1_7_4 (ODEGuard)
open P1_7_4_3 (mix)
open Checkpoint.LightPacketGeometry (Model Family)

inductive Band
  | near
  | early

namespace Band

def last : Band → ℕ
  | near => 2328
  | early => 2411

def lambda (b : Band) : ℚ := ((262144 : ℚ) / 179720) * (131071+b.last : ℕ)
def mu (b : Band) : ℚ := ((262144 - (131071+b.last) : ℕ) : ℚ) / (179720 - (131071+b.last) : ℕ)

def fixedFee : Band → ℕ → ℕ → ℕ
  | near => Checkpoint.LightPacketRates.fixedFee
  | early => Lower6960.EarlyJoinRates.fixedFee

theorem fixedFee_eq (b : Band) (B J : ℕ) :
    b.fixedFee B J = (mix B J (b.mu+2*b.lambda*(B-1 : ℕ))
      (min (b.mu+2*b.lambda*(B-1 : ℕ)) (b.lambda*(2*J-1 : ℕ)))).ceil.toNat+B^2 := by
  cases b
  · change Checkpoint.LightPacketRates.fixedFee B J = _
    have he : 2*Checkpoint.LightPacketRates.density*(Checkpoint.LightPacketRates.endpointDegree : ℚ)=2*(Band.lambda .near) := by
      unfold Band.lambda Band.last Checkpoint.LightPacketRates.density Checkpoint.LightPacketRates.endpointDegree
      ring
    have hl : Checkpoint.LightPacketRates.density*(Checkpoint.LightPacketRates.endpointDegree : ℚ)=Band.lambda .near := rfl
    have hm : Checkpoint.LightPacketRates.siteRatio Checkpoint.LightPacketRates.endpointDegree=Band.mu .near := rfl
    unfold Checkpoint.LightPacketRates.fixedFee Checkpoint.LightPacketRates.persistentTop Checkpoint.LightPacketRates.persistentTotal
    rw [he,hl,hm]
  · change Lower6960.EarlyJoinRates.fixedFee B J = _
    have he : 2*Lower6960.EarlyJoinRates.density*(Lower6960.EarlyJoinRates.endpointDegree : ℚ)=2*(Band.lambda .early) := by
      unfold Band.lambda Band.last Lower6960.EarlyJoinRates.density Lower6960.EarlyJoinRates.endpointDegree
      ring
    have hl : Lower6960.EarlyJoinRates.density*(Lower6960.EarlyJoinRates.endpointDegree : ℚ)=Band.lambda .early := rfl
    have hm : Lower6960.EarlyJoinRates.siteRatio Lower6960.EarlyJoinRates.endpointDegree=Band.mu .early := rfl
    unfold Lower6960.EarlyJoinRates.fixedFee Lower6960.EarlyJoinRates.persistentTop Lower6960.EarlyJoinRates.persistentTotal
    rw [he,hl,hm]

theorem lambda_nonneg (b : Band) : 0 ≤ b.lambda := by cases b <;> decide +kernel
theorem mu_nonneg (b : Band) : 0 ≤ b.mu := by cases b <;> decide +kernel

theorem fixed_count (b : Band) {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat ≤ b.last) {B J : ℕ} (guard : ODEGuard B J)
    (G : ODE) (caps : ODECaps G B J) {T : Finset K} (hT : T⊆Γ)
    (roots : ∀ γ∈T, fixedAt G (F.scalar γ)=0) : T.card ≤ b.fixedFee B J := by
  cases b
  · exact Checkpoint.LightPacketRates.fixed_count F hi guard G caps hT roots
  · exact Lower6960.EarlyJoinRates.fixed_count F hi guard G caps hT roots

def curveUnit : Band → ℕ → ℚ
  | near => Checkpoint.LightPacketRates.curveUnit
  | early => Lower6960.EarlyJoinRates.curveUnit

structure RateOK (b : Band) (a h : ℚ) : Prop where
  degree : ((p+1 : ℕ) : ℚ)/81 ≤ a
  height : 0 ≤ h
  interpolation : ∀ g : ℕ, 0 < g → g ≤ 80 →
    max 0 (1-a*g/((p+1 : ℕ) : ℚ))*b.curveUnit g ≤ h

theorem curve_count (b : Band) {u del} {M : Model u del} {Γ}
    (F : Family M Γ) (hi : M.overhead.toNat ≤ b.last)
    {a h globalCap : ℚ} (hu : b.RateOK a h) (C : CutCover)
    (hglobal : (C.cost 0 : ℚ) ≤ globalCap)
    (hdegree : min globalCap (C.cost 0 : ℚ) ≤ a) (hp : C.cost 0 < p) :
    ((Checkpoint.LightPacketRates.curveMarks F C).card : ℚ) ≤ a*(C.cost 0 : ℚ)+h*(C.cost 1 : ℚ)+C.cost 0 := by
  cases b
  · exact Checkpoint.LightPacketRates.rated_curve_count F (Checkpoint.LightPacketRates.curve_tariff F hi)
      ⟨hu.degree, hu.height, hu.interpolation⟩ C hglobal hdegree hp
  · exact Lower6960.EarlyJoinRates.rated_curve_count F (Lower6960.EarlyJoinRates.curve_tariff F hi)
      ⟨hu.degree, hu.height, hu.interpolation⟩ C hglobal hdegree hp

end Band

end
end Checkpoint.LightPacket
end Z6969Source0608

section Z6969Source0585
set_option autoImplicit true
set_option Elab.async false


set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

namespace Checkpoint.LightPacket
noncomputable section

variable {sched : Plan}
local notation "freeShape" => (Plan.freeShape sched)
local notation "movingShape" => (Plan.movingShape sched)
local notation "copies" => (Plan.copies sched)
local notation "reserve" => (Plan.reserve sched)
local notation "introAccount" => (Plan.introAccount sched)
local notation "introIndices" => (Plan.introIndices sched)
local notation "initialCap" => (Plan.initialCap sched)
local notation "cutShape" => (Plan.cutShape sched)
local notation "stage" => (Plan.stage sched)
local notation "cutShape_fit" => (Plan.cutShape_fit sched)

open Finset Polynomial
open K1 (I K)
open K1_14 (L Shape Jet jetAt seedHasse)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient toJet jetMarkHom)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart)
open K1_14_2_2R (chainCompatible)
open HelperPrefix (timesShape)
open MainPrefixSource (hasse_at_mark)
open Checkpoint.LightPacketGeometry (Model Family word OnMark contact_at_mark)
open DifferentialContact (Native)
open PrefixRows (Prepared)
open P1_7_4 (ODEGuard degreeVector introJump introWeight)
open scoped Classical

structure Rows (sched : Plan) {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) where
  valid : sched.Valid
  source : Fin sched.count→Jet
  headSpace : Submodule K1_14.FX Jet
  out : Prepared source sched.freeShape sched.copies headSpace sched.head.bank.shape
  contact : ∀ i γ, γ∈Γ → jetAt out.exception (M.label γ) (F.scalar γ)≠0 →
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (sched.reserve i+1) (out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (sched.reserve i+1) (out.helper^sched.copies i)
  fixedFree : ∀ i, FixedPart (out.free i) (sched.freeShape i)
  fixedMoving : ∀ i, FixedPart (out.helper^sched.copies i) (sched.movingShape i)


noncomputable def rows_from_prepared {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (valid : sched.Valid)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (P : Fin sched.count → Jet)
    (inside : ∀ i, P i ∈ evaluated Crt (word M) (freeShape i) (freeCutoff sched M.overhead.toNat i))
    (free_width : ∀ i, freeCutoff sched M.overhead.toNat i + 2*M.overhead.toNat*reserve i <
      (freeShape i).m*179720)
    (head_width : headCutoff sched M.overhead.toNat+2*M.overhead.toNat*sched.head.reserve <
      sched.head.bank.shape.m*179720)
    {V : Submodule K1_14.FX Jet}
    (validHead : V≤evaluated Crt (word M) sched.head.bank.shape (headCutoff sched M.overhead.toNat))
    (out : Prepared P freeShape copies V sched.head.bank.shape) :
    Rows sched F Crt := by
  refine ⟨valid,P,V,out,?_,?_,?_⟩
  · intro i γ mem regular
    have modulus : 0 < sched.head.reserve+1 := by omega
    have fit : reserve i+1 ≤ copies i*(sched.head.reserve+1) := by
      dsimp only [Plan.copies]
      have div := Nat.mod_add_div (reserve i + (sched.head.reserve+1)) (sched.head.reserve+1)
      have bound := Nat.mod_lt (reserve i + (sched.head.reserve+1)) modulus
      rw [Nat.mul_comm]
      omega
    refine out.contacts i _ (RingHom.ker_isPrime _) ?_ (reserve i+1) (sched.head.reserve+1) fit ?_ ?_
    · intro van
      apply regular
      simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp van
    · exact contact_at_mark F Crt noPole residues (inside i) (free_width i) γ mem
    · intro H hm
      exact contact_at_mark F Crt noPole residues (validHead hm) head_width γ mem
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (out.free_ne i) (out.free_caps i))
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ out.helper_ne) (out.moving_caps i))

def Rows.marks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) : Finset K :=
  Γ.filter (fun γ=>jetAt R.out.exception (M.label γ) (F.scalar γ)≠0)

def Rows.family {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) : Family M R.marks :=
  ⟨F.scalar,fun γ hγ=>F.mark γ (mem_filter.mp hγ).1,F.distinct.mono (filter_subset _ _)⟩

theorem Rows.main_contact {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    (i : Fin sched.count) (γ : K) (mem : γ∈R.marks) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i+1) (R.out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i+1) (R.out.helper^copies i) :=
  R.contact i γ (mem_filter.mp mem).1 (mem_filter.mp mem).2

theorem Rows.intro_tests {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    (i : Fin sched.count) (j : Fin 2) (a : ℕ) (ha : a≤reserve i) (γ : K) (mem : γ∈R.marks) :
    jetAt (seedHasse j a (R.out.free i)) (M.label γ) (R.family.scalar γ)=0 :=
  hasse_at_mark (R.main_contact i γ mem).1 j a ha (ha.trans_lt (R.valid.reserve_small i))

def Rows.Passes {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    (i : Fin sched.count) (J : Ideal Ambient) : Prop :=
  orderOn J (R.out.free i) (reserve i+1) ∧
  orderOn J (R.out.helper^copies i) (reserve i+1) ∧ chainCompatible (R.out.free i) (R.out.helper^copies i) J

theorem Rows.failed_cut {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    (i : Fin sched.count) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬R.Passes i J) :
    ∃ C : Jet,(RowCaps C (freeShape i) ∨ RowCaps C (movingShape i)) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  rcases PrefixStage.order_or_cut active dualJ (R.valid.reserve_small i) (R.out.free_caps i) (R.out.moving_caps i)
    (pow_ne_zero _ R.out.helper_ne) (R.valid.moving_ode_guard i).jpos with passes | ⟨C,cap,proper,zero⟩
  · exact (fail passes).elim
  · refine ⟨C,cap,proper,?_⟩
    intro γ hγ on
    obtain ⟨free,moving⟩ := R.main_contact i γ hγ
    exact zero _ _ on free moving




set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

open Finset Polynomial
open K1 (K)
open K1_14 (Shape Jet Seeds FX jetAt graphEval seedHasse atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual Fits FixedPart fixedOn mass sectionDegree sum_union_le ordinateIncl ODECaps)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points)
open P1_7_4 (degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B own_caps retained_mass
  Stripped initial_factors strip)
open Checkpoint.LightPacketGeometry (Model Family OnMark label_injective)
open P1_7_4_1 (irreducible_cut terminal_piece)
open P0_10R_1 (seed_projection)
open scoped Classical BigOperators

private theorem intro_components (good : sched.Valid)
    {P Q : Jet} (hQ : Q ≠ 0) (hnc : NoMovingCommon P Q)
    (hQc : RowCaps Q (movingShape 0)) (later : Fin sched.count → Jet)
    (rows : ∀ i, later i ≠ 0 ∧ RowCaps (later i) (freeShape i)) :
    ∀ (is : List (Fin sched.count)),
    ∀ (D : Finset Jet) (cap : Fin 3 → ℕ), IntroFactors P D → (∀ j, factorMass D j ≤ cap j) →
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      (∀ k old, mass S k ≤ introAccount k is cap old + weightedDegree old D) ∧
      ∀ z R, (∀ i ∈ is, ∀ j a, a ≤ reserve i →
        jetAt (seedHasse j a (later i)) z R = 0) →
        jetAt Q z R = 0 → (∃ f ∈ D, jetAt f z R = 0) → ∃ I ∈ S, OnJet I z R := by
  classical
  intro is
  induction is with
  | nil =>
    intro D cap hD hcap
    let t := movingShape 0
    have gt := good.moving_ode_guard 0
    obtain ⟨S, hG, hS, hC⟩ := collect D
      (fun f k => factorTariff t k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k)
      (fun f z R => jetAt f z R = 0 ∧ jetAt Q z R = 0)
      (terminal_piece hD hnc hQc gt.jb gt.small hQ)
    refine ⟨S, hG, ?_, ?_⟩
    · intro k old
      have hstep := tariff_step (Finset.empty_subset D) cap old t k hcap
      simp only [Finset.sdiff_empty, weightedDegree, factorMass, Finset.sum_empty,
        mul_zero, Finset.sum_const_zero, Nat.add_zero] at hstep
      have hsum := Nat.add_le_add hstep (ordinary_charge D cap hcap k)
      calc
        _ ≤ ∑ f ∈ D, (factorTariff t k f +
            ordinaryBudget (factorDegree f 2) (factorDegree f 0) k) := hS k
        _ ≤ (weightedDegree old D + introJump cap old t k) +
            ordinaryBudget (cap 2) (cap 0) k := by
          rw [Finset.sum_add_distrib]
          exact hsum
        _ = _ := by
          simp only [Plan.introAccount]
          ac_rfl
    · intro z R _ hq ⟨f, hf, hz⟩
      exact hC f hf z R ⟨hz, hq⟩
  | cons i is ih =>
    intro D cap hD hcap
    let s := freeShape i
    let r := reserve i
    let T := D.filter fun f => ∀ j a, a ≤ r → f ∣ seedHasse j a (later i)
    have hT : T ⊆ D := Finset.filter_subset _ _
    have gt := good.free_ode_guard i
    obtain ⟨hrow, hc⟩ := rows i
    have hTcap (j : Fin 3) :
        factorMass T j ≤ min (cap j) (degreeVector s j / (r+1)) :=
      le_min ((factorMass_mono hT j).trans (hcap j))
        (retained_mass (hD.mono hT) hrow hc (good.free_seed_small i) r
          (fun f hf => (Finset.mem_filter.mp hf).2) j)
    obtain ⟨laterCover, hLaterGeom, hLaterCap, hLater⟩ :=
      ih T _ (hD.mono hT) hTcap
    obtain ⟨discard, hDiscardGeom, hDiscardCap, hDiscard⟩ :=
      collect (D \ T) (fun f k => factorTariff s k f)
        (fun f z R => jetAt f z R = 0 ∧
          ∀ j a, a ≤ r → jetAt (seedHasse j a (later i)) z R = 0) (by
        intro f hf
        obtain ⟨hfD, hfT⟩ := Finset.mem_sdiff.mp hf
        have hn : ¬ ∀ j a, a ≤ r → f ∣ seedHasse j a (later i) :=
          fun hall => hfT (Finset.mem_filter.mpr ⟨hfD, hall⟩)
        push Not at hn
        obtain ⟨j, a, ha, hd⟩ := hn
        have hirr := (hD.factors f hfD).1
        obtain ⟨S, hG, hF, hC⟩ := proper_cover (irreducible_cut hirr hd)
          (own_J_le_B hirr.ne_zero) gt.jb (own_caps f) (P1_7_4_1_2.proof s (later i) hc j a)
        exact ⟨S, hG, fun k => (hF k).trans_eq (residual_tariff f s gt.jb k),
          fun z R hr => hC z R hr.1 (hr.2 j a ha)⟩)
    refine ⟨discard ∪ laterCover, ?_, ?_, ?_⟩
    · intro I hI
      exact (Finset.mem_union.mp hI).elim (hDiscardGeom I) (hLaterGeom I)
    · intro k old
      let w := fun j => max (old j) (introWeight s k j)
      let newCap := fun j => min (cap j) (degreeVector s j / (r+1))
      have hstep := tariff_step hT cap old s k hcap
      calc
        _ ≤ mass discard k + mass laterCover k := sum_union_le (fun I => sectionDegree I k) _ _
        _ ≤ (∑ f ∈ D \ T, factorTariff s k f) +
            (introAccount k is newCap w + weightedDegree w T) :=
          Nat.add_le_add (hDiscardCap k) (hLaterCap k w)
        _ = introAccount k is newCap w +
            ((∑ f ∈ D \ T, factorTariff s k f) + weightedDegree w T) := by ac_rfl
        _ ≤ introAccount k is newCap w + (weightedDegree old D + introJump cap old s k) :=
          Nat.add_le_add_left hstep _
        _ = _ := by
          change _ = (introJump cap old s k + introAccount k is newCap w) + weightedDegree old D
          ac_rfl
    · intro z R hder hq ⟨f, hf, hz⟩
      by_cases h : f ∈ T
      · obtain ⟨I, hI, hMark⟩ := hLater z R
          (fun l hl => hder l (List.mem_cons_of_mem _ hl)) hq ⟨f, h, hz⟩
        exact ⟨I, Finset.mem_union_right _ hI, hMark⟩
      · obtain ⟨I, hI, hMark⟩ := hDiscard f (Finset.mem_sdiff.mpr ⟨hf, h⟩) z R
          ⟨hz, hder i (List.mem_cons_self ..)⟩
        exact ⟨I, Finset.mem_union_left _ hI, hMark⟩

def Rows.fixedMarksOf {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) (G : ODE) : Finset K :=
  R.marks.filter (fun γ=>fixedAt G (R.family.scalar γ)=0)

def Rows.fixedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) : Finset K :=
  (univ : Finset (Fin sched.count)).biUnion (fun i=>
    R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation)

theorem Rows.mem_fixed_free {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin sched.count)
    (root : fixedAt (R.fixedFree i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨mark,root⟩)⟩

theorem Rows.mem_fixed_moving {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin sched.count)
    (root : fixedAt (R.fixedMoving i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨mark,root⟩)⟩

def Rows.Clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) (J : Ideal Ambient) : Prop :=
  ∀ i, ¬ fixedOn (R.fixedFree i).equation J ∧ ¬ fixedOn (R.fixedMoving i).equation J

private theorem Rows.fixed_of_not_clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    {J : Ideal Ambient} {γ : K} (mark : γ∈R.marks) (on : OnMark R.family J γ)
    (bad : ¬R.Clean J) : γ∈R.fixedMarks := by
  by_contra absent
  apply bad
  intro i
  constructor
  · intro h
    apply absent (R.mem_fixed_free mark i ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)
  · intro h
    apply absent (R.mem_fixed_moving mark i ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)

private theorem Rows.sections {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) :
    ∃ S : Finset (Ideal Ambient),SectionGeometry S ∧ Fits S initialCap ∧
      ∃ content : Seeds, content≠0 ∧ content.totalDegree≤(freeShape 0).U ∧
      ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨ ∃ J∈S,OnMark R.family J γ := by
  obtain ⟨a⟩ := strip (R.out.free_ne 0) (R.out.free_caps 0) (R.fixedFree 0)
  obtain ⟨A,hA,hcap,hroot⟩ := initial_factors a
  obtain ⟨S,geom,fit,cover⟩ := intro_components R.valid (pow_ne_zero _ R.out.helper_ne)
    (R.out.no_moving 0) (R.out.moving_caps 0) R.out.free
    (fun i=>⟨R.out.free_ne i,R.out.free_caps i⟩) introIndices A _ hA hcap
  refine ⟨S,geom,?_,a.content,a.content_ne,a.content_le,?_⟩
  · intro k
    simpa only [Plan.initialCap,weightedDegree,zero_mul,Finset.sum_const_zero,Nat.add_zero] using fit k (fun _=>0)
  · intro γ hγ
    obtain ⟨p,q⟩ := R.main_contact 0 γ hγ
    rcases a.covers _ _ (zero_of_contact p) with hs | hf | hp
    · exact Or.inr (Or.inl hs)
    · exact Or.inl (R.mem_fixed_free hγ 0 hf)
    · exact Or.inr (Or.inr (cover _ _ (fun i _ j r hr=>R.intro_tests i j r hr γ hγ)
        (zero_of_contact q) (hroot _ _ hp)))

structure Initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) where
  seed : SeedCover
  seed_cap : seed.curve.totalDegree ≤ initialCap 2
  seed_points : seed.points.card ≤ initialCap 3
  ordinates : Finset FX
  ordinate_cap : ordinates.card ≤ initialCap 0
  content : Seeds
  content_ne : content≠0
  content_cap : content.totalDegree≤(freeShape 0).U
  rankExit : Finset (Ideal Ambient)
  parents : Finset (Ideal Ambient)
  fits : Fits (rankExit∪parents) initialCap
  disjoint : Disjoint rankExit parents
  rank_geom : ∀ J∈rankExit,Active J ∧ ¬dual J
  parent_geom : ∀ J∈parents,Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J
  covers : ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨
    seed.Covers (M.label γ) ∨ atX (R.family.scalar γ)∈ordinates ∨
      (∃ J∈rankExit,OnMark R.family J γ) ∨ ∃ J∈parents,OnMark R.family J γ

/-- Form the initial affine section cover, remove fixed-factor marks, and
split the remaining active parents at the actual rank-exit index zero. -/
theorem Rows.initial_cover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) :
    Nonempty (Initial R) := by
  obtain ⟨S,geom,fit,content,cn,cc,cover⟩ := R.sections
  let noSeeds := S.filter (fun J=>sectionDegree J 0=0)
  let constY := S.filter (fun J=>0<sectionDegree J 0 ∧
    ¬Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let active := S.filter (fun J=>0<sectionDegree J 0 ∧
    Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let rank := active.filter (fun J=>R.Clean J ∧ ¬dual J)
  let parents := active.filter (fun J=>R.Clean J ∧ dual J)
  have geomActive (J : Ideal Ambient) (mem : J∈active) : Active J ∧ J.height=2 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,height,finite⟩ := geom J hin
    have small (k : Fin 4) := (length_le_mass hin k).trans_lt ((fit k).trans_lt (R.valid.initial_small k))
    exact ⟨⟨prime,dim,finite.seeds,finite.ordinate,finite.mixed,finite.jets,
      ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
  have seed_exists (J : Ideal Ambient) (mem : J∈noSeeds) :
      ∃ C : SeedCover,C.curve.totalDegree≤sectionDegree J 2 ∧ C.points.card≤sectionDegree J 3 ∧
        ∀ z T,OnJet J z T → C.Covers z := by
    obtain ⟨hin,zero⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,_,finite⟩ := geom J hin
    exact seed_projection J prime dim finite zero
  let seedImage (J : Ideal Ambient) : SeedCover :=
    if mem : J∈noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
  have seed_spec (J : Ideal Ambient) (mem : J∈noSeeds) :
      (seedImage J).curve.totalDegree≤sectionDegree J 2 ∧
        (seedImage J).points.card≤sectionDegree J 3 ∧
        ∀ z T,OnJet J z T → (seedImage J).Covers z := by
    simpa only [seedImage,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
  let onY (J : Ideal Ambient) :=
    (R.marks.filter (OnMark R.family J)).image fun γ=>atX (R.family.scalar γ)
  have ordinate_bound (J : Ideal Ambient) (mem : J∈constY) : (onY J).card≤sectionDegree J 0 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    apply le_trans (b:=1) _ seedPos
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hz
    exact ordinate_eq (geom J hin).1 ord (mem_filter.mp hγ).2 (mem_filter.mp hδ).2
  refine ⟨⟨joinCovers noSeeds seedImage,?_,?_,constY.biUnion onY,?_,content,cn,cc,
    rank,parents,?_,?_,?_,?_,?_⟩⟩
  · exact (joinCovers_degree _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 2).trans (fit 2)))
  · exact (joinCovers_points _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).2.1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 3).trans (fit 3)))
  · exact card_biUnion_le.trans ((sum_le_sum ordinate_bound).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 0).trans (fit 0)))
  · apply K1_14_2_2.fits_mono _ fit
    exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  · exact disjoint_left.mpr fun _ a b=>(mem_filter.mp a).2.2 (mem_filter.mp b).2.2
  · intro J mem
    exact ⟨(geomActive J (mem_filter.mp mem).1).1,(mem_filter.mp mem).2.2⟩
  · intro J mem
    obtain ⟨hin,c,d⟩ := mem_filter.mp mem
    obtain ⟨act,ht⟩ := geomActive J hin
    exact ⟨act,d,ht,c⟩
  · intro γ hγ
    rcases cover γ hγ with fixed | seed | ⟨J,hin,on⟩
    · exact Or.inl fixed
    · exact Or.inr (Or.inl seed)
    · by_cases z : sectionDegree J 0=0
      · have mem : J∈noSeeds := mem_filter.mpr ⟨hin,z⟩
        exact Or.inr (Or.inr (Or.inl (joinCovers_covers mem ((seed_spec J mem).2.2 _ _ on))))
      · by_cases ord : Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl)
        · have mem : J∈active := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          by_cases clean : R.Clean J
          · by_cases d : dual J
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
          · exact Or.inl (R.fixed_of_not_clean hγ on clean)
        · have mem : J∈constY := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
            mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))))

theorem Initial.rank_ode {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ∃ E : ODE, ODECaps E (mass ini.rankExit 2) (mass ini.rankExit 1) ∧
      ∀ γ∈R.marks,(∃ J∈ini.rankExit,OnMark R.family J γ) → fixedAt E (R.family.scalar γ)=0 := by
  obtain ⟨E,caps,roots⟩ := P1_7_4.rank_equation ini.rankExit ini.rank_geom le_rfl le_rfl
  refine ⟨E,caps,?_⟩
  rintro γ _ ⟨J,hJ,on⟩
  simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on (roots J hJ))




set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

open Finset Polynomial
open K1 (K I)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated evaluated_shape nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps Active dual mass mass_mono sectionDegree CutCover weight dot
  emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_3 (Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P1_7_4 (Mass massQ massQ_mono pairedCap)
open Checkpoint.LightPacketGeometry (Model Family OnMark OnSurface word contact_at_mark)
open HighCore82258_3 (envelope_caps)
open Checkpoint.LightPacketGeometry (proper_cut)
open scoped Classical BigOperators

def terminalCutoff : ℕ := terminalShape.m*179720-1
def TerminalFits (s : Shape) : Prop :=
  0<s.m ∧ s.B≤terminalShape.B ∧ s.J≤terminalShape.J ∧ s.U≤terminalShape.U
def TerminalPass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L) (J : Ideal Ambient) : Prop :=
  ∀ s, TerminalFits s → ∀ P∈evaluated Crt w s (s.m*179720-1),toJet P∈J

/-- A parent that fails any terminal bank provides a proper row inside
the single envelope used by the geometric cut bill. -/
theorem terminal_failure {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L)
    {J : Ideal Ambient} (failed : ¬ TerminalPass Crt w J) :
    ∃ (s : Shape) (P : Jet), 0<s.m ∧ P∈evaluated Crt w s (s.m*179720-1) ∧
      RowCaps P terminalShape ∧ toJet P∉J := by
  classical
  unfold TerminalPass at failed
  push Not at failed
  obtain ⟨s,⟨sm,sb,sj,su⟩,P,inside,proper⟩ := failed
  refine ⟨s,P,sm,inside,?_,proper⟩
  intro j i nz
  obtain ⟨b,v,u⟩ := evaluated_shape Crt w inside j i nz
  exact ⟨b.trans sb,v.trans sj,u.trans su⟩

def SurfacePass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L) (q : Surface) : Prop :=
  ∀ s, TerminalFits s → ∀ P∈evaluated Crt w s (s.m*179720-1),P∈q.asIdeal

theorem SurfacePass.original {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {w : I→L}
    {q : Surface} (pass : SurfacePass Crt w q) :
    ∀ P∈evaluated Crt w terminalShape terminalCutoff,P∈q.asIdeal :=
  pass terminalShape ⟨by decide,le_rfl,le_rfl,le_rfl⟩
def Initial.kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) :=
  ini.parents.filter (fun J=>∀ i : Fin sched.count,0 < i.val → i.val≤n → R.Passes i J)

theorem Initial.kept_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ini.kept 0=ini.parents := by
  ext J
  constructor
  · exact fun h=>(mem_filter.mp h).1
  · intro h
    apply mem_filter.mpr
    refine ⟨h,fun i pos zero=>?_⟩
    omega

theorem Initial.kept_anti {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    Antitone ini.kept := by
  intro m n le J mem
  obtain ⟨p,pass⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨p,fun i hi hm=>pass i hi (hm.trans le)⟩

theorem Initial.kept_geom {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {n : ℕ} {J : Ideal Ambient} (mem : J∈ini.kept n) :
    Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J :=
  ini.parent_geom J (mem_filter.mp mem).1

def Initial.final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    Finset (Ideal Ambient) :=
  (ini.kept sched.last).filter (TerminalPass Crt (word M))

def Initial.live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := if n<sched.count then ini.kept n else ini.final

def Initial.lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := ini.live n \ ini.live (n+1)

theorem Initial.live_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ini.live 0=ini.parents := by
  rw [Initial.live,ite_eq_left (Nat.zero_lt_succ _ : 0<sched.count),ini.kept_zero]

theorem Initial.next_sub {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<sched.count) : ini.live (i+1)⊆ini.live i := by
  by_cases hn : i+1<sched.count
  · simp only [Initial.live,ite_eq_left hi,ite_eq_left hn]
    exact ini.kept_anti (Nat.le_succ _)
  · have eq : i=sched.last := by
      change i < sched.last+1 at hi
      change ¬ i+1 < sched.last+1 at hn
      omega
    subst i
    have hnow : sched.last < sched.count := Nat.lt_succ_self _
    have hnext : ¬ sched.last+1 < sched.count := Nat.lt_irrefl _
    simpa only [Initial.live, ite_eq_left hnow, ite_eq_right hnext, Initial.final] using
      (filter_subset (TerminalPass Crt (word M)) (ini.kept sched.last))

theorem Initial.stage_mass {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (i : Fin sched.count) (hi : 0 < i.val) {n : ℕ} (step : i.val≤n) (k : Fin 4) :
    massQ (ini.kept n) k≤pairedCap (freeShape i) (movingShape i) (reserve i) true k := by
  have s := R.valid.free_ode_guard i
  have t := R.valid.moving_ode_guard i
  apply P1_7_4_2.proof (freeShape i) (movingShape i) (reserve i) true (R.out.free i)
    (R.out.helper^copies i) (R.valid.reserve_pos i hi) (R.valid.reserve_small i) s.small t.small
    (R.valid.free_seed_small i) (R.valid.moving_seed_small i) s.jb t.jb (R.out.free_ne i)
    (pow_ne_zero _ R.out.helper_ne) (R.out.free_caps i) (R.out.moving_caps i)
    (R.out.no_moving i) (R.fixedFree i) (R.fixedMoving i)
  · intro _ J mem
    exact (ini.kept_geom mem).2.1
  · intro J mem
    have geom := ini.kept_geom mem
    have pass := (mem_filter.mp mem).2 i hi step
    have clean := geom.2.2.2 i
    exact ⟨geom.1,pass.2.2,clean.1,clean.2,pass.1,pass.2.1⟩

/-- Every failing parent has a marked cutter with the exact stage envelope.
The terminal failure uses a row of the common full bank. -/
theorem Initial.marked_cutter {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal Ambient} (hi : i<sched.count) (mem : J∈ini.lost i) :
    ∃ C : Jet,RowCaps C (cutShape i) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  obtain ⟨prev,lost⟩ := mem_sdiff.mp mem
  rw [Initial.live,ite_eq_left hi] at prev
  by_cases hn : i+1<sched.count
  · let j : Fin sched.count := ⟨i+1,hn⟩
    have hf : ¬R.Passes j J := by
      intro p
      apply lost
      rw [Initial.live,ite_eq_left hn]
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp prev).1,?_⟩
      intro z hz ht
      by_cases same : z.val=i+1
      · exact (Fin.ext same : z=j) ▸ p
      · exact (mem_filter.mp prev).2 z hz (by omega)
    have geom := ini.kept_geom prev
    obtain ⟨C,cap,proper,zero⟩ := R.failed_cut j geom.1 geom.2.1 hf
    refine ⟨C,?_,proper,zero⟩
    rw [Plan.cutShape,dite_eq_left hn]
    exact envelope_caps (s:=stage j) (R.valid.free_ode_guard j).jb (R.valid.moving_ode_guard j).jb cap
  · have eq : i=sched.last := by
      change i < sched.last+1 at hi
      change ¬ i+1 < sched.last+1 at hn
      omega
    subst i
    have hf : ¬ TerminalPass Crt (word M) J := fun p =>
      by
        apply lost
        change J ∈ (if sched.last+1 < sched.count then ini.kept (sched.last+1) else ini.final)
        rw [ite_eq_right (Nat.lt_irrefl _)]
        exact mem_filter.mpr ⟨prev,p⟩
    obtain ⟨s,C,sm,inside,cap,proper⟩ := terminal_failure Crt (word M) hf
    have sized : RowCaps C (cutShape sched.last) := by
      simpa only [Plan.cutShape, dite_eq_right (Nat.lt_irrefl _)] using cap
    refine ⟨C,sized,proper,?_⟩
    intro γ hγ _
    apply zero_of_contact (r:=0)
    exact contact_at_mark R.family Crt noPole
      (fun δ hd=>residues δ (mem_filter.mp hd).1) inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<179720)) (by decide : 0<1)) γ hγ

theorem Initial.cutCover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} (hi : i<sched.count) :
    ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
  have oneCut (J : Ideal Ambient) (mem : J∈ini.lost i) :
      ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈R.marks,OnMark R.family J γ → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    obtain ⟨P,cap,proper,zero⟩ := ini.marked_cutter noPole residues hi mem
    have prev := (mem_sdiff.mp mem).1
    rw [Initial.live,ite_eq_left hi] at prev
    let sub := R.marks.filter (OnMark R.family J)
    let G : Family M sub :=
      ⟨R.family.scalar,fun γ hγ=>R.family.mark γ (mem_filter.mp hγ).1,
        R.family.distinct.mono (filter_subset _ _)⟩
    obtain ⟨C,cost,cover⟩ := proper_cut G (cutShape i) (cutShape_fit i)
      (ini.kept_geom prev).1 cap proper
      (fun γ hγ=>zero γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
    exact ⟨C,cost,fun γ hγ on=>cover γ (mem_filter.mpr ⟨hγ,on⟩) on⟩
  let C (J : Ideal Ambient) : CutCover :=
    if mem : J∈ini.lost i then Classical.choose (oneCut J mem) else emptyCut
  have spec (J : Ideal Ambient) (mem : J∈ini.lost i) :
      (∀ fee,(C J).cost fee≤dot (weight (cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈R.marks,OnMark R.family J γ → γ∈(C J).direct ∨ ∃ Q∈(C J).curves,OnMark R.family Q γ := by
    simpa only [C,dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
  refine ⟨joinCuts (ini.lost i) C,?_,?_⟩
  · intro fee
    exact (joinCuts_cost _ _ _).trans ((sum_le_sum fun J mem => (spec J mem).1 fee).trans_eq (sum_dot _ _))
  · rintro γ hγ ⟨J,mem,on⟩
    rcases (spec J mem).2 γ hγ on with point | ⟨Q,hQ,hmark⟩
    · exact Or.inl (mem_biUnion.mpr ⟨J,mem,point⟩)
    · exact Or.inr ⟨Q,mem_biUnion.mpr ⟨J,mem,hQ⟩,hmark⟩

theorem Initial.retained_or_lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {J : Ideal Ambient} (mem : J∈ini.parents) :
    J∈ini.final ∨ ∃ i<sched.count,J∈ini.lost i := by
  by_cases h : ∃ i<sched.count,J∈ini.lost i
  · exact Or.inr h
  · have alive : ∀ n≤sched.count,J∈ini.live n := by
      intro n hn
      induction n with
      | zero => exact ini.live_zero.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
    exact Or.inl (by simpa [Initial.live] using alive sched.count le_rfl)

theorem Initial.terminal_surfaces_with_origins {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S,∃ J∈ini.final,q.asIdeal=J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks,(∃ J∈ini.final,OnMark R.family J γ) → ∃ q∈S,OnSurface F q γ := by
  let geom (J : ini.final) := ini.kept_geom (mem_filter.mp J.property).1
  let surface (J : ini.final) := surfaceOf J.val (geom J).1.prime
  let S := ini.final.attach.image surface
  refine ⟨S,?_,?_,?_⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩ := mem_image.mp hq
    have hJ := geom J
    exact ⟨parent_of_dual hJ.1 hJ.2.2.1 hJ.2.1,(mem_filter.mp J.property).2⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩:=mem_image.mp hq
    exact ⟨J.val,J.property,rfl⟩
  · rintro γ _ ⟨J,hJ,on⟩
    let q : ini.final := ⟨J,hJ⟩
    refine ⟨surface q,mem_image.mpr ⟨q,mem_attach _ _,rfl⟩,?_⟩
    intro P mem
    rw [←K1_14_2.eval_toJet]
    exact RingHom.mem_ker.mp (on mem)


end
end Checkpoint.LightPacket
end Z6969Source0585


section Z6969Source0609
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Checkpoint.LightPacket
noncomputable section
variable {sched : Plan}

local notation "freeShape" => (Plan.freeShape sched)
local notation "movingShape" => (Plan.movingShape sched)
local notation "reserve" => (Plan.reserve sched)
local notation "initialCap" => (Plan.initialCap sched)
local notation "cutShape" => (Plan.cutShape sched)

open Finset Polynomial
open K1 (K)
open K1_14 (Jet atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass mass_mono weight dot CutCover emptyCut)
open P1_7_4 (Mass massQ massQ_mono dotQ pairedCap weightedBill bill_bound)
open Checkpoint.LightPacketGeometry (Model Family OnMark label_injective)
open scoped Classical BigOperators


local notation "initialMass" => (Plan.initialMass sched)
local notation "history" => (Plan.history sched)

theorem Initial.cap_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (n : ℕ) (k : Fin 4) : massQ (ini.kept n) k ≤ initialMass k := by
  exact (Nat.cast_le (α:=ℚ)).mpr ((mass_mono
    ((filter_subset _ _).trans subset_union_right) k).trans (ini.fits k))

theorem Initial.cap_kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<sched.count) (k : Fin 4) : massQ (ini.kept i) k≤history i k := by
  induction i with
  | zero => rw [R.valid.history_zero]; exact ini.cap_initial _ _
  | succ i ih =>
    have hl : i < sched.last := Nat.lt_of_succ_lt_succ hi
    have hstep := R.valid.history_step ⟨i,hl⟩ k
    dsimp only at hstep
    exact (le_min ((massQ_mono (ini.kept_anti (Nat.le_succ i)) k).trans (ih (by omega)))
      (ini.stage_mass ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k)).trans hstep

theorem Initial.cap_live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<sched.count) (k : Fin 4) : massQ (ini.live i) k≤history i k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_kept hi k

theorem Initial.live_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<sched.count) (k : Fin 4) : massQ (ini.live i) k ≤ initialMass k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_initial _ k


def cutWeight (s : Plan) (fee : Fin 3) (i : ℕ) : Mass :=
  fun k => weight (s.cutShape i) fee k

def seedLimit (s : Plan) : ℚ := weightedBill s.count ((cutWeight s) 0) s.history
def pointLimit (s : Plan) : ℚ := weightedBill s.count ((cutWeight s) 2) (fun _ => s.initialMass)
def initialSeedLimit (s : Plan) : ℕ := (K1.p+1)*s.initialCap 2+s.initialCap 3
def contentLimit (s : Plan) : ℕ := (K1.p+1)*(s.freeShape 0).U
def fixedLimit (s : Plan) (band : Band) : ℕ :=
  ∑ i : Fin s.count, (band.fixedFee (s.freeShape i).B (s.freeShape i).J +
    band.fixedFee (s.movingShape i).B (s.movingShape i).J)

local notation "cutWeight" => (cutWeight sched)
local notation "seedLimit" => (seedLimit sched)
local notation "pointLimit" => (pointLimit sched)
local notation "initialSeedLimit" => (initialSeedLimit sched)
local notation "contentLimit" => (contentLimit sched)

theorem Initial.ordinary_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)).card ≤ initialCap 0 := by
  apply (card_le_card_of_injOn (fun γ=>atX (R.family.scalar γ))
    (fun _ hγ=>(mem_filter.mp hγ).2) ?_).trans ini.ordinate_cap
  intro γ hγ δ hδ eq
  exact R.family.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1
    (K1_14_3.scalar_atX_injective eq)

theorem Initial.seed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))).card ≤ initialSeedLimit := by
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))) (label_injective M).injOn ini.seed
    (ini.seed_cap.trans_lt (R.valid.initial_small 2)) (fun _ hγ=>(mem_filter.mp hγ).2)
  exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.seed_cap) ini.seed_points)

theorem Initial.content_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤contentLimit := by
  let C : K1_14_3.SeedCover := ⟨ini.content,ini.content_ne,∅⟩
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)) (label_injective M).injOn C
    (ini.content_cap.trans_lt (R.valid.free_seed_small 0)) (fun _ hγ=>Or.inl (mem_filter.mp hγ).2)
  exact (by simpa only [C,card_empty,Nat.add_zero] using bound :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤(K1.p+1)*ini.content.totalDegree)
    |>.trans (Nat.mul_le_mul_left _ ini.content_cap)

theorem Rows.fixed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) (band : Band) (hi : M.overhead.toNat≤band.last) :
    R.fixedMarks.card≤(fixedLimit sched) band := by
  calc
    _ ≤ ∑ i : Fin sched.count, (R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation).card :=
      card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _=>(card_union_le _ _).trans (Nat.add_le_add
      (band.fixed_count R.family hi (R.valid.free_ode_guard i) _ (R.fixedFree i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2))
      (band.fixed_count R.family hi (R.valid.moving_ode_guard i) _ (R.fixedMoving i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2)))

structure CutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) where
  cover : ℕ→CutCover
  cost : ∀ i<sched.count,∀ fee,(cover i).cost fee ≤ dot (weight (cutShape i) fee) (mass (ini.lost i))
  covers : ∀ i<sched.count,∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) →
    γ∈(cover i).direct ∨ ∃ Q∈(cover i).curves,OnMark R.family Q γ

theorem Initial.cutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) : Nonempty (CutBooks ini) := by
  have pick (i : ℕ) : ∃ C : CutCover,i<sched.count →
      (∀ fee,C.cost fee ≤ dot (weight (cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    by_cases hi : i<sched.count
    · obtain ⟨C,cap,cover⟩ := ini.cutCover noPole residues hi
      exact ⟨C,fun _=>⟨cap,cover⟩⟩
    · exact ⟨emptyCut,fun h=>(hi h).elim⟩
  choose C hC using pick
  exact ⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩

theorem CutBooks.costQ {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) {i : ℕ} (hi : i<sched.count) (fee : Fin 3) :
    ((C.cover i).cost fee : ℚ)≤dotQ (cutWeight fee i) (massQ (ini.lost i)) := by
  have bound := (Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
  simpa only [Checkpoint.LightPacket.cutWeight,dotQ,dot,massQ,Nat.cast_sum,Nat.cast_mul] using bound

theorem CutBooks.seed_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) : (∑ i∈range sched.count,((C.cover i).cost 0 : ℚ))≤seedLimit :=
  (sum_le_sum fun _ h=>C.costQ (mem_range.mp h) 0).trans
    (bill_bound sched.count _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.cap_live hi))

def CutBooks.pointMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K := (range sched.count).biUnion fun i=>(C.cover i).direct

theorem CutBooks.point_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) : (C.pointMarks.card : ℚ) ≤ pointLimit := by
  calc
    _ ≤ ∑ i∈range sched.count,((C.cover i).cost 2 : ℚ) := by
      exact_mod_cast (show C.pointMarks.card ≤ ∑ i∈range sched.count,(C.cover i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range sched.count,dotQ (cutWeight 2 i) (massQ (ini.lost i)) :=
      sum_le_sum fun i h=>C.costQ (mem_range.mp h) 2
    _ ≤ _ := bill_bound sched.count _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.live_initial hi)

private def Initial.jointLive {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ℕ→Finset (Ideal Ambient)
  | 0 => ini.rankExit∪ini.parents
  | i+1 => ini.live i

private def Initial.jointLost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ℕ→Finset (Ideal Ambient)
  | 0 => ini.rankExit
  | i+1 => ini.lost i

/-- The rank exit and the seventeen cut bins spend a single weighted
history, starting from the mass of the initial proper cover. -/
theorem Initial.joint_bill_with_final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ ini.rankExit) + (∑ i∈range sched.count,dotQ (cut i) (massQ (ini.lost i))) +
      dotQ (P1_7_4.running (beforeCuts rank cut) (sched.count+1)) (massQ ini.final) ≤
      weightedBill (sched.count+1) (beforeCuts rank cut) (beforeCuts (initialMass) (history)) := by
  have bill := P1_7_4.bill_bound_with_final (sched.count+1) (beforeCuts rank cut) (beforeCuts (initialMass) (history))
    ini.jointLive ini.jointLost ?_ ?_ ?_
  · rw [sum_range_succ'] at bill
    have final : ini.jointLive (sched.count+1) = ini.final := by simp [Initial.jointLive,Initial.live]
    simp only [beforeCuts,Initial.jointLost,final] at bill
    linarith only [bill]
  · intro i hi
    cases i with
    | zero => simpa only [Initial.jointLive,ini.live_zero] using
        (subset_union_right : ini.parents⊆ ini.rankExit∪ini.parents)
    | succ i => exact ini.next_sub (by omega)
  · intro i hi
    cases i with
    | zero =>
      intro J mem
      apply mem_sdiff.mpr
      refine ⟨mem_union_left _ mem,?_⟩
      rw [Initial.jointLive,ini.live_zero]
      exact fun h=>(disjoint_left.mp ini.disjoint) mem h
    | succ i => exact subset_rfl
  · intro i hi k
    cases i with
    | zero => exact (Nat.cast_le (α:=ℚ)).mpr (ini.fits k)
    | succ i => exact ini.cap_live (by omega) k


theorem Initial.joint_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ ini.rankExit) + (∑ i∈range sched.count,dotQ (cut i) (massQ (ini.lost i))) ≤
      weightedBill (sched.count+1) (beforeCuts rank cut) (beforeCuts initialMass history) :=
  (le_add_of_nonneg_right (P1_7_4.final_credit_nonneg (sched.count+1) (beforeCuts rank cut) ini.final)).trans
    (ini.joint_bill_with_final rank cut)


end
end Checkpoint.LightPacket
end Z6969Source0609


section Z6969Source0610
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Checkpoint.LightPacket
noncomputable section

open Finset
open K1 (p)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass)
open P1_7_4 (Mass dotQ weightedBill running)

open scoped BigOperators

structure Pricing where
  tau : ℚ
  pivotScale : ℚ
  degreeRates : List ℕ
  heightRates : List ℕ
  retainedCredit : Fin 4 → ℕ
  fee : ℕ

namespace Pricing

def degreeRate (x : Pricing) (i : ℕ) : ℕ := x.degreeRates.getD i 0
def heightRate (x : Pricing) (i : ℕ) : ℕ := x.heightRates.getD i 0

def rankB (s : Plan) : ℕ := s.initialCap 2+2
def rankJ (s : Plan) : ℕ := s.initialCap 1+1
def pivot (x : Pricing) (s : Plan) : ℚ := min (x.pivotScale * rankJ s) (x.tau*rankB s)

def rankWeight (x : Pricing) (s : Plan) (b : Band) : Mass :=
  ![0,4*b.lambda*rankB s*x.tau+b.mu-4*b.lambda*x.pivot s,
    4*b.lambda*rankJ s*(1-x.tau)+rankB s,0]

def rankRound (x : Pricing) (s : Plan) (b : Band) : ℚ :=
  x.rankWeight s b 1 + 2*x.rankWeight s b 2 + 2*b.lambda*(x.pivot s)^2 + 1

def lossWeight (x : Pricing) (s : Plan) (i : ℕ) : Mass :=
  fun k => (x.degreeRate i : ℚ)*(cutWeight s) 0 i k+(x.heightRate i : ℚ)*(cutWeight s) 1 i k

def lossLimit (x : Pricing) (s : Plan) (b : Band) : ℚ :=
  weightedBill (s.count+1) (beforeCuts (x.rankWeight s b) (x.lossWeight s))
    (beforeCuts s.initialMass s.history)+(seedLimit s)+x.rankRound s b

def mainFee (x : Pricing) (s : Plan) (b : Band) : ℕ :=
  (x.lossLimit s b).ceil.toNat+(pointLimit s).ceil.toNat+(initialSeedLimit s)+s.initialCap 0+
    (fixedLimit s) b+(contentLimit s)

def charge (x : Pricing) (S : Finset (Ideal Ambient)) : ℕ :=
  ∑ k : Fin 4, x.retainedCredit k * mass S k

private def heightTerms (b : Band) (a : ℕ) : List ℚ :=
  (List.range 80).map (fun i : ℕ =>
    let g := i+1
    max 0 (1-(a : ℚ)*(g : ℚ)/((p+1 : ℕ) : ℚ))*b.curveUnit g)

def heightBound (b : Band) (a : ℕ) : ℚ := (heightTerms b a).foldr max 0

private theorem le_max_fold {q : ℚ} {terms : List ℚ} (mem : q∈terms) :
    q ≤ terms.foldr max 0 := by
  induction terms with
  | nil => simp at mem
  | cons a rest ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with eq | h
    · exact eq.symm ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem height_spec (b : Band) (a g : ℕ) (pos : 0<g) (small : g≤80) :
    max 0 (1-(a : ℚ)*g/((p+1 : ℕ) : ℚ))*b.curveUnit g ≤ heightBound b a := by
  apply le_max_fold
  unfold heightTerms
  apply List.mem_map.mpr
  refine ⟨g-1,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.sub_add_cancel (by omega : 1≤g)]

/-- These are closed arithmetic checks of the saved schedule, not geometric conditions. -/
structure Valid (x : Pricing) (s : Plan) (b : Band) : Prop where
  seed_limit_small : (seedLimit s) < (p : ℚ)
  tau_nonneg : 0 ≤ x.tau
  tau_le_one : x.tau ≤ 1
  rank_guard : rankB s<p ∧ 0≤x.rankWeight s b 1 ∧ 0≤x.rankWeight s b 2
  rates : ∀ i : Fin s.count,
    ((p+1 : ℕ) : ℚ)/81 ≤ (x.degreeRate i.val : ℚ) ∧
      min (seedLimit s) (dotQ ((cutWeight s) 0 i.val) (s.history i.val)) ≤ (x.degreeRate i.val : ℚ) ∧
      heightBound b (x.degreeRate i.val) ≤ (x.heightRate i.val : ℚ)
  retained : ∀ k, (x.retainedCredit k : ℚ) ≤
    running (beforeCuts (x.rankWeight s b) (x.lossWeight s)) (s.count+1) k
  fee_bound : x.mainFee s b ≤ x.fee

theorem Valid.rate_spec {x s b} (v : Valid x s b) {i : ℕ} (hi : i<s.count) :
    b.RateOK (x.degreeRate i) (x.heightRate i) ∧
      min (seedLimit s) (dotQ ((cutWeight s) 0 i) (s.history i)) ≤ x.degreeRate i := by
  obtain ⟨base,degree,height⟩ := v.rates ⟨i,hi⟩
  exact ⟨⟨base,Nat.cast_nonneg _,fun g hp hg => (height_spec b _ g hp hg).trans height⟩,degree⟩

end Pricing

end
end Checkpoint.LightPacket
end Z6969Source0610


section Z6969Source0612
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Checkpoint.LightPacket
noncomputable section

variable {sched : Plan} {band : Band} {price : Pricing}

local notation "freeShape" => (Plan.freeShape sched)
local notation "movingShape" => (Plan.movingShape sched)
local notation "initialCap" => (Plan.initialCap sched)
local notation "history" => (Plan.history sched)
local notation "cutWeight" => (cutWeight sched)
local notation "seedLimit" => (seedLimit sched)
local notation "pointLimit" => (pointLimit sched)
local notation "initialSeedLimit" => (initialSeedLimit sched)
local notation "contentLimit" => (contentLimit sched)
local notation "rankB" => (Pricing.rankB sched)
local notation "rankJ" => (Pricing.rankJ sched)
local notation "rankWeight" => (Pricing.rankWeight price sched band)
local notation "rankRound" => (Pricing.rankRound price sched band)
local notation "lossWeight" => (Pricing.lossWeight price sched)
local notation "degreeRate" => (Pricing.degreeRate price)
local notation "heightRate" => (Pricing.heightRate price)
local notation "lossLimit" => (Pricing.lossLimit price sched band)
local notation "mainFee" => (Pricing.mainFee price sched band)
local notation "retainedCharge" => (Pricing.charge price)
local notation "tau" => (Pricing.tau price)
local notation "pivot" => (Pricing.pivot price sched)
local notation "lambda" => (Band.lambda band)
local notation "mu" => (Band.mu band)

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient ODE)
open K1_14_2_2 (mass mass_mono ODECaps)
open K1_14_3 (Surface Parent)
open P1_7_4 (ODEGuard Mass massQ dotQ dotQ_mono_mass massQ_mono dotQ_scale_add)
open HighCore82268JointRank (fixed_fee_linear)
open Checkpoint.LightPacketGeometry (Model Family OnMark OnSurface word)
open P1_7_4_3 (mix)
open scoped Classical BigOperators
open Checkpoint.LightPacketRates (curveMarks mem_curveMarks)
def Initial.rankMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>∃ J∈ini.rankExit,OnMark R.family J γ)
theorem Initial.rank_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) (checked : price.Valid sched band) (hi : M.overhead.toNat≤band.last) :
    (ini.rankMarks.card : ℚ)≤dotQ rankWeight (massQ ini.rankExit)+rankRound := by
  let S := ini.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E,caps,roots⟩ := ini.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ initialCap k :=
    (mass_mono (subset_union_left : S⊆ini.rankExit∪ini.parents) k).trans (ini.fits k)
  have hBm : B≤mass S 2+2 := max_le (by omega) (by omega)
  have hJm : J≤mass S 1+1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B≤rankB := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ : J≤rankJ := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
  have hB2 : 2≤B := le_max_left _ _
  have hJ1 : 1≤J := le_max_left _ _
  have hJB : J≤B := max_le (by omega) (min_le_right _ _)
  have degree : E.natDegree≤B := by
    have top : E.coeff E.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr caps.1
    have hn : (E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree≠0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr top
    exact (Nat.le_add_left _ _).trans ((caps.2.2 _ _ hn).trans (le_max_right _ _))
  have ocaps : ODECaps E B J := ⟨caps.1,(le_min caps.2.1 degree).trans (le_max_right _ _),
    fun j i hz => (caps.2.2 j i hz).trans (le_max_right _ _)⟩
  obtain ⟨small,cJ,cB⟩ := checked.rank_guard
  have guard : ODEGuard B J := ⟨hB2,hJ1,hJB,hB.trans_lt small⟩
  have count : ini.rankMarks.card≤band.fixedFee B J :=
    band.fixed_count R.family hi guard E ocaps (filter_subset _ _)
      (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := fixed_fee_linear lambda mu tau pivot band.lambda_nonneg band.mu_nonneg
    checked.tau_nonneg checked.tau_le_one hJB hB hJ
  have fee : (band.fixedFee B J : ℚ) ≤
      rankWeight 1 * J + rankWeight 2 * B + 2*lambda*pivot^2+1 := by
    rw [band.fixedFee_eq]
    exact lin
  have hJq : (J : ℚ)≤(mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ)≤(mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ rankWeight (massQ ini.rankExit) =
      rankWeight 1 * (mass S 1 : ℚ)+rankWeight 2 * (mass S 2 : ℚ) := by
    simp [dotQ,Pricing.rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,Pricing.rankRound]
  linarith only [hjfee,hbfee]
private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ)≤q) : a≤q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem CutBooks.curve_bin_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) (checked : price.Valid sched band) (hiM : M.overhead.toNat≤band.last) {i : ℕ} (hi : i<sched.count) :
    ((curveMarks R.family (C.cover i)).card : ℚ)≤
      dotQ (lossWeight i) (massQ (ini.lost i))+((C.cover i).cost 0 : ℚ) := by
  have global : ((C.cover i).cost 0 : ℚ)≤seedLimit :=
    (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
      (mem_range.mpr hi)).trans C.seed_bill
  have localCap : ((C.cover i).cost 0 : ℚ)≤ dotQ (cutWeight 0 i) (history i) :=
    (C.costQ hi 0).trans (dotQ_mono_mass (fun _=>Nat.cast_nonneg _)
      (fun k=>(massQ_mono sdiff_subset k).trans (ini.cap_live hi k)))
  have prime : (C.cover i).cost 0 < p := by exact_mod_cast global.trans_lt checked.seed_limit_small
  obtain ⟨ok,degree⟩ := checked.rate_spec hi
  have count := band.curve_count R.family hiM ok (C.cover i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  calc
    _ ≤ (degreeRate i : ℚ)*((C.cover i).cost 0 : ℚ) +
          (heightRate i : ℚ)*((C.cover i).cost 1 : ℚ)+((C.cover i).cost 0 : ℚ) := count
    _ ≤ (degreeRate i : ℚ)*dotQ (cutWeight 0 i) (massQ (ini.lost i)) +
          (heightRate i : ℚ)*dotQ (cutWeight 1 i) (massQ (ini.lost i)) +
          ((C.cover i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.costQ hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (C.costQ hi 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl
def CutBooks.lossMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R} (C : CutBooks ini) :
    Finset K := ini.rankMarks ∪ (range sched.count).biUnion (fun i=>curveMarks R.family (C.cover i))
theorem retainedCharge_cast_le (checked : price.Valid sched band) (S : Finset (Ideal Ambient)) :
    (retainedCharge S : ℚ) ≤
      dotQ (P1_7_4.running (beforeCuts rankWeight lossWeight) (sched.count+1)) (massQ S) := by
  unfold Pricing.charge dotQ massQ
  push_cast
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
    (checked.retained k) (Nat.cast_nonneg _))

theorem CutBooks.loss_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) (checked : price.Valid sched band) (hi : M.overhead.toNat≤band.last) : C.lossMarks.card + retainedCharge ini.final ≤ (lossLimit).ceil.toNat := by
  apply card_round
  have cum : (C.lossMarks.card : ℚ) ≤ (ini.rankMarks.card : ℚ) +
      ∑ i∈range sched.count,((curveMarks R.family (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ ini.rankMarks.card +
      ∑ i∈range sched.count,(curveMarks R.family (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have sum_cuts := sum_le_sum (fun _ mem=>C.curve_bin_count checked hi (mem_range.mp mem))
    (s:=range sched.count)
  rw [sum_add_distrib] at sum_cuts
  have both := add_le_add (ini.rank_count checked hi) sum_cuts
  have joint := ini.joint_bill_with_final rankWeight lossWeight
  have seed := C.seed_bill
  have total := cum.trans both
  have retained := retainedCharge_cast_le checked ini.final
  push_cast
  unfold Pricing.lossLimit
  linarith only [total, joint, seed, retained]
def Initial.seedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))
def Initial.ordinateMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)
def Initial.contentMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)
def CutBooks.paid {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K :=
  (C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks) ∪ (R.fixedMarks ∪ ini.contentMarks)
theorem CutBooks.paid_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} {ini : Initial R}
    (C : CutBooks ini) (checked : price.Valid sched band) (hi : M.overhead.toNat≤band.last) : C.paid.card + retainedCharge ini.final ≤ mainFee := by
  have combined := card_union_le
    ((C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks)) (R.fixedMarks ∪ ini.contentMarks)
  have left := card_union_le (C.lossMarks ∪ C.pointMarks) (ini.seedMarks ∪ ini.ordinateMarks)
  have cuts := card_union_le C.lossMarks C.pointMarks
  have low := card_union_le ini.seedMarks ini.ordinateMarks
  have fixed := card_union_le R.fixedMarks ini.contentMarks
  have loss := C.loss_count checked hi
  have points := card_round C.point_bill
  have seeds : ini.seedMarks.card ≤ initialSeedLimit := ini.seed_count
  have ordinates : ini.ordinateMarks.card ≤ initialCap 0 := ini.ordinary_count
  have content : ini.contentMarks.card ≤ contentLimit := ini.content_count
  have fixedCard := R.fixed_count band hi
  unfold Pricing.mainFee CutBooks.paid
  omega
theorem Rows.main_prefix {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    (checked : price.Valid sched band) (hi : M.overhead.toNat≤band.last) (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (ini : Initial R) (C : CutBooks ini) (S : Finset Surface),
      C.paid.card + retainedCharge ini.final ≤ price.fee ∧
      (∀ k, massQ ini.final k ≤ history sched.last k) ∧
      (∀ q∈S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S, ∃ J∈ini.final, q.asIdeal = J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks, γ∈C.paid ∨ ∃ q∈S, OnSurface F q γ := by
  obtain ⟨ini⟩ := R.initial_cover
  obtain ⟨C⟩ := ini.cutBooks noPole residues
  obtain ⟨S, geom, origin, surface⟩ := ini.terminal_surfaces_with_origins
  refine ⟨ini, C, S, (C.paid_count checked hi).trans checked.fee_bound, ?_, geom, origin, ?_⟩
  intro k
  exact (massQ_mono (filter_subset _ _) k).trans (ini.cap_kept (Nat.lt_succ_self sched.last) k)
  intro γ hγ
  rcases ini.covers γ hγ with fixed | content | seed | ord | rank | ⟨J,mem,on⟩
  · exact Or.inl (mem_union_right _ (mem_union_left _ fixed))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,content⟩)))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγ,seed⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,ord⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hγ,rank⟩)))))
  · rcases ini.retained_or_lost mem with final | ⟨i,hi,lost⟩
    · exact Or.inr (surface γ hγ ⟨J,final,on⟩)
    · rcases C.covers i hi γ hγ ⟨J,lost,on⟩ with point | ⟨Q,hQ,hmark⟩
      · have mark : γ∈C.pointMarks := mem_biUnion.mpr ⟨i,mem_range.mpr hi,point⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ mark)))
      · have mark : γ∈(range sched.count).biUnion (fun i=>curveMarks R.family (C.cover i)) :=
          mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks (F:=R.family) hγ hQ hmark⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))

end
end Checkpoint.LightPacket
end Z6969Source0612

end Merged_CP_LightPacketCore

-- merge9 module CP_DirectionalPrice
section Merged_CP_DirectionalPrice

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

namespace Checkpoint.DirectionalPrice
noncomputable section
open Polynomial Finset
open K1 (K I node)
open K1_14 (L liftPoly)
open CurvatureSquares (Ordinate zView coeff_caps)
open Lower6960
open RetainedShortening (Word)
open RetainedCompression (atNode specialize MarkedFiber PureNodes)
open RescueGeometry (Model Family)
open scoped Polynomial

open CurvatureSquares (node_eval node_height node_ne root_count)
private abbrev embed := algebraMap K L
private theorem node_coefficient (P : Ordinate) (i : I) (j : ℕ) :
    ((atNode P i).coeff j).natDegree≤(zView P).natDegree := by
  rw [atNode,coeff_map,coe_evalRingHom]
  exact (CurvatureSquares.node_height ..).trans (coeff_caps P j).2
private theorem root_at_node {P : Ordinate} {z : L} {S : (Polynomial K)}
    (mark : MarkedFiber P z (liftPoly S)) (i : I) :
    ((atNode P i).map (evalRingHom z)).eval (embed (S.eval (node i)))=0 := by
  let x := embed (node i)
  have commute : (specialize P z).map (evalRingHom x)=(atNode P i).map (evalRingHom z) := by
    ext n
    simp only [specialize,atNode,x,coeff_map,coe_mapRingHom,coe_evalRingHom]
    exact (CurvatureSquares.node_eval (P.coeff n) (embed (node i)) z).symm
  have value : (liftPoly S).eval x=embed (S.eval (node i)) := by
    rw [liftPoly,show x=embed (node i) from rfl,Polynomial.eval_map_apply]
  have h := congrArg (Polynomial.eval x) mark.root
  have eq := Polynomial.eval_map_apply (f:=evalRingHom x)
    (p:=specialize P z) (x:=liftPoly S)
  rw [commute,coe_evalRingHom,value] at eq
  exact eq.trans (h.trans eval_zero)
private theorem pure_node_price {w s T} (W : Word 179720 133399 w s T)
    (z : K → L) (inj : Set.InjOn z (T:Set K)) (P : Ordinate) (irr : Irreducible P)
    (pos : 0<P.natDegree) (pure : PureNodes w P)
    (marks : ∀ γ∈T, MarkedFiber P (z γ) (liftPoly (s γ))) :
    T.card≤18*(zView P).natDegree+1 := by
  classical
  apply CurvatureVotes.minority_count W (by decide) (Or.inl (by decide))
  intro i
  let Q := atNode P i
  let a := Q.leadingCoeff
  let g := Q.eval (C (embed (w i)))
  have cn (j : ℕ) : (Q.coeff j).natDegree≤(zView P).natDegree := node_coefficient P i j
  have fits : g.natDegree≤(zView P).natDegree := by
    dsimp only [g]
    rw [eval_eq_sum,Polynomial.sum_def]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    rw [← C_pow]
    exact (natDegree_mul_C_le ..).trans (cn j)
  by_cases nonzero : g≠0
  · left
    apply (CurvatureSquares.root_count (inj.mono (filter_subset _ _)) g nonzero _).trans fits
    intro γ hγ
    obtain ⟨active,hit⟩ := mem_filter.mp hγ
    have hz := root_at_node (marks γ active) i
    have eq := Polynomial.eval_map_apply (f:=evalRingHom (z γ))
      (p:=Q) (x:=C (embed (w i)))
    rw [coe_evalRingHom,eval_C] at eq
    rw [hit] at hz
    exact eq.symm.trans hz
  · right
    have qn : Q≠0 := CurvatureSquares.node_ne P irr pos _
    have an : a≠0 := leadingCoeff_ne_zero.mpr qn
    apply (CurvatureSquares.root_count (inj.mono (filter_subset _ _)) a an _).trans
      (by simpa only [a,coeff_natDegree] using cn Q.natDegree)
    intro γ hγ
    obtain ⟨active,miss⟩ := mem_filter.mp hγ
    have hz := root_at_node (marks γ active) i
    have packed := pure i (not_ne_iff.mp nonzero)
    change Q=C a*(Polynomial.X-C (C (embed (w i))))^P.natDegree at packed
    change (Q.map (evalRingHom (z γ))).eval (embed ((s γ).eval (node i)))=0 at hz
    rw [packed,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
      eval_C,coe_evalRingHom,eval_C] at hz
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr (embed.injective.ne miss)))

end
end Checkpoint.DirectionalPrice

namespace Checkpoint.DirectionalPrice
open Polynomial Finset
open K1 (K I p)
open K1_14 (L liftPoly)
open Lower6960
open RetainedShortening (Word)
open RetainedCompression (Curve ordinate parameter view view_y view_z
  MarkedFiber no_zero_degree constant_price specialize height evaluate_view evaluate
  aggregate box_iff abscissa_le_height)
open Lower6960.Near6969Compression (escape heightCap proper_cut_price)
open RetainedLinear (GeometricallyLinear)
open CurvatureSquares (Ordinate zView xView ordEval)
open scoped Polynomial
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

abbrev agreement : ℕ := 179720
abbrev wordDegree : ℕ := 133399
abbrev rate := MarkedEvaluation.rate

private theorem rate_mono : Monotone rate := by
  intro e n le
  unfold rate MarkedEvaluation.rate
  exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 9 le) _) (Nat.sub_le_sub_right le 1))
    (Nat.mul_le_mul_left 2 le)) 1

private theorem vote_scale : CurvatureVotes.VoteScale agreement wordDegree 18 :=
  Or.inl (by decide +kernel)

private theorem word_roots {U : Finset K} (s : K → K[X]) (label : K → L) (Q : Ordinate)
    (H : ∀ γ∈U, MarkedFiber Q (label γ) (liftPoly (s γ))) :
    ∀ γ∈U, ordEval (label γ) ((s γ).map (algebraMap K L)) Q=0 := by
  intro γ hγ
  change Q.eval₂ (mapRingHom (evalRingHom (label γ))) (liftPoly (s γ))=0
  rw [← eval_map]
  exact (H γ hγ).root

theorem factor {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K → L) (inject : Function.Injective label)
    {Q : Ordinate} (ir : Irreducible Q) (n : ℕ) (lo : 3≤n) (hi : n<64)
    (degree : Q.natDegree≤n) (mark : ∀ γ∈T, MarkedFiber Q (label γ) (liftPoly (s γ))) :
    T.card≤rate n*(zView Q).natDegree+(n-1)*Q.natDegree := by
  classical
  rcases T.eq_empty_or_nonempty with empty | ⟨γ,hγ⟩
  · simp [empty]
  let q := view.symm Q
  let e := Q.natDegree
  let v := (zView Q).natDegree
  have qp : Irreducible q := (MulEquiv.irreducible_iff view.symm).mpr ir
  have y : q.degreeOf ordinate=e := by rw [← view_y, RingEquiv.apply_symm_apply]
  have z : q.degreeOf parameter=v := by rw [← view_z, RingEquiv.apply_symm_apply]
  have pos : 0<e := no_zero_degree (mark γ hγ)
  have tRate : 24≤rate n := (by decide : 24≤rate 3).trans (rate_mono lo)
  have vRate : 18≤rate n := (by decide : 18≤24).trans tRate
  have budget : e≤(n-1)*e := Nat.le_mul_of_pos_left _ (by omega)
  have inj : Set.InjOn label (T : Set K) := inject.injOn
  by_cases hv : v=0
  · have Sinj : Set.InjOn (fun x=>liftPoly (s x)) (T:Set K) :=
      (Polynomial.map_injective _ (algebraMap K L).injective).comp_injOn words.distinct
    exact (constant_price Q T label (fun x=>liftPoly (s x)) Sinj hv mark).trans
      (budget.trans (Nat.le_add_left ..))
  have roots := word_roots s label Q mark
  by_cases linear : e=1
  · have count := CurvatureSquares.irreducible_linear_node words (algebraMap K L) label inj
      (by decide) vote_scale Q ir linear roots
    exact count.trans (Nat.add_le_add (Nat.mul_le_mul_right _ vRate) (pos.trans_le budget))
  have el : 2≤e := by omega
  by_cases tall : heightCap e wordDegree < height wordDegree q
  · let param (j : T) := label j.val
    let root (j : T) := liftPoly (s j.val)
    have deg (j : T) : (root j).natDegree≤wordDegree := by
      simpa only [root,liftPoly,natDegree_map_eq_of_injective (algebraMap K L).injective]
        using words.degree j.val j.property
    have rootsF (j : T) : evaluate (param j) (root j) q=0 := by
      rw [evaluate_view,RingEquiv.apply_symm_apply]
      exact (mark j.val j.property).root
    obtain ⟨G,_,nondiv,box,_,rootsG⟩ :=
      escape param root wordDegree (by decide) deg q qp.ne_zero el y z rootsF tall
    have ⟨gy,gz⟩ := (box_iff _ _ _).mp box
    have price := proper_cut_price T label (fun j=>liftPoly (s j))
      inj q G qp nondiv pos y z gy gz (fun j hj=>rootsF ⟨j,hj⟩)
      (fun j hj=>rootsG ⟨j,hj⟩)
    have ceiling : 14*e≤rate n := by
      by_cases two : e=2
      · simpa only [two] using ((by decide : 28≤rate 3).trans (rate_mono lo))
      have three : 3≤e := by omega
      have ratio : 14*e≤rate e :=
        (by decide +kernel : ∀ i : Fin 64, 3 ≤ i.val → 14*i.val ≤ rate i.val)
          ⟨_,degree.trans_lt hi⟩ three
      exact ratio.trans (rate_mono degree)
    exact (price.trans (Nat.mul_le_mul_right _ ceiling)).trans (Nat.le_add_right ..)
  · have wt := Nat.le_of_not_gt tall
    by_cases two : e=2
    · have D : 2*(xView Q).natDegree<p := by
        have a := abscissa_le_height q wordDegree
        rw [RingEquiv.apply_symm_apply] at a
        exact (Nat.mul_le_mul_left 2 (a.trans wt)).trans_lt (by rw [two]; decide)
      have count := CurvatureSquares.degree_two_count words (algebraMap K L) label inj
        (by decide) vote_scale Q ir two D roots
      have add : 2≤(n-1)*e := el.trans budget
      exact count.trans (Nat.add_le_add
        (Nat.mul_le_mul_right _ (show max 8 18≤rate n from vRate)) add)
    have three : 3≤q.degreeOf ordinate := by rw [y]; omega
    have mark' (j : K) (hj : j ∈ T) : MarkedFiber (view q) (label j) (liftPoly (s j)) := by
      simpa only [q,RingEquiv.apply_symm_apply] using mark j hj
    have charge : T.card≤rate (q.degreeOf ordinate)*(q.degreeOf parameter)+
        (q.degreeOf ordinate-1)*q.degreeOf ordinate := by
      by_cases pure : GeometricallyLinear (view q)
      · have irr : Irreducible (view q) := (MulEquiv.irreducible_iff view).mpr qp
        have pos' : 0<(view q).natDegree := by rw [view_y];omega
        have nodes := RetainedLinear.pure_of_geometrically_linear w (view q) irr pos' pure
        have bound := pure_node_price words label inj (view q) irr pos' nodes mark'
        rw [view_z] at bound
        exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ((by decide : 18≤rate 3).trans (rate_mono three)))
          (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))))
      · exact MarkedEvaluation.nonlinear_near6969 wordDegree T label inject (fun j=>liftPoly (s j)) q qp three
          (Or.inr ⟨y.symm ▸ degree.trans_lt hi, by decide⟩) (Nat.pos_of_ne_zero (z.symm ▸ hv)) (y.symm ▸ wt) pure mark'
    rw [y,z] at charge
    exact charge.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (rate_mono degree))
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right degree 1)))

/-- The factored tariff for any integral retained ordinate, with no
dependency on how the marks or the integral equation were produced. -/
private theorem price {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K → L) (inject : Function.Injective label)
    (P : Ordinate) (pn : P≠0) (n B : ℕ) (lo : 3≤n) (hi : n<64)
    (degree : P.natDegree≤n) (bound : (zView P).natDegree≤B)
    (marks : ∀ γ∈T, MarkedFiber P (label γ) (liftPoly (s γ))) :
    T.card≤rate n*B+(n-1)*P.natDegree := by
  have chosen := aggregate P T label (fun j=>liftPoly (s j)) (rate n) (n-1) pn marks (by
    intro Q ir dvd U sub mark
    have W : Word agreement wordDegree w s U :=
      ⟨words.distinct.mono sub,fun j hj=>words.degree j (sub hj),fun j hj=>words.hits j (sub hj)⟩
    exact factor W label inject ir n lo hi ((natDegree_le_of_dvd dvd pn).trans degree) mark)
  exact chosen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)

end Checkpoint.DirectionalPrice

namespace Checkpoint.DirectionalPrice
open Finset Polynomial
open K1 (K p)
open K1_14 (FX L Seeds Equation liftPoly atX graphEval seedEmbedding)
open K1_14_2 (SeedField)
open KoalaRect (axisDegree axisDegree_le_iff)
open Lower6960.TerminalMarked (determinant det_axis)
open Lower6960.RetainedCompression (project incl specialize MarkedFiber integral_project_with_width)
open CurvatureSquares (Ordinate zView)
noncomputable section
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

def width (total u v:ℕ) := min (p*total) (u+p*v)
private abbrev graph : Seeds→+*FX[X] := (K1_14.frobeniusGraph (F:=FX) p).toRingHom

private theorem frob_total (Q:Seeds) : (graph Q).natDegree≤p*Q.totalDegree := by
  apply (MvPolynomial.natDegree_aeval_le_weightedTotalDegree ![Polynomial.X,Polynomial.X^p] Q).trans
  apply Finset.sup_le
  intro m hm
  have bound:=MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at bound
  simp only [Fin.sum_univ_two] at bound
  simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul]
  change m 0+m 1*2130706433 ≤ 2130706433*Q.totalDegree
  omega

private theorem coeff_cap {f:Equation} {total u v:ℕ} (t:∀i,(f.coeff i).totalDegree≤total)
    (h0:axisDegree f 0≤u) (h1:axisDegree f 1≤v) (i:ℕ) :
    ((project f).coeff i).natDegree≤width total u v := by
  change ((f.map graph).coeff i).natDegree≤_
  rw [coeff_map]
  exact le_min ((frob_total _).trans (Nat.mul_le_mul_left _ (t i)))
    (K1_14.frobeniusGraph_degree p u v _ ((axisDegree_le_iff ..).mp h0 i) ((axisDegree_le_iff ..).mp h1 i))

private theorem determinant_degree {f:Equation} (pos:0<f.natDegree) {w:ℕ}
    (cap:∀i,((project f).coeff i).natDegree≤w) :
    (graph (determinant f)).natDegree≤(2*f.natDegree-1)*w := by
  unfold determinant
  rw [←resultant_map_map]
  have hd j : ((f.derivative.map graph).coeff j).natDegree≤w := by
    rw [coeff_map,coeff_derivative,map_mul]
    have c:=cap (j+1)
    change ((f.map graph).coeff (j+1)).natDegree≤w at c
    rw [coeff_map] at c
    calc
      _ ≤ (graph (f.coeff (j+1))).natDegree+(graph ((j:Seeds)+1)).natDegree := natDegree_mul_le
      _ ≤ w+0 := Nat.add_le_add c (by simp)
      _ = _ := Nat.add_zero _
  have bh : ∀ j,((f.map graph).coeff j).natDegree≤w := cap
  apply (Polynomial.natDegree_resultant_le_of_coeff_natDegree_le _ _ _ _ w w bh hd).trans
  rw [←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem graph_eval (Q:Seeds) (z:K) : (graph Q).eval (seedEmbedding z)=graphEval z Q := by
  have eh : (evalRingHom (seedEmbedding z)).comp graph=graphEval z := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [graph,K1_14.frobeniusGraph,graphEval]
    · intro i;fin_cases i <;> simp [graph,K1_14.frobeniusGraph,graphEval]
  exact DFunLike.congr_fun eh Q

/-- The same physical parameter width pays for the determinant and the
good-label factor tariff. It can be certified either by the seeded
ordinate section or by the two separate rectangular witness bounds. -/
private theorem split {T:Finset K} (label:K→K) (s:K→K[X]) (inj:Set.InjOn label (T:Set K))
    {f:Equation} (pos:0<f.natDegree) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    {w:ℕ} (cap:∀i,((project f).coeff i).natDegree≤w)
    (small:(2*f.natDegree-1)*axisDegree f 0<p)
    (roots:∀γ∈T,(f.map (graphEval (label γ))).eval (atX (s γ))=0) :
    ∃ (S:Finset K) (P:Ordinate), S⊆T ∧ P≠0 ∧ P.natDegree=f.natDegree ∧
      (zView P).natDegree≤w ∧
      (∀γ∈S,MarkedFiber P (algebraMap K L (label γ)) (liftPoly (s γ))) ∧
      T.card≤(2*f.natDegree-1)*w+S.card := by
  classical
  let B:=T.filter (fun γ=>graphEval (label γ) (determinant f)=0)
  let S:=T\B
  have nz:determinant f≠0:=resultant_derivative_ne_zero_of_separable_map_fractionField f sep
  have ne:graph (determinant f)≠0:=K1_14.frobeniusGraph_ne_zero p (by decide) _ nz
    ((det_axis f 0).trans_lt small)
  have eq:(B.image (fun γ=>seedEmbedding (label γ))).card=B.card :=
    card_image_of_injOn (fun x hx y hy h=>inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 (seedEmbedding.injective h))
  have bad:B.card≤(2*f.natDegree-1)*w:=by
    rw [←eq]
    apply le_trans _ (determinant_degree pos cap)
    apply Polynomial.card_le_degree_of_subset_roots
    rintro _ hz
    obtain ⟨γ,hγ,rfl⟩:=mem_image.mp hz
    exact (mem_roots ne).mpr ((graph_eval _ _).trans (mem_filter.mp hγ).2)
  have axisSmall:axisDegree f 0<p:=
    (Nat.le_mul_of_pos_left _ (by omega : 0<2*f.natDegree-1)).trans_lt small
  have fn:f≠0:=by intro eq;simp [eq] at pos
  obtain ⟨d,P,dn,pn,de,wd,called⟩:=integral_project_with_width f fn axisSmall w cap
  refine ⟨S,P,sdiff_subset,pn,de,wd,?_,?_⟩
  · intro γ hγ
    have hT:γ∈T:=(mem_sdiff.mp hγ).1
    have safe:graphEval (label γ) (determinant f)≠0 := fun zero=>(mem_sdiff.mp hγ).2 (mem_filter.mpr ⟨hT,zero⟩)
    have full:=natDegree_map_eq_of_resultant_derivative_padded_ne_zero _ _ le_rfl safe
    have sg:=separable_map_of_resultant_derivative_padded_ne_zero _ _ le_rfl (by omega) safe
    have nz':incl d≠0:=(map_ne_zero_iff incl (IsFractionRing.injective (Polynomial L) FX)).mpr dn
    have eq:=called (label γ)
    refine ⟨?_,?_,?_⟩
    · rw [←natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial L) FX),eq,natDegree_C_mul nz',full,de]
    · rw [eq];exact sg.unit_mul (isUnit_C.mpr nz'.isUnit)
    · apply (IsFractionRing.injective (Polynomial L) FX)
      rw [← Polynomial.eval_map_apply,eq,map_zero,eval_mul,eval_C]
      exact mul_eq_zero.mpr (Or.inr (roots γ hT))
  · have partition:=card_sdiff_add_card_eq_card (show B⊆T from filter_subset ..)
    change T.card≤_+(T\B).card
    omega

end
end Checkpoint.DirectionalPrice


namespace Checkpoint.DirectionalPrice

open Finset Polynomial
open K1 (K I p)
open K1_14 (Equation Seeds L atMark atX graphEval)
open K1_14_2 (SeedField)
open K1_14_4 (seedDegree seedDegree_le_iff)
open KoalaRect (axisDegree axisDegree_le_iff)
open RetainedShortening (Word)
open scoped Polynomial

/-- The combined factor and discriminant charge for the same set of marks. -/
def localTariff (e v axis : ℕ) : ℕ :=
  (rate (max 3 e) + (2*e-1)) * min (p*v) (p*axis+v) + (max 3 e-1)*e

abbrev tariff (e v : ℕ) : ℕ := localTariff e v 3217

/-- Count all retained labels of the given separable equation. The integral
projection and its discriminant use the same minimum of the two widths. -/
theorem count_local {w : I → K} {s : K → K[X]} {Γ T : Finset K}
    (words : Word 179720 133399 w s Γ) (sub : T ⊆ Γ)
    (label : K → K) (injective : Function.Injective label)
    (f : Equation) (positive : 0 < f.natDegree) (degree : f.natDegree < 64)
    (separable : (f.map (algebraMap Seeds SeedField)).Separable)
    {v : ℕ} (total : seedDegree f ≤ v) (vbound : v ≤ 100000)
    {b : ℕ} (axis : axisDegree f 1 ≤ b) (roots : ∀ γ ∈ T, atMark f (label γ) (s γ) = 0) :
    T.card ≤ localTariff f.natDegree v b := by
  classical
  have coeffs : ∀ i, (f.coeff i).totalDegree ≤ v := (seedDegree_le_iff f v).mp total
  have axis0 : axisDegree f 0 ≤ v :=
    (axisDegree_le_iff f 0 v).mpr fun i =>
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans (coeffs i)
  have tame : (2*f.natDegree-1)*axisDegree f 0 < p :=
    (Nat.mul_le_mul (show 2*f.natDegree-1 ≤ 125 by omega) (axis0.trans vbound)).trans_lt
      (by decide : 125*100000 < p)
  have evals (γ : K) (hγ : γ ∈ T) : (f.map (graphEval (label γ))).eval (atX (s γ)) = 0 := by
    rw [eval_map]
    exact roots γ hγ
  obtain ⟨S,P,inside,pn,pe,wide,marks,covered⟩ :=
    split label s injective.injOn positive separable (coeff_cap coeffs axis0 axis) tame evals
  have subΓ := inside.trans sub
  have wordsS : Word 179720 133399 w s S :=
    ⟨words.distinct.mono subΓ, fun γ hγ => words.degree γ (subΓ hγ),
      fun γ hγ => words.hits γ (subΓ hγ)⟩
  let n := max 3 f.natDegree
  have legal : n < 64 := max_lt (by decide) degree
  have paid := price wordsS (fun γ => algebraMap K L (label γ))
    ((algebraMap K L).injective.comp injective) P pn n _ (le_max_left ..) legal
    (pe.le.trans (le_max_right ..)) wide marks
  rw [pe] at paid
  have width_eq : width v v b = min (p*v) (p*b+v) := by rw [width, add_comm v]
  refine covered.trans ((Nat.add_le_add_left paid _).trans_eq ?_)
  rw [localTariff, ← width_eq, Nat.add_mul]
  ac_rfl

theorem count {w : I → K} {s : K → K[X]} {Γ T : Finset K}
    (words : Word 179720 133399 w s Γ) (sub : T ⊆ Γ)
    (label : K → K) (injective : Function.Injective label)
    (f : Equation) (positive : 0 < f.natDegree) (degree : f.natDegree ≤ 24)
    (separable : (f.map (algebraMap Seeds SeedField)).Separable)
    {v : ℕ} (total : seedDegree f ≤ v) (vbound : v ≤ 6434)
    (axis : axisDegree f 1 ≤ 3217) (roots : ∀ γ ∈ T, atMark f (label γ) (s γ) = 0) :
    T.card ≤ tariff f.natDegree v :=
  count_local words sub label injective f positive (by omega) separable total (vbound.trans (by decide)) axis roots

def prefixFee : ℕ := 246191619405606575
def ordinateCredit : ℕ := 124918752822840
def seedCredit : ℕ := 1605290827928
def markAllowance : ℕ := 274779277239088019

/-- The directional retained tariff fits after both credits, through degree 24. -/
theorem budget {e v : ℕ} (positive : 0 < e) (degree : e ≤ 24) (vbound : v ≤ 6434) :
    prefixFee + (tariff e v - (ordinateCredit*e + seedCredit*v)) ≤ markAllowance := by
  by_cases low : v ≤ 3217
  · have bound : tariff e v ≤
        (rate (max 3 e) + (2*e-1)) * (p*v) + (max 3 e-1)*e :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _
    interval_cases e <;>
      norm_num [tariff, localTariff, rate, Lower6960.MarkedEvaluation.rate, K1.p, prefixFee, ordinateCredit,
        seedCredit, markAllowance] at bound ⊢ <;> omega
  · have bound : tariff e v ≤
        (rate (max 3 e) + (2*e-1)) * (p*3217+v) + (max 3 e-1)*e :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _
    interval_cases e <;>
      norm_num [tariff, localTariff, rate, Lower6960.MarkedEvaluation.rate, K1.p, prefixFee, ordinateCredit,
        seedCredit, markAllowance] at bound ⊢ <;> omega

#print axioms count
#print axioms budget

end Checkpoint.DirectionalPrice

end Merged_CP_DirectionalPrice

-- merge9 module Z6969FastHist
section Merged_Z6969FastHist
set_option Elab.async false
set_option autoImplicit false

namespace ZGen.Hist
open P1_7_4
open K1_14_2_2_4 (highCap highScale pairCap residualShape)

def qf (a : ℕ × ℕ) : ℚ := (a.1 : ℚ) / (a.2 : ℚ)

def fmax (a b : ℕ × ℕ) : ℕ × ℕ := cond (Nat.ble (Nat.mul b.1 a.2) (Nat.mul a.1 b.2)) a b
def fmin (a b : ℕ × ℕ) : ℕ × ℕ := cond (Nat.ble (Nat.mul a.1 b.2) (Nat.mul b.1 a.2)) a b

theorem fmax_eq (a b : ℕ × ℕ) : fmax a b = if b.1 * a.2 ≤ a.1 * b.2 then a else b := by
  unfold fmax
  by_cases h : b.1 * a.2 ≤ a.1 * b.2
  · simp [Nat.ble_eq, Nat.mul_eq, h]
  · simp [Nat.ble_eq, Nat.mul_eq, h]
theorem fmin_eq (a b : ℕ × ℕ) : fmin a b = if a.1 * b.2 ≤ b.1 * a.2 then a else b := by
  unfold fmin
  by_cases h : a.1 * b.2 ≤ b.1 * a.2
  · simp [Nat.ble_eq, Nat.mul_eq, h]
  · simp [Nat.ble_eq, Nat.mul_eq, h]

theorem qf_le {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) :
    qf a ≤ qf b ↔ a.1 * b.2 ≤ b.1 * a.2 := by
  unfold qf
  rw [div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl

theorem max_qf {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : max (qf a) (qf b) = qf (fmax a b) := by
  rw [fmax_eq]
  by_cases h : b.1 * a.2 ≤ a.1 * b.2
  · rw [if_pos h]; exact max_eq_left ((qf_le hb ha).2 h)
  · rw [if_neg h]; exact max_eq_right (((qf_le ha hb)).2 (by omega))

theorem min_qf {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : min (qf a) (qf b) = qf (fmin a b) := by
  rw [fmin_eq]
  by_cases h : a.1 * b.2 ≤ b.1 * a.2
  · rw [if_pos h]; exact min_eq_left ((qf_le ha hb).2 h)
  · rw [if_neg h]; exact min_eq_right ((qf_le hb ha).2 (by omega))

theorem fmax_pos {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (fmax a b).2 := by
  rw [fmax_eq]; split <;> assumption
theorem fmin_pos {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (fmin a b).2 := by
  rw [fmin_eq]; split <;> assumption

theorem foldl_max (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, 0 < x.2) (init : ℕ × ℕ) (hi : 0 < init.2) :
    L.foldl (fun acc x => max acc (qf x)) (qf init) = qf (L.foldl fmax init) ∧ 0 < (L.foldl fmax init).2 := by
  induction L generalizing init with
  | nil => exact ⟨rfl, hi⟩
  | cons x L ih =>
    have hx := hL x (by simp)
    simp only [List.foldl_cons]
    rw [max_qf hi hx]
    exact ih (fun y hy => hL y (by simp [hy])) _ (fmax_pos hi hx)

theorem foldl_min (L : List ℕ) (g : ℕ → ℚ) (f : ℕ → ℕ × ℕ) (hg : ∀ x ∈ L, g x = qf (f x))
    (hL : ∀ x ∈ L, 0 < (f x).2) (init : ℕ × ℕ) (hi : 0 < init.2) :
    L.foldl (fun acc x => min acc (g x)) (qf init) = qf (L.foldl (fun acc x => fmin acc (f x)) init) ∧
      0 < (L.foldl (fun acc x => fmin acc (f x)) init).2 := by
  induction L generalizing init with
  | nil => exact ⟨rfl, hi⟩
  | cons x L ih =>
    have hx := hL x (by simp)
    simp only [List.foldl_cons]
    rw [hg x (by simp), min_qf hi hx]
    exact ih (fun y hy => hg y (by simp [hy])) (fun y hy => hL y (by simp [hy])) _ (fmin_pos hi hx)

def hcF (x z : ℕ) (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => z
  | 1 => x
  | 2 => Nat.mul (Nat.mul 2 x) z
  | _ => Nat.mul x x

def hsF (r : ℕ) (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => r
  | 1 => r
  | _ => Nat.mul r r

def pcF (sB sJ sU tB tJ tU : ℕ) (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => Nat.sub (Nat.add (Nat.mul sB tJ) (Nat.mul tB sJ)) (Nat.mul sJ tJ)
  | 1 => Nat.add (Nat.mul sU tJ) (Nat.mul tU sJ)
  | 2 => Nat.add (Nat.mul sU tB) (Nat.mul tU sB)
  | _ => Nat.mul sU tU

theorem hcF_eq (x z : ℕ) (k : Fin 4) : hcF x z k = highCap x z k := by
  unfold hcF highCap; fin_cases k <;> rfl
theorem hsF_eq (r : ℕ) (k : Fin 4) : hsF r k = highScale r k := by
  unfold hsF highScale; fin_cases k <;> simp [Nat.mul_eq, pow_two]
theorem pcF_eq (s t : K1_14.Shape) (x z : ℕ) (k : Fin 4) :
    pcF (s.B - z) (min s.J (s.B - z)) (s.U - x) (t.B - z) (min t.J (t.B - z)) (t.U - x) k =
      pairCap (residualShape s x z) (residualShape t x z) k := by
  unfold pcF pairCap residualShape; fin_cases k <;> rfl

def sharedF (s t : K1_14.Shape) (x z r m : ℕ) (square : Bool) (k : Fin 4) : ℕ × ℕ :=
  let n := m + 1 - r
  let d := if (square || k == 3) = true then n ^ 2 else n
  (highCap x z k * d + highScale r k * pairCap (residualShape s x z) (residualShape t x z) k,
    highScale r k * d)

theorem highScale_pos {r : ℕ} (hr : 0 < r) (k : Fin 4) : 0 < highScale r k := by
  unfold highScale
  fin_cases k <;> simp [hr]

theorem shared_eq (s t : K1_14.Shape) (x z r m : ℕ) (square : Bool) (k : Fin 4) (hr : 0 < r) (hrm : r ≤ m) :
    sharedBound s t x z r m square k = qf (sharedF s t x z r m square k) ∧
      0 < (sharedF s t x z r m square k).2 := by
  have hs := highScale_pos hr k
  have hd : 0 < (if (square || k == 3) = true then (m + 1 - r) ^ 2 else m + 1 - r) := by
    split
    · exact pow_pos (by omega) _
    · omega
  refine ⟨?_, Nat.mul_pos hs hd⟩
  unfold sharedBound sharedF qf
  simp only
  rw [div_add_div _ _ (by exact_mod_cast hs.ne') (by exact_mod_cast hd.ne')]
  push_cast
  rfl

def cornerF (s t : K1_14.Shape) (r m : ℕ) (square : Bool) (k : Fin 4) : ℕ × ℕ :=
  let xs := [0, pairMinSeed s t]
  let zMax := pairMinOrdinate s t
  let zs := [0, zMax, min zMax (s.B - s.J), min zMax (t.B - t.J)]
  (xs.flatMap fun x => zs.map fun z => sharedF s t x z r m square k).foldl fmax (0, 1)

theorem corner_eq (s t : K1_14.Shape) (r m : ℕ) (square : Bool) (k : Fin 4) (hr : 0 < r) (hrm : r ≤ m) :
    cornerBound s t r m square k = qf (cornerF s t r m square k) ∧ 0 < (cornerF s t r m square k).2 := by
  unfold cornerBound cornerF
  simp only
  have h : ∀ x z, sharedBound s t x z r m square k = qf (sharedF s t x z r m square k) :=
    fun x z => (shared_eq s t x z r m square k hr hrm).1
  simp only [h]
  have e : (List.flatMap (fun x => List.map (fun z => qf (sharedF s t x z r m square k))
      [0, pairMinOrdinate s t, min (pairMinOrdinate s t) (s.B - s.J), min (pairMinOrdinate s t) (t.B - t.J)])
      [0, pairMinSeed s t]) =
      (List.flatMap (fun x => List.map (fun z => sharedF s t x z r m square k)
      [0, pairMinOrdinate s t, min (pairMinOrdinate s t) (s.B - s.J), min (pairMinOrdinate s t) (t.B - t.J)])
      [0, pairMinSeed s t]).map qf := by
    simp [List.map_flatMap, List.map_map, Function.comp_def]
  rw [e, List.foldl_map]
  have := foldl_max (List.flatMap (fun x => List.map (fun z => sharedF s t x z r m square k)
      [0, pairMinOrdinate s t, min (pairMinOrdinate s t) (s.B - s.J), min (pairMinOrdinate s t) (t.B - t.J)])
      [0, pairMinSeed s t]) (by
        intro y hy
        simp only [List.mem_flatMap, List.mem_map] at hy
        obtain ⟨x, _, z, _, rfl⟩ := hy
        exact (shared_eq s t x z r m square k hr hrm).2) (0, 1) (by decide)
  have h0 : (0 : ℚ) = qf (0, 1) := by simp [qf]
  rw [h0]
  exact this

def pairedF (s t : K1_14.Shape) (reserve : ℕ) (square : Bool) (k : Fin 4) : ℕ × ℕ :=
  let m := reserve + 1
  (List.range m).foldl (fun a r => fmin a (cornerF s t (r + 1) m square k)) (cornerF s t 1 m square k)

theorem paired_eq (s t : K1_14.Shape) (reserve : ℕ) (square : Bool) (k : Fin 4) :
    pairedCap s t reserve square k = qf (pairedF s t reserve square k) ∧ 0 < (pairedF s t reserve square k).2 := by
  unfold pairedCap pairedF
  simp only
  have h1 := corner_eq s t 1 (reserve + 1) square k (by omega) (by omega)
  rw [h1.1]
  exact foldl_min (List.range (reserve + 1)) (fun r => cornerBound s t (r + 1) (reserve + 1) square k)
    (fun r => cornerF s t (r + 1) (reserve + 1) square k)
    (fun r hr => (corner_eq s t (r + 1) (reserve + 1) square k (by omega) (by simp at hr; omega)).1)
    (fun r hr => (corner_eq s t (r + 1) (reserve + 1) square k (by omega) (by simp at hr; omega)).2)
    _ h1.2



def dF (sq : Bool) (k : Fin 4) (m r : ℕ) : ℕ :=
  let n := Nat.sub (Nat.add m 1) r
  cond (sq || Nat.beq k.val 3) (Nat.mul n n) n

theorem dF_eq (sq : Bool) (k : Fin 4) (m r : ℕ) :
    dF sq k m r = if (sq || k == 3) = true then (m + 1 - r) ^ 2 else m + 1 - r := by
  unfold dF
  cases sq <;> fin_cases k <;> simp [pow_two]

def cornerList (s t : K1_14.Shape) (k : Fin 4) : List (ℕ × ℕ) :=
  [0, Nat.min s.U t.U].flatMap fun x =>
    [0, Nat.min s.B t.B, Nat.min (Nat.min s.B t.B) (Nat.sub s.B s.J), Nat.min (Nat.min s.B t.B) (Nat.sub t.B t.J)].map fun z =>
      (hcF x z k, pcF (Nat.sub s.B z) (Nat.min s.J (Nat.sub s.B z)) (Nat.sub s.U x)
        (Nat.sub t.B z) (Nat.min t.J (Nat.sub t.B z)) (Nat.sub t.U x) k)

def cornerG (cs : List (ℕ × ℕ)) (hs d : ℕ) : ℕ × ℕ :=
  (cs.map fun c => (Nat.add (Nat.mul c.1 d) (Nat.mul hs c.2), Nat.mul hs d)).foldl fmax (0, 1)

theorem cornerG_eq (s t : K1_14.Shape) (r m : ℕ) (sq : Bool) (k : Fin 4) :
    cornerG (cornerList s t k) (hsF r k) (dF sq k m r) = cornerF s t r m sq k := by
  unfold cornerG cornerList cornerF
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  have h : ∀ x z, (Nat.add (Nat.mul (hcF x z k) (dF sq k m r))
      (Nat.mul (hsF r k) (pcF (Nat.sub s.B z) (Nat.min s.J (Nat.sub s.B z)) (Nat.sub s.U x)
        (Nat.sub t.B z) (Nat.min t.J (Nat.sub t.B z)) (Nat.sub t.U x) k)), Nat.mul (hsF r k) (dF sq k m r))
      = sharedF s t x z r m sq k := by
    intro x z
    unfold sharedF
    rw [dF_eq, hcF_eq, hsF_eq, ← pcF_eq]
    rfl
  simp only [h]
  rfl

def pairedG (s t : K1_14.Shape) (reserve : ℕ) (sq : Bool) (k : Fin 4) : ℕ × ℕ :=
  let m := reserve + 1
  let cs := cornerList s t k
  (List.range m).foldl (fun a r => fmin a (cornerG cs (hsF (r + 1) k) (dF sq k m (r + 1))))
    (cornerG cs (hsF 1 k) (dF sq k m 1))

theorem pairedG_eq (s t : K1_14.Shape) (reserve : ℕ) (sq : Bool) (k : Fin 4) :
    pairedG s t reserve sq k = pairedF s t reserve sq k := by
  unfold pairedG pairedF
  simp only [cornerG_eq]

private theorem foldMin_le_start (rows : List ℕ) (cost : ℕ → ℚ) (a : ℚ) :
    rows.foldl (fun acc r => min acc (cost r)) a ≤ a := by
  induction rows generalizing a with
  | nil => exact le_rfl
  | cons r rows ih => exact (ih _).trans (min_le_left _ _)

private theorem foldMin_le_member (rows : List ℕ) (cost : ℕ → ℚ) (a : ℚ) {r : ℕ}
    (hr : r ∈ rows) : rows.foldl (fun acc j => min acc (cost j)) a ≤ cost r := by
  induction rows generalizing a with
  | nil => simp at hr
  | cons j rows ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (foldMin_le_start rows cost _).trans (min_le_right _ _)
    · exact ih _ hr

private def lePair (a b : ℕ × ℕ) : Bool :=
  Nat.ble (Nat.mul a.1 b.2) (Nat.mul b.1 a.2)

private theorem lePair_sound {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2)
    (h : lePair a b = true) : qf a ≤ qf b :=
  (qf_le ha hb).2 (Nat.le_of_ble_eq_true h)

/-- Propose a split by comparing the two costs at the midpoint. -/
private def chooseSplit (cost : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if Nat.ble hi lo then lo
    else
      let mid := Nat.div (Nat.add lo hi) 2
      if lePair (cost mid) (cost (mid + 1)) then chooseSplit cost fuel lo mid
      else chooseSplit cost fuel (mid + 1) hi

private def splitOK (cost : ℕ → ℕ × ℕ) (m : ℕ) (ceiling : ℕ × ℕ) : Bool :=
  let r := chooseSplit cost 16 0 (m - 1)
  (Nat.blt r m && lePair (cost r) ceiling) ||
    (List.range m).any (fun r => lePair (cost r) ceiling)

private theorem splitOK_witness {cost : ℕ → ℕ × ℕ} {m : ℕ} {ceiling : ℕ × ℕ}
    (h : splitOK cost m ceiling = true) :
    ∃ r, r < m ∧ lePair (cost r) ceiling = true := by
  unfold splitOK at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have ⟨hr, hc⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_, by simpa only [Nat.blt_eq] using hr, hc⟩
  · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    exact ⟨r, List.mem_range.mp hr, h⟩

private def splitCost (s t : K1_14.Shape) (m : ℕ) (square : Bool) (k : Fin 4)
    (r : ℕ) : ℕ × ℕ :=
  cornerG (cornerList s t k) (hsF (r + 1) k) (dF square k m (r + 1))

private theorem paired_le_split (s t : K1_14.Shape) (reserve : ℕ) (square : Bool) (k : Fin 4)
    {r : ℕ} (hr : r < reserve + 1) {ceiling : ℕ × ℕ} (hc : 0 < ceiling.2)
    (h : lePair (splitCost s t (reserve + 1) square k r) ceiling = true) :
    pairedCap s t reserve square k ≤ qf ceiling := by
  unfold splitCost at h
  rw [cornerG_eq] at h
  obtain ⟨he, hd⟩ := corner_eq s t (r + 1) (reserve + 1) square k (by omega) (by omega)
  have hm : pairedCap s t reserve square k ≤ cornerBound s t (r + 1) (reserve + 1) square k :=
    foldMin_le_member (List.range (reserve + 1)) (fun j => cornerBound s t (j+1) (reserve+1) square k)
      (cornerBound s t 1 (reserve+1) square k) (List.mem_range.mpr hr)
  rw [he] at hm
  exact hm.trans (lePair_sound hd hc h)

open Lower6960.Prefix6969Main in
/-- A history entry bounds the previous entry or a single reserve split. -/
def histOKUsing (s : Plan) (hints : Array ℕ) : Bool :=
  (List.finRange s.last).all fun i =>
    (List.finRange 4).all fun k =>
      let j : Fin s.count := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      let h := s.history i.val k
      let h' := s.history (i.val + 1) k
      let ceiling := (h'.num.toNat, h'.den)
      decide (0 ≤ h.num) && decide (0 ≤ h'.num) &&
        (lePair (h.num.toNat, h.den) ceiling ||
          (let m := s.reserve j + 1
           let cost := splitCost (s.freeShape j) (s.movingShape j) m true k
           let r := hints[4 * i.val + k.val]?.getD m
           (Nat.blt r m && lePair (cost r) ceiling) || splitOK cost m ceiling))

theorem rat_eq_qf (h : ℚ) (hn : 0 ≤ h.num) : h = qf (h.num.toNat, h.den) := by
  unfold qf
  simp only
  have : ((h.num.toNat : ℕ) : ℚ) = (h.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [this]
  exact (Rat.num_div_den h).symm

open Lower6960.Prefix6969Main in
theorem history_step_of_fast_using (s : Plan) (hints : Array ℕ)
    (h : histOKUsing s hints = true) :
    ∀ (i : Fin s.last) (k : Fin 4),
      let j : Fin s.count := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      min (s.history i.val k)
        (pairedCap (s.freeShape j) (s.movingShape j) (s.reserve j) true k) ≤
          s.history (i.val + 1) k := by
  intro i k j
  unfold histOKUsing at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_finRange i)
  rw [List.all_eq_true] at h1
  have h2 := h1 k (List.mem_finRange k)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨hn, hn'⟩, check⟩ := h2
  rw [rat_eq_qf _ hn']
  rcases Bool.or_eq_true_iff.mp check with first | split
  · apply (min_le_left _ _).trans
    rw [rat_eq_qf _ hn]
    exact lePair_sound (Rat.den_pos _) (Rat.den_pos _) first
  · rcases Bool.or_eq_true_iff.mp split with hint | fallback
    · have ⟨hr, pass⟩ := Bool.and_eq_true_iff.mp hint
      have hr' := Nat.le_of_ble_eq_true hr
      exact (min_le_right _ _).trans (paired_le_split (s.freeShape j) (s.movingShape j) (s.reserve j) true k hr' (Rat.den_pos _) pass)
    · obtain ⟨r, hr, pass⟩ := splitOK_witness fallback
      exact (min_le_right _ _).trans (paired_le_split (s.freeShape j) (s.movingShape j) (s.reserve j) true k hr (Rat.den_pos _) pass)

open Lower6960.Prefix6969Main in
abbrev histOK (s : Plan) : Bool := histOKUsing s #[]

open Lower6960.Prefix6969Main in
theorem history_step_of_fast (s : Plan) (h : histOK s = true) :
    ∀ (i : Fin s.last) (k : Fin 4),
      let j : Fin s.count := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      min (s.history i.val k)
        (pairedCap (s.freeShape j) (s.movingShape j) (s.reserve j) true k) ≤
          s.history (i.val + 1) k :=
  history_step_of_fast_using s #[] h

end ZGen.Hist

end Merged_Z6969FastHist

-- merge9 module CP_LightPacket
section Merged_CP_LightPacket

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.LightPacket
noncomputable section
open Finset Polynomial
open K1 (K I)
open K1_14 (Jet Equation atMark jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active dual fixedOn orderOn mass)
open K1_14_2_2_2_1 (jetDegree)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6975.AxisProjection (ambientPoint ambient_mem RowAxisBound)
open Lower6960.Prefix6969Main (Plan)
open LightPacketGeometry
open Lower6960.PrefixRows (Common)
open Research6966
open Research6969.JointProjection (Product)
open scoped Classical

def plan : Plan where
  last := 17
  reserve i := (StageSources.bank i).reserve
  bank i := ⟨(StageSources.bank i).shape, (StageSources.bank i).nodes, (StageSources.bank i).moment⟩
  head := ⟨⟨LightRows.head, LightRows.nodes, LightRows.pole⟩, 10, 3, 2, LightRows.weight, 2⟩
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14456, 190665, 890467, 5300018],
    ![21447/2, 165309, 3008719/4, 19281745/4],
    ![45058/9, 718900/9, 690272, 3845521],
    ![6209/2, 193685/4, 3511303/9, 7633997/3],
    ![52122/25, 830402/25, 3775229/16, 25510367/16],
    ![54715/36, 295879/12, 3775229/16, 1577536],
    ![31757/32, 499873/32, 440944/3, 9995027/12],
    ![73681/121, 1170717/121, 5286956/49, 9954025/16],
    ![73681/121, 1170717/121, 5286956/49, 9954025/16],
    ![198116/441, 185662/21, 1326103/16, 9954025/16],
    ![198116/441, 185662/21, 1326103/16, 35089403/72],
    ![126599/300, 629431/75, 11392373/147, 35089403/72],
    ![126599/300, 122633/15, 343578/5, 167464485/529],
    ![126599/300, 11951687/1600, 52009936/841, 167464485/529],
    ![126599/300, 11951687/1600, 52009936/841, 35200489/121],
    ![806735/2209, 11951687/1600, 52009936/841, 35200489/121],
    ![806735/2209, 405376/63, 28818834/529, 35200489/121],
    ![137222/441, 405376/63, 28818834/529, 35200489/121]]

theorem valid : plan.Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 4, 3, 0, 0, 0, 0, 1, 1, 7, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 1, 9, 8, 0, 1, 12, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 3, 20, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2, 9/10, [387104739, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 86988266, 100554780, 100507421, 235331662], [885266, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 4565624, 3929878, 3931876, 1568256],
    ![124918752822840, 1605290827928, 211798495800, 3373549608], 239781598934422864⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

private theorem source_width {h : ℕ} (hi : h ≤ 2328) (i : Fin plan.count) :
    freeCutoff plan h i+2*h*plan.reserve i < (plan.freeShape i).m*179720 := by
  have fit : 2*h*plan.reserve i < (plan.freeShape i).m*179720 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)).trans_lt (by fin_cases i <;> decide)
  change ((plan.freeShape i).m*179720-2*h*plan.reserve i)-1+2*h*plan.reserve i <
    (plan.freeShape i).m*179720
  omega

private theorem helper_width {h : ℕ} (hi : h ≤ 2328) :
    headCutoff plan h+2*h*plan.head.reserve < (plan.head.bank.shape).m*179720 := by
  change (470*179720-2*h*10)-1+2*h*10 < 470*179720
  omega

private theorem origin_eq (q : Surface) (J : Ideal Ambient)
    (origin : q.asIdeal = J.comap toJet) : (ambientPoint q).asIdeal = J := by
  ext x
  have surj : Function.Surjective toJet := by
    rw [K1_14_2_2_4_1.toJet_equiv]
    exact K1_14_2_2_4_1.ambientToJet.symm.surjective
  obtain ⟨P,rfl⟩ := surj x
  rw [ambient_mem, origin, Ideal.mem_comap]

structure Packet {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
    {Γ : Finset K} (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D) where
  paid : Finset K
  parents : Finset Surface
  equation : Equation
  projected : Product parents equation
  geometry : ∀ q∈parents, Parent q
  terminal : ∀ q∈parents,
    Research6966.TerminalBanks.Pass crt (word M) 179720 Research6969.SpreadCatalogue.shape q
  ordinateCap : equation.natDegree ≤ 311
  seedCap : K1_14_4.seedDegree equation ≤ 6434
  axisCap : KoalaRect.axisDegree equation 1 ≤ 3217
  tightBill : paid.card + (124918752822840 * equation.natDegree +
    1605290827928 * K1_14_4.seedDegree equation) ≤ 240500000000000000
  covers : ∀ γ∈Γ, γ∈paid ∨ ∃ q∈parents,OnSurface F q γ

theorem Packet.bill {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D} (P : Packet F crt) :
    P.paid.card+(124918752822840*P.equation.natDegree+1605290827928*K1_14_4.seedDegree P.equation)≤246191619405606575 :=
  P.tightBill.trans (by decide)

/-- Charge the regular subfamily and a disjointly selected set of exceptional
labels against one original marked family and one prefix ledger. -/
theorem packet_of_regular_rows {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
    {Γ Γ' : Finset K} (F : Family M Γ) (F' : Family M Γ') {D : PoleData M.overhead.toNat}
    {crt : CRTLift D} (R : Rows plan F' crt) (hi : M.overhead.toNat≤2328)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ z∈Γ',MarkResidues D (M.label z) (F'.scalar z))
    (raw16 : Jet) (nz : raw16≠0) (dvd : R.out.free 16∣raw16) (width : RowAxisBound raw16 5448)
    (hw : RowAxisBound R.out.helper 5621) (roots : Finset K) (rootPay : roots.card≤718401065577136)
    (includes : ∀ z∈Γ,z∈roots ∨ z∈R.marks) (same : ∀ z∈R.marks,F'.scalar z=F.scalar z) :
    Nonempty (Packet F crt) := by
  obtain ⟨ini,C,S,paid,cap,regular,origins,covered⟩ := R.main_prefix priced hi noPole residues
  obtain ⟨f,prod⟩ := Research6969.JointProjection.exists_product S (fun q hq => (regular q hq).1)
  have active (J : Ideal Ambient) (hJ : J∈ini.final) : Active J :=
    (ini.kept_geom (mem_filter.mp hJ).1).1
  obtain ⟨ord,seed⟩ := Research6969.JointProjection.measures prod ini.final active origins
  have ordMax : mass ini.final 0 ≤ 311 := by
    have invoice := cap 0
    change (mass ini.final 0 : ℚ) ≤ 137222/441 at invoice
    apply Nat.le_of_lt_succ
    exact_mod_cast invoice.trans_lt (by decide +kernel : (137222/441 : ℚ) < 312)
  have seedMax : mass ini.final 1 ≤ 6434 := by
    have invoice := cap 1
    change (mass ini.final 1 : ℚ) ≤ 405376/63 at invoice
    apply Nat.le_of_lt_succ
    exact_mod_cast invoice.trans_lt (by decide +kernel : (405376/63 : ℚ) < 6435)
  have axis : KoalaRect.axisDegree f 1 ≤ 3217 := by
    rcases prod with project | ⟨_,rfl⟩
    · apply SharedAxis.stage_3217 project nz R.out.helper_ne dvd width hw
        (R.out.free_caps 16) (R.out.moving_caps 16) (by decide) (by decide) (R.out.no_moving 16)
        (R.fixedFree 16) (R.fixedMoving 16) (by decide) (by decide)
      intro q hq
      obtain ⟨J,hJ,origin⟩ := origins q hq
      rw [origin_eq q J origin]
      have kept := (mem_filter.mp hJ).1
      have props := ini.kept_geom kept
      have clear := props.2.2.2 16
      have passes := (mem_filter.mp kept).2 (16 : Fin plan.count) (by decide) (by decide)
      exact ⟨props.1,props.2.1,clear.1,clear.2,passes.1,passes.2.1⟩
    · rw [KoalaRect.axisDegree, map_one, MvPolynomial.degreeOf_one]
      decide
  have cr : 124918752822840 * f.natDegree + 1605290827928 * K1_14_4.seedDegree f ≤ price.charge ini.final := by
    have e := Nat.mul_le_mul_left 124918752822840 ord
    have c := Nat.mul_le_mul_left 1605290827928 seed
    unfold Pricing.charge
    simp only [Fin.sum_univ_four]
    change _ ≤ 124918752822840*mass ini.final 0+1605290827928*mass ini.final 1+
      211798495800*mass ini.final 2+3373549608*mass ini.final 3
    omega
  refine ⟨⟨C.paid∪roots,S,f,prod,fun q hq => (regular q hq).1,
    fun q hq => (regular q hq).2,ord.trans ordMax,seed.trans seedMax,axis,?_,?_⟩⟩
  · have invoice := (Nat.add_le_add_left cr _).trans paid
    change C.paid.card+_≤239781598934422864 at invoice
    change (C.paid∪roots).card+_≤_
    have combined := card_union_le C.paid roots
    have grade := ord.trans ordMax
    omega
  · intro γ hγ
    rcases includes γ hγ with root | mark
    · exact Or.inl (mem_union_right _ root)
    · rcases covered γ mark with reserved | ⟨q,hq,on⟩
      · exact Or.inl (mem_union_left _ reserved)
      · exact Or.inr ⟨q,hq,fun P hP=>by rw [←same γ mark]; exact on P hP⟩

/-- Run the eighteen prepared rows and charge their actual exceptional marks. -/
theorem packet_of_prepared {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
    {Γ : Finset K} (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prep : StageSources.Preparation crt (word M) G)
    (quadraticPay : (Γ.filter fun γ => jetAt G (M.label γ) (F.scalar γ) = 0).card ≤ 718401065577136) :
    Nonempty (Packet F crt) := by
  obtain ⟨V,validHead,raw,out,same,inside,nz,hw⟩ := prep
  have inc (i : Fin plan.count) :
      raw i ∈ evaluated crt (word M) (plan.freeShape i) (freeCutoff plan M.overhead.toNat i) :=
    KoalaRect.rectEvaluated_le crt (word M) _ _ _ (inside i)
  let R := rows_from_prepared F crt valid noPole residues raw inc (source_width hi) (helper_width hi) validHead out
  obtain ⟨k,split⟩ := out.stripped 16
  apply packet_of_regular_rows F F R hi noPole residues (raw 16) (nz 16) (split ▸ dvd_mul_left ..)
    (fun j k=>KoalaRect.rectEvaluated_axis crt (word M) (inside 16) j k 1) hw
    (Γ.filter fun γ=>jetAt G (M.label γ) (F.scalar γ)=0) quadraticPay _ (fun _ _=>rfl)
  intro z hz
  by_cases hit : jetAt G (M.label z) (F.scalar z)=0
  · exact Or.inl (mem_filter.mpr ⟨hz,hit⟩)
  · exact Or.inr (mem_filter.mpr ⟨hz,by change jetAt out.exception (M.label z) (F.scalar z)≠0; rwa [same]⟩)

theorem packet_of_quadratic_count {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
    {Γ : Finset K} (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (known : Common (evaluated crt (word M) LightRows.outer (LightRows.top M.overhead.toNat-1)) G)
    (quadratic : jetDegree G=2) (linear : G.natDegree=1) (physical : HelperPhysicalModel.Model crt G)
    (paid : (Γ.filter fun γ => jetAt G (M.label γ) (F.scalar γ)=0).card≤632180000000090) :
    Nonempty (Packet F crt) :=
  packet_of_prepared F crt lo hi noPole residues
    ⟨_,le_rfl,StageSources.prepared crt (word M) lo hi known quadratic.ge linear physical⟩ (paid.trans (by decide))

theorem packet_of_no_common {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
    {Γ : Finset K} (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0) (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    (none : ∀ G, ¬ Common (LightRows.space crt (word M)) G) : Nonempty (Packet F crt) := by
  apply packet_of_prepared F crt lo hi noPole res (StageSources.unit_prepared crt (word M) lo hi none)
  simp [jetAt]

theorem Packet.count_or_graph {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
    {Γ : Finset K} {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}
    (P : Packet F crt) (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328) :
    Γ.card ≤ DirectionalPrice.markAllowance ∨
      ∃ G : Research6966.Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
        Research6966.Pade.Controls (G.map (algebraMap SeedField Research6966.Pade.Native.Sep))
          (Research6966.Pade.Native.sheets P.parents) 10 := by
  let T := Γ \ P.paid
  have roots (γ : K) (hγ : γ∈T) : atMark P.equation (M.label γ) (F.scalar γ)=0 := by
    obtain ⟨mem,unpaid⟩ := mem_sdiff.mp hγ
    obtain ⟨q,hq,on⟩ := (P.covers γ mem).resolve_left unpaid
    simpa only [jetAt,eval₂_C,coe_eval₂RingHom,atMark] using
      on (Polynomial.C P.equation) (Research6969.JointProjection.Product.vanishes P.projected hq)
  have partition : Γ.card ≤ T.card + P.paid.card := card_le_card_sdiff_add_card
  by_cases small : P.equation.natDegree ≤ 24
  · left
    by_cases zero : P.equation.natDegree=0
    · have unit := Research6969.JointOwnership.zero_grade_unit
        (Research6969.JointProjection.Product.primitive P.projected) zero
      have empty : T=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact (unit.map (eval₂RingHom (K1_14.graphEval (M.label z)) (K1_14.atX (F.scalar z)))).ne_zero (roots z hz)
      rw [empty,card_empty,zero_add] at partition
      have p := P.bill
      unfold DirectionalPrice.markAllowance
      omega
    · have pos : 0 < P.equation.natDegree := Nat.pos_of_ne_zero zero
      have A := LightPacketRates.fixed_word F hi (subset_refl Γ)
      have W : RetainedShortening.Word 179720 133399 M.word F.scalar Γ := ⟨A.distinct,A.degree,A.hits⟩
      have count := DirectionalPrice.count W (show T⊆Γ from sdiff_subset) M.label (label_injective M)
        P.equation pos small (Research6969.JointProjection.Product.separable P.projected)
        le_rfl P.seedCap P.axisCap roots
      have budget := DirectionalPrice.budget pos small P.seedCap
      have bill := P.bill
      unfold DirectionalPrice.prefixFee DirectionalPrice.ordinateCredit DirectionalPrice.seedCredit at budget
      omega
  · right
    have pos : 24 ≤ P.equation.natDegree := by omega
    rcases P.projected with pr | ⟨_,one⟩
    · have live : P.parents.Nonempty := by
        by_contra! h
        have empty : P.parents=∅ := h
        have d : P.equation ∣ (1 : Equation) :=
          Research6969.JointProjection.Product.divides (Or.inl pr) (by simp [empty])
        have deg := natDegree_le_of_dvd d one_ne_zero
        rw [natDegree_one] at deg
        omega
      exact Graph24.classify crt (word M) lo hi P.parents live P.geometry P.terminal pr pos
    · simp [one] at pos

#print axioms packet_of_quadratic_count
#print axioms Packet.count_or_graph

end
end Checkpoint.LightPacket

end Merged_CP_LightPacket

-- merge9 module CP_Batch_CombinedPacket_e0c7e05524335701
section Merged_CP_Batch_CombinedPacket_e0c7e05524335701

/- Transported from Checkpoint.CombinedPacket. -/
section PackedOriginalSource


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

namespace Checkpoint.CombinedPacket

noncomputable section
open Finset Polynomial
open K1 (I K)
open K1_14 (Equation Seeds atMark atX graphEval jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass)
open K1_14_3 (Surface Parent SeedField)
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open Research6966 Research6969.JointProjection
open LightPacketGeometry (Model Family OnSurface word label_injective)
open scoped Classical

variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}

/-- A cover of specified labels, with the native projection of its actual
surviving parents. Both prefixes use the same scalar words and CRT lift. -/
structure Cover (F : Family M Γ) (crt : CRTLift D) (labels : Finset K) where
  paid : Finset K
  parents : Finset Surface
  equation : Equation
  projected : Product parents equation
  geometry : ∀ q ∈ parents, Parent q
  terminal : ∀ q ∈ parents,
    TerminalBanks.Pass crt (word M) 179720 Research6969.SpreadCatalogue.shape q
  covers : ∀ γ ∈ labels, γ ∈ paid ∨ ∃ q ∈ parents, OnSurface F q γ

theorem Cover.of_surfaces {labels paid : Finset K} {S : Finset Surface}
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass crt (word M) 179720 Research6969.SpreadCatalogue.shape q)
    (covered : ∀ γ ∈ labels, γ ∈ paid ∨ ∃ q ∈ S, OnSurface F q γ) :
    ∃ P : Cover F crt labels, P.paid = paid ∧ P.parents = S := by
  obtain ⟨H, projection⟩ := exists_product S geo
  exact ⟨⟨paid, S, H, projection, geo, pass, covered⟩, rfl, rfl⟩

/-- Transfer a prefix run on a subfamily with the same scalar words. -/
def Cover.of_subfamily {Γ' labels : Finset K} {F' : Family M Γ'}
    (P : Cover F' crt labels) (same : ∀ γ ∈ labels, F'.scalar γ = F.scalar γ) :
    Cover F crt labels where
  paid := P.paid
  parents := P.parents
  equation := P.equation
  projected := P.projected
  geometry := P.geometry
  terminal := P.terminal
  covers := by
    intro γ hγ
    rcases P.covers γ hγ with paid | ⟨q, hq, on⟩
    · exact Or.inl paid
    · exact Or.inr ⟨q, hq, fun J hJ => by rw [← same γ hγ]; exact on J hJ⟩

def discount (grade seed : ℕ) (H : Equation) : ℕ :=
  grade * H.natDegree + seed * seedDegree H

def Cover.Invoice {labels : Finset K} (P : Cover F crt labels) (grade seed fee : ℕ) : Prop :=
  P.paid.card + discount grade seed P.equation ≤ fee

theorem Cover.measure {labels : Finset K} (P : Cover F crt labels)
    (src : Finset (Ideal Ambient)) (active : ∀ J ∈ src, Active J)
    (origin : ∀ q ∈ P.parents, ∃ J ∈ src, q.asIdeal = J.comap toJet) :
    P.equation.natDegree ≤ mass src 0 ∧ seedDegree P.equation ≤ mass src 1 :=
  measures P.projected src active origin

/-- Convert a discounted prefix ledger on its active ambient ideals into
credit on its own projected equation. -/
theorem Cover.invoice_of_sources {labels : Finset K} (P : Cover F crt labels)
    (src : Finset (Ideal Ambient)) (active : ∀ J ∈ src, Active J)
    (origin : ∀ q ∈ P.parents, ∃ J ∈ src, q.asIdeal = J.comap toJet)
    (weights : Fin 4 → ℕ) {grade seed fee : ℕ}
    (grade_le : grade ≤ weights 0) (seed_le : seed ≤ weights 1 + weights 2)
    (ledger : P.paid.card + (∑ k, weights k * mass src k) ≤ fee) :
    P.Invoice grade seed fee := by
  have srcCredit := Research6969.JointProjection.credit P.projected src active origin weights
    (e := P.equation.natDegree) (v := seedDegree P.equation) le_rfl le_rfl
  have realized := Nat.add_le_add (Nat.mul_le_mul_right P.equation.natDegree grade_le)
    (Nat.mul_le_mul_right (seedDegree P.equation) seed_le)
  exact (Nat.add_le_add_left (realized.trans srcCredit) _).trans ledger

/-- The native product on the union divides the product of the separate
projections, including when either set of parents is empty. -/
theorem combine {A B : Finset K} (L : Cover F crt A) (R : Cover F crt B)
    (split : Γ ⊆ A ∪ B) :
    ∃ P : Cover F crt Γ, P.paid = L.paid ∪ R.paid ∧ P.parents = L.parents ∪ R.parents ∧
      P.equation ∣ L.equation * R.equation := by
  have geo (q : Surface) (hq : q ∈ L.parents ∪ R.parents) : Parent q :=
    (mem_union.mp hq).elim (L.geometry q) (R.geometry q)
  have pass (q : Surface) (hq : q ∈ L.parents ∪ R.parents) :
      TerminalBanks.Pass crt (word M) 179720 Research6969.SpreadCatalogue.shape q :=
    (mem_union.mp hq).elim (L.terminal q) (R.terminal q)
  have cover (γ : K) (hγ : γ ∈ Γ) :
      γ ∈ L.paid ∪ R.paid ∨ ∃ q ∈ L.parents ∪ R.parents, OnSurface F q γ := by
    rcases mem_union.mp (split hγ) with hA | hB
    · rcases L.covers γ hA with paid | ⟨q, hq, on⟩
      · exact Or.inl (mem_union_left _ paid)
      · exact Or.inr ⟨q, mem_union_left _ hq, on⟩
    · rcases R.covers γ hB with paid | ⟨q, hq, on⟩
      · exact Or.inl (mem_union_right _ paid)
      · exact Or.inr ⟨q, mem_union_right _ hq, on⟩
  obtain ⟨H, product⟩ := exists_product (L.parents ∪ R.parents) geo
  refine ⟨⟨L.paid ∪ R.paid, L.parents ∪ R.parents, H, product, geo, pass, cover⟩, rfl, rfl, ?_⟩
  apply product.divides
  intro q hq
  rw [map_mul]
  rcases mem_union.mp hq with hL | hR
  · exact q.asIdeal.mul_mem_right _ (L.projected.vanishes hL)
  · exact q.asIdeal.mul_mem_left _ (R.projected.vanishes hR)

theorem measures_of_dvd_mul {f H J : Equation} (hn : H ≠ 0) (jn : J ≠ 0) (dvd : f ∣ H * J) :
    f.natDegree ≤ H.natDegree + J.natDegree ∧
    seedDegree f ≤ seedDegree H + seedDegree J ∧
    ∀ i, axisDegree f i ≤ axisDegree H i + axisDegree J i := by
  obtain ⟨Q, eq⟩ := dvd
  have nz : f * Q ≠ 0 := eq ▸ mul_ne_zero hn jn
  have fn := left_ne_zero_of_mul nz
  have qn := right_ne_zero_of_mul nz
  have grade : (H * J).natDegree = (f * Q).natDegree := congrArg natDegree eq
  have seed : seedDegree (H * J) = seedDegree (f * Q) := congrArg seedDegree eq
  rw [natDegree_mul hn jn, natDegree_mul fn qn] at grade
  rw [K1_14_4.seedDegree_mul hn jn, K1_14_4.seedDegree_mul fn qn] at seed
  refine ⟨by omega, by omega, fun i => ?_⟩
  have axis : axisDegree (H * J) i = axisDegree (f * Q) i := congrArg (fun E => axisDegree E i) eq
  rw [KoalaRect.axisDegree_mul hn jn, KoalaRect.axisDegree_mul fn qn] at axis
  omega

/-- Add the two actual prefix invoices at common grade and seed credits.
Coincident projected factors are accounted for by divisibility over the
native seed ring. -/
theorem combine_billed {A B : Finset K} (L : Cover F crt A) (R : Cover F crt B)
    (split : Γ ⊆ A ∪ B) {grade seed leftFee rightFee : ℕ}
    (left : L.Invoice grade seed leftFee) (right : R.Invoice grade seed rightFee) :
    ∃ P : Cover F crt Γ, P.paid = L.paid ∪ R.paid ∧ P.parents = L.parents ∪ R.parents ∧
      P.equation ∣ L.equation * R.equation ∧ P.Invoice grade seed (leftFee + rightFee) ∧
      P.equation.natDegree ≤ L.equation.natDegree + R.equation.natDegree ∧
      seedDegree P.equation ≤ seedDegree L.equation + seedDegree R.equation ∧
      ∀ i, axisDegree P.equation i ≤ axisDegree L.equation i + axisDegree R.equation i := by
  obtain ⟨P, paid, parents, dvd⟩ := combine L R split
  obtain ⟨g, v, a⟩ := measures_of_dvd_mul L.projected.primitive.ne_zero R.projected.primitive.ne_zero dvd
  have fee := card_union_le L.paid R.paid
  have credit := Nat.add_le_add (Nat.mul_le_mul_left grade g) (Nat.mul_le_mul_left seed v)
  rw [Nat.mul_add, Nat.mul_add] at credit
  refine ⟨P, paid, parents, dvd, ?_, g, v, a⟩
  unfold Cover.Invoice discount at left right ⊢
  rw [paid]
  omega

/-- The existing terminal graph classifier applies directly to a native
union product of degree at least 24. -/
theorem Cover.classify {labels : Finset K} (P : Cover F crt labels)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (large : 24 ≤ P.equation.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10 := by
  have project := P.projected.resolve_right (fun ⟨_, eq⟩ => by rw [eq, natDegree_one] at large; omega)
  have live : P.parents.Nonempty := by
    by_contra! empty
    have dvd : P.equation ∣ (1 : Equation) :=
      P.projected.divides (by simp [empty])
    have le := natDegree_le_of_dvd dvd one_ne_zero
    rw [natDegree_one] at le
    omega
  exact Graph24.classify crt (word M) lo hi P.parents live P.geometry P.terminal project large

/-- Count roots of a projected equation at its own axis width. Degree
zero contributes zero roots, since a primitive constant is a unit. -/
theorem count_factor {T : Finset K} (F : Family M Γ) (hi : M.overhead.toNat ≤ 2328)
    (sub : T ⊆ Γ) (H : Equation) (primitive : H.IsPrimitive)
    (separable : (H.map (algebraMap Seeds SeedField)).Separable)
    (grade : H.natDegree < 64) (seed : seedDegree H ≤ 100000)
    (roots : ∀ γ ∈ T, atMark H (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ DirectionalPrice.localTariff H.natDegree (seedDegree H) (axisDegree H 1) := by
  by_cases zero : H.natDegree = 0
  · have unit := Research6969.JointOwnership.zero_grade_unit primitive zero
    have empty : T = ∅ := eq_empty_iff_forall_notMem.mpr fun γ hγ =>
      (unit.map (eval₂RingHom (graphEval (M.label γ)) (atX (F.scalar γ)))).ne_zero (roots γ hγ)
    simp [empty]
  · have data := LightPacketRates.fixed_word F hi (subset_refl Γ)
    have W : RetainedShortening.Word 179720 133399 M.word F.scalar Γ :=
      ⟨data.distinct, data.degree, data.hits⟩
    exact DirectionalPrice.count_local W sub M.label (label_injective M) H
      (Nat.pos_of_ne_zero zero) grade separable le_rfl seed le_rfl roots

/-- The grade-nine off-graph count is bounded by the established grade
and seed credits at any axis width. -/
theorem off_credit {e v b : ℕ} (grade : e ≤ 9) (positive : 0 < e) :
    DirectionalPrice.localTariff e v b ≤ DirectionalPrice.ordinateCredit * e + DirectionalPrice.seedCredit * v := by
  unfold DirectionalPrice.localTariff
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _).trans
  interval_cases e <;> norm_num [DirectionalPrice.rate, Lower6960.MarkedEvaluation.rate, K1.p,
    DirectionalPrice.ordinateCredit, DirectionalPrice.seedCredit] <;> omega

/-- At axis width 3500, the small-degree case can spend this much of
the marked-family allowance after the standard grade and seed credits. -/
theorem small_budget_3500 {e v b fee : ℕ} (grade : e ≤ 24)
    (axis : b ≤ 3500) (invoice : fee ≤ 245303075595409627) :
    fee + DirectionalPrice.localTariff e v b ≤ DirectionalPrice.markAllowance +
      (DirectionalPrice.ordinateCredit * e + DirectionalPrice.seedCredit * v) := by
  unfold DirectionalPrice.localTariff
  by_cases small : v ≤ 3500
  · have tariff := Nat.add_le_add_right (Nat.mul_le_mul_left
      (DirectionalPrice.rate (max 3 e) + (2*e-1)) (min_le_left (K1.p*v) (K1.p*b+v))) ((max 3 e-1)*e)
    interval_cases e <;>
      norm_num [DirectionalPrice.rate, Lower6960.MarkedEvaluation.rate, K1.p,
        DirectionalPrice.markAllowance, DirectionalPrice.ordinateCredit, DirectionalPrice.seedCredit] at tariff ⊢ <;>
      omega
  · have width := (min_le_right (K1.p*v) (K1.p*b+v)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left K1.p axis) v)
    have tariff := Nat.add_le_add_right (Nat.mul_le_mul_left
      (DirectionalPrice.rate (max 3 e) + (2*e-1)) width) ((max 3 e-1)*e)
    interval_cases e <;>
      norm_num [DirectionalPrice.rate, Lower6960.MarkedEvaluation.rate, K1.p,
        DirectionalPrice.markAllowance, DirectionalPrice.ordinateCredit, DirectionalPrice.seedCredit] at tariff ⊢ <;>
      omega

theorem Cover.unpaid_roots {labels : Finset K} (P : Cover F crt labels)
    {γ : K} (hγ : γ ∈ labels) (unpaid : γ ∉ P.paid) :
    atMark P.equation (M.label γ) (F.scalar γ) = 0 := by
  obtain ⟨q, hq, on⟩ := (P.covers γ hγ).resolve_left unpaid
  simpa only [jetAt, atMark, eval₂_C, coe_eval₂RingHom] using
    on (C P.equation) (P.projected.vanishes hq)

/-- The one-ordinate count, with the net invoice checked at surveyed dimensions. -/
theorem Cover.count_small {labels : Finset K} (P : Cover F crt labels)
    (hi : M.overhead.toNat ≤ 2328) (sub : labels ⊆ Γ)
    {grade seed fee target : ℕ} (invoice : P.Invoice grade seed fee)
    (g : P.equation.natDegree < 64) (v : seedDegree P.equation ≤ 100000)
    (fits : fee + DirectionalPrice.localTariff P.equation.natDegree
      (seedDegree P.equation) (axisDegree P.equation 1) ≤ target + discount grade seed P.equation) :
    labels.card ≤ target := by
  have counted := count_factor F hi (sdiff_subset.trans sub) P.equation
    P.projected.primitive P.projected.separable g v
    (fun γ hγ => P.unpaid_roots (mem_sdiff.mp hγ).1 (mem_sdiff.mp hγ).2)
  have parts : labels.card ≤ (labels \ P.paid).card + P.paid.card := card_le_card_sdiff_add_card
  unfold Cover.Invoice at invoice
  omega

/-- Complete the marked-family count when both prefix projections are small.
The arithmetic compares the two actual tariffs to the two discounted fees. -/
theorem count_both_small {A B : Finset K} (L : Cover F crt A) (R : Cover F crt B)
    (split : Γ ⊆ A ∪ B) (hi : M.overhead.toNat ≤ 2328)
    {grade seed leftFee rightFee target : ℕ}
    (left : L.Invoice grade seed leftFee) (right : R.Invoice grade seed rightFee)
    (lg : L.equation.natDegree < 64) (rg : R.equation.natDegree < 64)
    (lv : seedDegree L.equation ≤ 100000) (rv : seedDegree R.equation ≤ 100000)
    (fits : leftFee + rightFee +
      (DirectionalPrice.localTariff L.equation.natDegree (seedDegree L.equation) (axisDegree L.equation 1) +
        DirectionalPrice.localTariff R.equation.natDegree (seedDegree R.equation) (axisDegree R.equation 1)) ≤
      target + discount grade seed L.equation + discount grade seed R.equation) :
    Γ.card ≤ target := by
  let T := Γ \ (L.paid ∪ R.paid)
  let U := T ∩ A
  let V := T \ U
  have uT : U ⊆ T := inter_subset_left
  have vT : V ⊆ T := sdiff_subset
  have tΓ : T ⊆ Γ := sdiff_subset
  have uSub : U ⊆ Γ := uT.trans tΓ
  have vSub : V ⊆ Γ := vT.trans tΓ
  have lRoots (γ : K) (hγ : γ ∈ U) : atMark L.equation (M.label γ) (F.scalar γ) = 0 := by
    obtain ⟨inT, inA⟩ := mem_inter.mp hγ
    exact L.unpaid_roots inA fun paid => (mem_sdiff.mp inT).2 (mem_union_left _ paid)
  have rRoots (γ : K) (hγ : γ ∈ V) : atMark R.equation (M.label γ) (F.scalar γ) = 0 := by
    obtain ⟨inT, outU⟩ := mem_sdiff.mp hγ
    have inB := (mem_union.mp (split (tΓ inT))).resolve_left fun inA => outU (mem_inter.mpr ⟨inT, inA⟩)
    exact R.unpaid_roots inB fun paid => (mem_sdiff.mp inT).2 (mem_union_right _ paid)
  have lCount := count_factor F hi uSub L.equation L.projected.primitive L.projected.separable lg lv lRoots
  have rCount := count_factor F hi vSub R.equation R.projected.primitive R.projected.separable rg rv rRoots
  have restSize : V.card + U.card = T.card := card_sdiff_add_card_eq_card uT
  have sizes : Γ.card ≤ T.card + (L.paid ∪ R.paid).card := card_le_card_sdiff_add_card
  have paidSize := card_union_le L.paid R.paid
  unfold Cover.Invoice at left right
  omega

#print axioms combine_billed
#print axioms Cover.classify
#print axioms small_budget_3500
#print axioms Cover.count_small
#print axioms count_both_small

end
end Checkpoint.CombinedPacket

end PackedOriginalSource

/- Transported from Checkpoint.SmallGraph. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 10000
namespace Checkpoint.SmallGraph
noncomputable section
open Finset Polynomial
open K1 (K I p)
open K1_14 (Equation atMark atX)
open K1_14_3 (SeedField Surface)
open K1_14_4 (seedDegree)
open LightPacketGeometry (Model Family OnSurface)
open Research6966
open Research6969

/-- Guaranteed widths for the four nonlinear graph degrees left after the
quadratic count. The first two entries are unused. -/
def width (i : Fin 6) : ℕ := ![1,1,10,7,5,4] i
private def xWeight (i : Fin 6) : ℕ := ![0,0,3891586,2724111,1945795,1556637] i
private def yWeight (i : Fin 6) : ℕ := ![0,0,778323,1167482,1556640,1945798] i

private theorem weights (i : Fin 6) (pos : 2 ≤ i.val) :
    (⌈MarkedAdaptive.price 262144 133399 179720*width i⌉₊+4 : ℕ)=xWeight i ∧
    (⌈MarkedAdaptive.price 262144 133399 179720*i.val+((262144-133399:ℕ):ℚ)/(179720-133399:ℕ)⌉₊+4 : ℕ)=yWeight i := by
  fin_cases i <;> first | (simp at pos; done) | decide +kernel

private theorem fits (i : Fin 6) (pos : 2 ≤ i.val) (g v : ℕ) (large : 24<g+(10-(i.val+1)))
    (vc : v≤6434) :
    246191619405606575+(2*(i.val+1)-1)*((p+1)*width i)+g*xWeight i^2+2*v*xWeight i*yWeight i
      ≤ DirectionalPrice.markAllowance+124918752822840*g+1605290827928*v := by
  fin_cases i <;> norm_num [width,xWeight,yWeight,K1.p,DirectionalPrice.markAllowance] at * <;> omega

/-- Count the words on the actual graph and exclusive ordinate with the
surface interpolation theorem at agreement 179720. -/
theorem count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) (hi : M.overhead.toNat≤2328)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (i : Fin 6) (deg : G.graphDegree=i.val+1) (pos : 2 ≤ i.val)
    (cap : K1_14_2_2_2_1.seedDegree N.poly≤width i)
    (H : Equation) (nz : H≠0) (large : 24<H.natDegree+(10-(i.val+1))) (vc : seedDegree H≤6434)
    (on : ∀ z∈T, atMark H (M.label z) (F.scalar z)=0)
    (owns : ∀ z∈T, ∃ q : Surface, N.poly∈q.asIdeal ∧ OnSurface F q z) :
    246191619405606575+T.card ≤ DirectionalPrice.markAllowance+
      124918752822840*H.natDegree+1605290827928*seedDegree H := by
  have ip : 0<width i := by fin_cases i <;> decide
  have char : (2*G.graphDegree-1)*width i < p := by
    rw [deg]
    fin_cases i <;> decide
  have fit : 179720≤Fintype.card I := by rw [Fintype.card_fin]; decide
  have tally := NativeSurfaceCount.price_equation F sub nz N gp (by omega) ip
    ((K1_14_2_2_2_1.seedDegree_le ..).mp cap) ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) char
    (d:=133399) (by omega) (by decide) (by decide) fit (by decide)
    (fun z hz=>by obtain ⟨q,owner,mark⟩ := owns z hz; exact NativeGraphMarks.mark_law N gp owner mark)
    (fun z hz=>on z hz)
  have rounded := NativeSurfaceCount.round_price tally
  rw [show Fintype.card I=262144 from Fintype.card_fin _,deg,show i.val+1-1=i.val by omega] at rounded
  obtain ⟨x,y⟩ := weights i pos
  dsimp only at rounded
  rw [x,y] at rounded
  have total := fits i pos H.natDegree (seedDegree H) large vc
  omega

#print axioms count
end
end Checkpoint.SmallGraph

end PackedOriginalSource

/- Transported from Checkpoint.PairedHelperRows. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Checkpoint.PairedHelper
noncomputable section

open Finset Polynomial
open K1 (I K)
open K1_14 (Jet Seeds Equation jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated evaluated_shape)
open K1_14_2 (toJet jetMarkHom)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (divisor_caps)
open Research6966
open Research6975.AxisProjection (RowAxisBound)
open Lower6960
open Lower6960.PrefixRows (Prepared Common power_caps)
open Lower6960.DifferentialContact (native_strip native_power)
open LightPacketGeometry (Model Family word contact_at_mark)
open LightPacket (plan)
open scoped Classical

def regular {u del Γ} {M : Model u del} (F : Family M Γ) (G H : Jet) : Finset K :=
  Γ.filter fun z => jetAt G (M.label z) (F.scalar z) ≠ 0 ∧ jetAt H (M.label z) (F.scalar z) ≠ 0

def regularFamily {u del Γ} {M : Model u del} (F : Family M Γ) (G H : Jet) :
    Family M (regular F G H) :=
  ⟨F.scalar, fun z hz => F.mark z (mem_filter.mp hz).1,
    F.distinct.mono (filter_subset ..)⟩

private theorem free_width {h : ℕ} (hi : h ≤ 2328) (i : Fin plan.count) :
    LightPacket.freeCutoff plan h i + 2*h*plan.reserve i < (plan.freeShape i).m*179720 := by
  have fit : 2*h*plan.reserve i < (plan.freeShape i).m*179720 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)).trans_lt (by fin_cases i <;> decide)
  change ((plan.freeShape i).m*179720-2*h*plan.reserve i)-1+2*h*plan.reserve i <
    (plan.freeShape i).m*179720
  omega

private theorem head_width {h : ℕ} (hi : h ≤ 2328) :
    LightPacket.headCutoff plan h + 2*h*plan.head.reserve < plan.head.bank.shape.m*179720 := by
  change (470*179720-2*h*10)-1+2*h*10 < 470*179720
  omega

/-- Strip each of the two possible common primes from the actual raw free
rows. Native contact survives on the same family, with both zero sets removed. -/
theorem rows {u del Γ} {M : Model u del} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {G H : Jet} (g : Common (LightRows.space crt (word M)) G)
    (hh : Common (LightRows.space crt (word M)) H)
    (noThird : ∀ Q, Common (LightRows.space crt (word M)) Q →
      IsRelPrime G Q → IsRelPrime H Q → False) :
    ∃ (R : LightPacket.Rows plan (regularFamily F G H) crt) (raw : Jet),
      R.out.exception = 1 ∧ raw ≠ 0 ∧ R.out.free 16 ∣ raw ∧
      RowAxisBound raw 5448 ∧ RowAxisBound R.out.helper 5621 := by
  classical
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
  choose raw mem nz using StageSources.free_exists crt (word M) lo hi
  choose first geq ng using fun i => (FiniteMultiplicity.of_prime_left g.1.prime (nz i)).exists_eq_pow_mul_and_not_dvd
  have firstLive i : first i ≠ 0 := right_ne_zero_of_mul (geq i ▸ nz i)
  choose free heq nh using fun i => (FiniteMultiplicity.of_prime_left hh.1.prime (firstLive i)).exists_eq_pow_mul_and_not_dvd
  have freeLive i : free i ≠ 0 := right_ne_zero_of_mul (heq i ▸ firstLive i)
  have dvd₁ i : first i ∣ raw i := ⟨_,(geq i).trans (mul_comm ..)⟩
  have dvd₂ i : free i ∣ first i := ⟨_,(heq i).trans (mul_comm ..)⟩
  have dvd i : free i ∣ raw i := (dvd₂ i).trans (dvd₁ i)
  obtain ⟨helper,hm,hl,avoid⟩ := HelperPrefix.one_helper free StageSources.copies
    (LightRows.space crt (word M)) (LightRows.head_exists crt (word M) lo hi) freeLive (by
      intro i Q irr divides pos seed
      by_contra! all
      have q : Common (LightRows.space crt (word M)) Q := ⟨irr,pos,seed,all⟩
      have gn : ¬G∣Q := fun h => ng i ((h.trans divides).trans (dvd₂ i))
      have hn : ¬H∣Q := fun h => nh i (h.trans divides)
      exact noThird Q q (g.1.isRelPrime_iff_not_dvd.mpr gn) (hh.1.isRelPrime_iff_not_dvd.mpr hn))
  have inside (i : Fin plan.count) :
      raw i ∈ evaluated crt (word M) (plan.freeShape i) (LightPacket.freeCutoff plan M.overhead.toNat i) :=
    KoalaRect.rectEvaluated_le crt (word M) _ _ _ (mem i)
  have headInside : helper ∈ evaluated crt (word M) plan.head.bank.shape
      (LightPacket.headCutoff plan M.overhead.toNat) := KoalaRect.rectEvaluated_le crt (word M) _ _ _ hm
  have cap i : RowCaps (free i) (plan.freeShape i) :=
    divisor_caps (nz i) (evaluated_shape crt (word M) (inside i)) (dvd i)
  let out : Prepared free plan.freeShape plan.copies (LightRows.space crt (word M)) plan.head.bank.shape :=
    ⟨1,Or.inl rfl,free,helper,hm,hl,freeLive,fun _ => ⟨0,by simp⟩,
      cap,fun i => power_caps hl (evaluated_shape crt (word M) headInside) (plan.copies i),
      avoid,fun _ _ _ _ _ _ fit atFree all => ⟨atFree,native_power (all helper hm) fit⟩⟩
  let R : LightPacket.Rows plan (regularFamily F G H) crt :=
    ⟨LightPacket.valid,free,LightRows.space crt (word M),out,?_,?_,?_⟩
  · exact ⟨R,raw 16,rfl,nz 16,dvd 16,
      fun j k => KoalaRect.rectEvaluated_axis crt (word M) (mem 16) j k 1,
      fun j k => KoalaRect.rectEvaluated_axis crt (word M) hm j k 1⟩
  · intro i z hz _
    obtain ⟨memΓ,awayG,awayH⟩ := mem_filter.mp hz
    let J := RingHom.ker (jetMarkHom (M.label z) (F.scalar z))
    have prime : J.IsPrime := RingHom.ker_isPrime _
    have gfree : toJet G ∉ J := fun bad => awayG (by
      simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp bad)
    have hfree : toJet H ∉ J := fun bad => awayH (by
      simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp bad)
    have c := contact_at_mark F crt noPole res (inside i) (free_width hi i) z memΓ
    rw [geq i] at c
    have c₁ := native_strip prime (plan.reserve i+1) (G:=G^_) (P:=first i)
      (by rw [map_pow]; exact fun bad => gfree (prime.mem_of_pow_mem _ bad)) c
    rw [heq i] at c₁
    have c₂ := native_strip prime (plan.reserve i+1) (G:=H^_) (P:=free i)
      (by rw [map_pow]; exact fun bad => hfree (prime.mem_of_pow_mem _ bad)) c₁
    have fit : plan.reserve i+1 ≤ plan.copies i*(plan.head.reserve+1) := by
      fin_cases i <;> decide
    exact ⟨c₂,native_power (contact_at_mark F crt noPole res headInside (head_width hi) z memΓ) fit⟩
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (freeLive i) (cap i))
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ hl) (out.moving_caps i))

#print axioms rows
end
end Checkpoint.PairedHelper

end PackedOriginalSource

end Merged_CP_Batch_CombinedPacket_e0c7e05524335701

-- merge9 module CP_LightPacketQuadRows
section Merged_CP_LightPacketQuadRows

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Research6977.LineBlocks
noncomputable section
open Polynomial Finset
open scoped Polynomial BigOperators nonZeroDivisors Classical
variable {k : Type} [Field k]
abbrev Raw (k : Type) [Field k] := Polynomial (Polynomial (Polynomial k))
def phys (E : k[X]) : Raw k := C (C E)
def line (a b c d : k[X]) : Raw k :=
  C (C a+Polynomial.X*C b)*Polynomial.X + C (C c+Polynomial.X*C d)

private def reduction (E : k[X]) := mapRingHom (mapRingHom (Ideal.Quotient.mk (Ideal.span {E})))

private theorem ker_reduction (E : k[X]) (P : Raw k) : reduction E P=0 ↔ phys E∣P := by
  rw [phys,Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro eq j
    apply (Polynomial.C_dvd_iff_dvd_coeff ..).mpr
    intro t
    have h:=congrArg (fun Q : Polynomial (Polynomial (k[X] ⧸ Ideal.span {E})) => (Q.coeff j).coeff t) eq
    apply Ideal.mem_span_singleton.mp
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [reduction] using h)
  · intro all
    apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro j
    apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro t
    have eq:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((Polynomial.C_dvd_iff_dvd_coeff ..).mp (all j) t))
    simpa [reduction] using eq

/-- A unit in any coefficient position certifies cancellation, including at
a nonreduced block. The two indices are the ordinate and seed exponents. -/
theorem cancel_coeff (E : k[X]) (F : Raw k) (y t : ℕ)
    (unit : IsCoprime ((F.coeff y).coeff t) E) (P : Raw k)
    (div : phys E∣F*P) : phys E∣P := by
  let I := Ideal.span {E}
  let f := Ideal.Quotient.mk I
  obtain ⟨s,r,id⟩ := unit
  have eq := congrArg f id
  have zero : f E=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self E)
  simp only [map_add,map_mul,map_one,zero,mul_zero,add_zero] at eq
  have eu : IsUnit (f ((F.coeff y).coeff t)) := isUnit_iff_exists_inv'.mpr ⟨_,eq⟩
  have reg : reduction E F ∈ nonZeroDivisors _ := by
    apply Polynomial.mem_nonZeroDivisors_of_coeff_mem (R:=Polynomial (k[X] ⧸ I)) (p:=reduction E F) y
    apply Polynomial.mem_nonZeroDivisors_of_coeff_mem t
    simpa [reduction,f,I] using eu.mem_nonZeroDivisors
  have h := (ker_reduction ..).mpr div
  rw [map_mul] at h
  exact (ker_reduction ..).mp (reg.1 _ h)

/-- The block may have repeated roots. A unit coefficient of Y at seed
zero keeps its fractional-linear pole equation regular modulo the block. -/
theorem cancel_line (E a b c d : k[X]) (unit : IsCoprime a E) (P : Raw k)
    (div : phys E∣line a b c d*P) : phys E∣P := by
  let I := Ideal.span {E}
  let f := Ideal.Quotient.mk I
  have eu : IsUnit (f a) := by
    obtain ⟨s,t,id⟩ := unit
    have eq := congrArg f id
    have zero : f E=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self E)
    simp only [map_add,map_mul,map_one,zero,mul_zero,add_zero] at eq
    exact isUnit_iff_exists_inv'.mpr ⟨_,eq⟩
  have reg₀ : (C (f a)+Polynomial.X*C (f b) : Polynomial (k[X] ⧸ I))∈nonZeroDivisors _ := by
    apply Polynomial.mem_nonZeroDivisors_of_coeff_mem 0
    simpa [coeff_add,coeff_X_mul] using eu.mem_nonZeroDivisors
  have reg : reduction E (line a b c d) ∈ nonZeroDivisors _ := by
    apply Polynomial.mem_nonZeroDivisors_of_coeff_mem (R:=Polynomial (k[X] ⧸ I)) (p:=reduction E (line a b c d)) 1
    simpa [reduction,line,coeff_add,coeff_C_mul,f,I] using reg₀
  have h := (ker_reduction ..).mpr div
  rw [map_mul] at h
  exact (ker_reduction ..).mp (reg.1 _ h)

theorem cancel_power {R : Type*} [CommRing R] (D f : R)
    (cancel : ∀ v,D∣f*v → D∣v) (n : ℕ) (v : R) (h : D∣f^n*v) : D∣v := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (cancel _ h)

/-- The auxiliary columns E^k F^(J-k) are independent modulo E^J
when each physical coefficient is a remainder of degree below deg E. -/
theorem unique_layers {R : Type*} [CommRing R] [IsDomain R] (D f : R) (dn : D≠0)
    (cancel : ∀ v,D∣f*v → D∣v) (J : ℕ) (w : ℕ→R)
    (short : ∀ i<J,D∣w i → w i=0)
    (div : D^J∣∑ i∈range J,D^i*f^(J-i)*w i) : ∀ i<J,w i=0 := by
  induction J generalizing w with
  | zero => simp
  | succ J ih =>
    let tail := ∑ i∈range J,D^i*f^(J-i)*w (i+1)
    have split : (∑ i∈range (J+1),D^i*f^(J+1-i)*w i)=D*tail+f^(J+1)*w 0 := by
      rw [sum_range_succ'];dsimp [tail];rw [mul_sum];simp [pow_succ',mul_assoc]
    rw [split] at div
    have hd : D∣f^(J+1)*w 0 := by
      have all := (dvd_pow_self D (by omega : J+1≠0)).trans div
      exact (dvd_add_right (dvd_mul_right ..)).mp all
    have zero := short 0 (Nat.succ_pos _) (cancel_power D f cancel _ _ hd)
    rw [zero,mul_zero,add_zero,pow_succ'] at div
    have rest : D^J∣tail := (mul_dvd_mul_iff_left dn).mp div
    intro i hi
    cases i with
    | zero => exact zero
    | succ i => exact ih (fun j => w (j+1)) (fun j hj => short (j+1) (by omega)) rest i (by omega)

theorem small (E : k[X]) (P : Raw k) (short : ∀ j t,((P.coeff j).coeff t).degree<E.degree)
    (div : phys E∣P) : P=0 := by
  apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro j
  apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro t
  simp only [coeff_zero]
  by_contra nz
  have dj := (Polynomial.C_dvd_iff_dvd_coeff ..).mp div j
  have dt := (Polynomial.C_dvd_iff_dvd_coeff ..).mp dj t
  exact (short j t).not_ge (degree_le_of_dvd dt nz)

end
end Research6977.LineBlocks
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Research6977.LineRank
noncomputable section
open Polynomial Finset LineBlocks
open scoped Polynomial Classical
variable {k : Type} [Field k]

def pack {R : Type*} [Semiring R] (n : ℕ) (v : Fin n→R) : R[X] :=
  ∑ i,monomial i.val (v i)

theorem coeff_pack {R : Type*} [Semiring R] (n : ℕ) (v : Fin n→R) (j : ℕ) :
    (pack n v).coeff j=if h:j<n then v ⟨j,h⟩ else 0 := by
  classical
  rw [pack,finsetSum_coeff]
  by_cases h : j<n
  · rw [dite_eq_left h,Finset.sum_eq_single (⟨j,h⟩:Fin n)]
    · simp
    · intro i _ neq;exact coeff_monomial_of_ne _ (fun equal=>neq (Fin.ext equal.symm))
    · simp
  · rw [dite_eq_right h];apply sum_eq_zero;intro i _
    exact coeff_monomial_of_ne _ (by omega)

abbrev Box (k : Type) [Field k] (y t e : ℕ) := Fin y → Fin t → degreeLT k e
def unpack {y t e} (v : Box k y t e) : Raw k :=
  pack y fun i=>pack t fun j=>(v i j).val

theorem unpack_zero {y t e} (v : Box k y t e) (eq : unpack v=0) : v=0 := by
  funext i j;apply Subtype.ext
  simpa [unpack,coeff_pack,i.isLt,j.isLt] using congrArg (fun P : Raw k=>(P.coeff i.val).coeff j.val) eq

theorem unpack_short {y t e} (v : Box k y t e) (i j : ℕ) :
    ((unpack v).coeff i).coeff j ∈ degreeLT k e := by
  simp only [unpack,coeff_pack]
  split_ifs with h
  · rw [coeff_pack];split_ifs with hj
    · exact (v ⟨i,h⟩ ⟨j,hj⟩).property
    · exact zero_mem _
  · simp

/-- Swapping Y with the seed gives its degree while keeping X coefficients intact. -/
def swap : Raw k →+* Raw k := Bivariate.swap.toRingHom
theorem caps {y t e} (v : Box k (y+1) (t+1) e) :
    (unpack v).natDegree≤y ∧ (swap (unpack v)).natDegree≤t := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj;simp [unpack,coeff_pack,show ¬j<y+1 by omega]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj;apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro i
    change ((Bivariate.swap (unpack v)).coeff j).coeff i=_
    rw [CurvatureSquares.coeff_swap];simp only [unpack,coeff_pack,coeff_zero]
    split_ifs <;> simp [coeff_pack,show ¬j<t+1 by omega]

private theorem line_caps (a b c d : k[X]) :
    (line a b c d).natDegree≤1 ∧ (swap (line a b c d)).natDegree≤1 := by
  constructor
  · unfold line
    exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans natDegree_X_le) (by rw [natDegree_C];decide))
  · apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro i
    change ((Bivariate.swap (line a b c d)).coeff j).coeff i=_
    rw [CurvatureSquares.coeff_swap]
    simp only [line,coeff_add,coeff_C_mul,coeff_C,coeff_X]
    have h₀ : j≠0 := by omega
    have h₁ : 1≠j := by omega
    split_ifs <;> simp_all [coeff_C,coeff_X]

/-- Each block pays its own seed width. Pole equations use the default
linear ordinate bound; a residual ordinate may use additional degrees. -/
structure Equation (k : Type) [Field k] (weight : ℕ) (extraY : ℕ := 0) where
  form : Raw k
  ordinate : form.natDegree≤1+extraY
  parameter : (swap form).natDegree≤weight

def linearEquation (a b c d : k[X]) : Equation k 1 :=
  ⟨line a b c d,(line_caps ..).1,(line_caps ..).2⟩

abbrev Layers (k : Type) [Field k] (J U e weight : ℕ) :=
  (i : Fin J) → Box k (i.val+1) (U-(J-i.val)*weight+1) e
def blockSum {J U e weight} (E : k[X]) (F : Equation k weight) (w : Layers k J U e weight) : Raw k :=
  ∑ i,phys E^i.val*F.form^(J-i.val)*unpack (w i)

theorem block_caps {J U e weight} (enough : J*weight≤U) (E : k[X]) (F : Equation k weight) (w : Layers k J U e weight) :
    (blockSum E F w).natDegree≤J ∧ (swap (blockSum E F w)).natDegree≤U := by
  have left (i : Fin J) := (caps (w i)).1
  have right (i : Fin J) := (caps (w i)).2
  have cost (r : k[X]) : (swap (phys r)).natDegree=0 := by simp [swap,phys,Bivariate.swap_C]
  have price {A B C : Raw k} (i j bnd δ : ℕ) (ha : A.natDegree=0)
      (hb : B.natDegree≤δ) (hc : C.natDegree≤bnd-j*δ) (less : j*δ≤bnd) :
      (A^i*B^j*C).natDegree≤bnd := by
    have bb := natDegree_mul_le (p:=A^i) (q:=B^j)
    have bd := natDegree_mul_le (p:=A^i*B^j) (q:=C)
    rw [natDegree_pow,natDegree_pow,ha,Nat.mul_zero,Nat.zero_add] at bb
    have := Nat.mul_le_mul_left j hb
    omega
  constructor
  · apply natDegree_sum_le_of_forall_le;intro i _
    apply price _ _ _ 1 (by simp [phys]) F.ordinate _ (by simp)
    exact (left i).trans (by simp;omega)
  · simp only [blockSum,map_sum,map_mul,map_pow]
    apply natDegree_sum_le_of_forall_le;intro i _
    exact price _ _ _ weight (cost _) F.parameter (right i) ((Nat.mul_le_mul_right weight (Nat.sub_le J _)).trans enough)

def residue {J U e weight} (E : k[X]) (F : Equation k weight) (w : Layers k J U e weight) :
    Fin (J+1)→Fin (U+1)→Fin (e*J)→k := fun i j x =>
  ((((blockSum E F w).coeff i.val).coeff j.val) %ₘ E^J).coeff x.val

private theorem pack_add {R : Type*} [Semiring R] (n : ℕ) (v w : Fin n→R) :
    pack n (fun i=>v i+w i)=pack n v+pack n w := by simp [pack,Finset.sum_add_distrib]
private theorem pack_smul {R : Type*} [Semiring R] [Module k R] (a : k) (n : ℕ) (v : Fin n→R) :
    pack n (fun i=>a • v i)=a • pack n v := by simp [pack,Finset.smul_sum,smul_monomial]
theorem unpack_add {y t e} (v w : Box k y t e) : unpack (v+w)=unpack v+unpack w := by
  change pack y (fun i=>pack t (fun j=>(v i j).val+(w i j).val))=_
  simp only [pack_add,unpack]
theorem unpack_smul {y t e} (a : k) (v : Box k y t e) : unpack (a • v)=a • unpack v := by
  change pack y (fun i=>pack t (fun j=>a • (v i j).val))=_
  simp only [pack_smul,unpack]
theorem block_add {J U e weight} (E : k[X]) (F : Equation k weight) (v w : Layers k J U e weight) :
    blockSum E F (v+w)=blockSum E F v+blockSum E F w := by
  simp only [blockSum,Pi.add_apply,unpack_add,mul_add,Finset.sum_add_distrib]
theorem block_smul {J U e weight} (E : k[X]) (F : Equation k weight) (s : k) (v : Layers k J U e weight) :
    blockSum E F (s • v)=s • blockSum E F v := by
  simp only [blockSum,Pi.smul_apply,unpack_smul,mul_smul_comm,Finset.smul_sum]

theorem residue_zero {J U e weight} (le : J*weight≤U) (E : k[X]) (F : Equation k weight) (monic : E.Monic)
    (deg : E.natDegree=e) (cancel : ∀ V,phys E∣F.form*V → phys E∣V) (w : Layers k J U e weight)
    (zero : residue E F w=0) : w=0 := by
  let P:=blockSum E F w
  have de : (E^J).natDegree=e*J := by rw [natDegree_pow,deg,Nat.mul_comm]
  have div : phys E^J∣P := by
    rw [phys,←Polynomial.C_pow,←Polynomial.C_pow,Polynomial.C_dvd_iff_dvd_coeff]
    intro i;apply (Polynomial.C_dvd_iff_dvd_coeff ..).mpr;intro j
    by_cases hi : i<J+1
    · by_cases hj : j<U+1
      · apply (modByMonic_eq_zero_iff_dvd (monic.pow J)).mp
        apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro x;rw [coeff_zero]
        by_cases hx : x<e*J
        · exact congrFun (congrFun (congrFun zero ⟨i,hi⟩) ⟨j,hj⟩) ⟨x,hx⟩
        · apply coeff_eq_zero_of_degree_lt
          exact (degree_modByMonic_lt _ (monic.pow J)).trans_le (by
            rw [degree_eq_natDegree (monic.pow J).ne_zero,de];exact_mod_cast Nat.le_of_not_gt hx)
      · have h:=coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (block_caps le E F w).2 (show U<j by omega))
        rw [show (P.coeff i).coeff j=((swap P).coeff j).coeff i from (CurvatureSquares.coeff_swap ..).symm,h,coeff_zero]
        exact dvd_zero _
    · rw [coeff_eq_zero_of_natDegree_lt ((block_caps le E F w).1.trans_lt (show J < i by omega)),coeff_zero]
      exact dvd_zero _
  let g (i : ℕ) : Raw k := if h:i<J then unpack (w ⟨i,h⟩) else 0
  have short (i : ℕ) (hi : i<J) (di : phys E∣g i) : g i=0 := by
    apply small E _ _ di
    intro j t
    simp only [g,dite_eq_left hi]
    rw [degree_eq_natDegree monic.ne_zero,deg]
    exact (mem_degreeLT.mp (unpack_short (w ⟨i,hi⟩) j t))
  have eq : P=∑ i∈range J,phys E^i*F.form^(J-i)*g i := by
    rw [←Fin.sum_univ_eq_sum_range]
    simp [P,blockSum,g]
  rw [eq] at div
  have van := unique_layers _ _ (by simpa [phys] using monic.ne_zero) cancel J g short div
  funext i
  exact unpack_zero _ (by simpa [g] using van i.val i.isLt)

#print axioms residue_zero
end
end Research6977.LineRank
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Research6977.LineSource
noncomputable section
open Polynomial Finset LineBlocks LineRank
open scoped Polynomial Classical
variable {k : Type} [Field k]

abbrev Coeffs (k : Type) [Field k] (J U : ℕ) (width : Fin (J+1)→ℕ) :=
  (i : Fin (J+1))→Fin (U+1)→degreeLT k (width i)
def row {J U width} (f : Coeffs k J U width) : Raw k :=
  pack (J+1) (fun i=>pack (U+1) (fun j=>(f i j).val))
theorem row_zero {J U w} (v : Coeffs k J U w) (zero : row v=0) : v=0 := by
  funext i j;apply Subtype.ext
  simpa [row,coeff_pack,i.isLt,j.isLt] using congrArg (fun P : Raw k=>(P.coeff i.val).coeff j.val) zero
theorem row_add {J U w} (v v' : Coeffs k J U w) : row (v+v')=row v+row v' := by
  apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro i
  apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro j
  simp only [row,coeff_pack,coeff_add]
  split_ifs <;> simp [coeff_pack];split_ifs <;> simp
theorem row_smul {J U w} (s:k) (v : Coeffs k J U w) : row (s • v)=s • row v := by
  apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro i
  apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro j
  simp only [row,coeff_pack,AddMonoidAlgebra.coeff_smul_apply]
  split_ifs <;> simp [coeff_pack]

structure WeightedPole (k : Type) [Field k] (e weight : ℕ) where
  E : k[X]
  eqn : Equation k weight
  monic : E.Monic
  degree : E.natDegree=e
  regular : ∀ V,phys E∣eqn.form*V → phys E∣V

def observe (P : Raw k) (D : k[X]) (y t x : ℕ) : k :=
  ((((P.coeff y).coeff t) %ₘ D).coeff x)

theorem observe_add (P Q : Raw k) (D : k[X]) (i j x : ℕ) :
    observe (P+Q) D i j x=observe P D i j x+observe Q D i j x := by
  simp only [observe,coeff_add,add_modByMonic]
theorem observe_sub (P Q : Raw k) (D : k[X]) (i j x : ℕ) :
    observe (P-Q) D i j x=observe P D i j x-observe Q D i j x := by
  simp only [observe,coeff_sub,sub_modByMonic]
theorem observe_smul (s:k) (P : Raw k) (D : k[X]) (i j x : ℕ) :
    observe (s • P) D i j x=s*observe P D i j x := by
  simp only [observe,AddMonoidAlgebra.coeff_smul_apply,smul_modByMonic,smul_eq_mul]

theorem dimLT (n : ℕ) : Module.finrank k (degreeLT k n)=n :=
  (degreeLTEquiv k n).finrank_eq.trans (by rw [Module.finrank_pi,Fintype.card_fin])

end
end Research6977.LineSource
end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Research6977.LineContact
noncomputable section
open Polynomial Finset LineBlocks LineRank LineSource
open scoped Polynomial Classical
variable {k : Type} [Field k]

def sample (t : k) (S : k[X]) : Raw k→+*k[X] := eval₂RingHom (evalRingHom (C t)) S

theorem row_caps {J U width} (v : Coeffs k J U width) :
    (row v).natDegree≤J ∧ (swap (row v)).natDegree≤U := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi;simp [row,coeff_pack,show ¬i<J+1 by omega]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj;apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro i
    change ((Bivariate.swap (row v)).coeff j).coeff i=_
    rw [CurvatureSquares.coeff_swap];simp only [row,coeff_pack,coeff_zero]
    split_ifs <;> simp [coeff_pack,show ¬j<U+1 by omega]

theorem of_readings (P E : k[X]) (em : E.Monic) (n : ℕ) (en : E.natDegree=n)
    (readings : ∀ x : Fin n,(P %ₘ E).coeff x=0) : E∣P := by
  apply (modByMonic_eq_zero_iff_dvd em).mp
  apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro x;rw [coeff_zero]
  by_cases hx:x<n
  · exact readings ⟨x,hx⟩
  · apply coeff_eq_zero_of_degree_lt
    exact (degree_modByMonic_lt _ em).trans_le (by rw [degree_eq_natDegree em.ne_zero,en];exact_mod_cast Nat.le_of_not_gt hx)

theorem block_read {J U e weight width} (b:WeightedPole k e weight) (src:Coeffs k J U width)
    (aux:Layers k J U e weight) (le:J*weight≤U)
    (zero:∀ (y:Fin (J+1)) (j:Fin (U+1)) (a:Fin (e*J)), observe (row src-blockSum b.E b.eqn aux) (b.E^J) y j a=0)
    (t:k) (S:k[X]) (hit:b.E∣sample t S b.eqn.form) : b.E^J∣sample t S (row src) := by
  let G:=blockSum b.E b.eqn aux
  let P:=row src-G
  have rangeY : P.natDegree≤J := (natDegree_sub_le ..).trans (max_le (row_caps src).1 (block_caps le b.E b.eqn aux).1)
  have rangeT : (swap P).natDegree≤U := by
    dsimp only [P];rw [map_sub];exact (natDegree_sub_le ..).trans (max_le (row_caps src).2 (block_caps le b.E b.eqn aux).2)
  have di : phys (b.E^J)∣P := by
    rw [phys,Polynomial.C_dvd_iff_dvd_coeff]
    intro y;apply (Polynomial.C_dvd_iff_dvd_coeff ..).mpr;intro j
    by_cases hy:y<J+1
    · by_cases hj:j<U+1
      · apply of_readings _ _ (b.monic.pow J) (e*J) (by rw [natDegree_pow,b.degree,Nat.mul_comm])
        intro a
        exact zero ⟨y,hy⟩ ⟨j,hj⟩ a
      · rw [show (P.coeff y).coeff j=((swap P).coeff j).coeff y from (CurvatureSquares.coeff_swap ..).symm,
            coeff_eq_zero_of_natDegree_lt (rangeT.trans_lt (by omega : U < j)),coeff_zero];exact dvd_zero _
    · rw [coeff_eq_zero_of_natDegree_lt (rangeY.trans_lt (by omega : J < y)),coeff_zero];exact dvd_zero _
  have phys_eval (D : k[X]) : sample t S (phys D)=D := by simp [sample,phys]
  have dg : b.E^J∣sample t S G := by
    simp only [G,blockSum,map_sum,map_mul,map_pow,phys_eval]
    apply Finset.dvd_sum
    intro j _
    have div := mul_dvd_mul (dvd_refl (b.E^j.val)) (pow_dvd_pow_of_dvd hit (J-j.val))
    rw [←pow_add,show j.val+(J-j.val)=J by omega] at div
    exact dvd_mul_of_dvd_left div _
  have both:=map_dvd (sample t S) di
  change b.E^J∣_ ;rw [phys_eval] at both
  simpa only [P,map_sub,sub_add_cancel] using dvd_add both dg

private theorem sample_degree_bound {J U width} (src:Coeffs k J U width) (t:k) (S:k[X]) (d W:ℕ) (ds:S.natDegree≤d)
    (cap:∀ i:Fin (J+1),0<width i → width i+d*i.val≤W) : (sample t S (row src)).degree<W := by
  have each (i:Fin (J+1)) (j:Fin (U+1)) : (src i j).val.degree<(width i:ℕ) := mem_degreeLT.mp (src i j).property
  change (sample t S (pack (J+1) (fun i=>pack (U+1) (fun j=>(src i j).val)))).degree<_
  simp only [pack,map_sum]
  apply mem_degreeLT.mp
  apply Submodule.sum_mem
  intro i _
  simp only [sample,coe_eval₂RingHom,eval₂_monomial,coe_evalRingHom,eval_monomial]
  apply Submodule.sum_mem;intro j _
  apply mem_degreeLT.mpr
  by_cases base : (src i j).val=0
  · simp [base]
  by_cases nonzero : (src i j).val*(C t)^j.val*S^i.val=0
  · simp [nonzero]
  have under := each i j
  rw [degree_eq_natDegree base] at under
  have bound : (src i j).val.natDegree<width i := by exact_mod_cast under
  rw [degree_eq_natDegree nonzero];apply WithBot.coe_lt_coe.mpr
  have d₁:=natDegree_mul_le (p:=(src i j).val) (q:=(C t)^j.val)
  have d₂:=natDegree_mul_le (p:=(src i j).val*(C t)^j.val) (q:=S^i.val)
  simp only [natDegree_pow,natDegree_C,Nat.mul_zero,Nat.add_zero] at d₁
  rw [natDegree_pow] at d₂
  have prod:=Nat.mul_le_mul_left i.val ds
  rw [Nat.mul_comm i.val d] at prod
  change ((src i j).val*(C t)^j.val*S^i.val).natDegree<W
  have := cap i (by omega);omega

theorem sample_degree {J U width} (src:Coeffs k J U width) (t:k) (S:k[X]) (d W:ℕ) (ds:S.natDegree≤d)
    (cap:∀ i:Fin (J+1),width i+d*i.val=W) : (sample t S (row src)).degree<W :=
  sample_degree_bound src t S d W ds (fun i _ => (cap i).le)

theorem sample_degree_clipped {J U width} (src:Coeffs k J U width) (t:k) (S:k[X]) (d W:ℕ) (ds:S.natDegree≤d)
    (cap:∀ i:Fin (J+1),width i=W-d*i.val) : (sample t S (row src)).degree<W :=
  sample_degree_bound src t S d W ds (fun i pos => by have := cap i; omega)

end
end Research6977.LineContact
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Research6977.AlternativeSource
noncomputable section
open Polynomial Finset LineBlocks LineRank LineSource LineContact
open K1 (p)
open scoped Polynomial Classical
variable {k:Type} [Field k]
def weight (i:Fin 2) := if i=0 then 1 else 2130706433
def order (m l j:ℕ) (extraY : ℕ := 0) := m-j+(l-j)+(l-j)*extraY
abbrev NodeAux (k:Type) [Field k] (J U m l:ℕ) (δ:ℕ) (extraY : ℕ := 0) := (j:Fin m)→Box k
  (J-order m l j.val extraY+1) (U-(l-j.val)*δ+1) 1

/-- The two prescribed ordinates share a quotient after each physical
Taylor coefficient is taken. This debits seed width only on that smaller
quotient. -/
private def main (w:k) : Raw k := Polynomial.X-phys (C w)
def localSum (J U:ℕ) {m l δ extraY : ℕ} (x w:k) (F:Equation k δ extraY) (a:NodeAux k J U m l δ extraY) : Raw k :=
  ∑ j:Fin m,phys (Polynomial.X-C x)^j.val * main w^(m-j.val)*F.form^(l-j.val)*unpack (a j)

private theorem main_caps (w:k) :
    (main w).natDegree≤1 ∧ (swap (main w)).natDegree=0 := by
  constructor
  · exact (natDegree_sub_le ..).trans (max_le natDegree_X_le (by simp [phys]))
  · have both:swap (main w)=C (Polynomial.X-C (C w)) := by
      unfold main
      rw [map_sub]
      change Bivariate.swap Polynomial.X-Bivariate.swap (C (C (C w)))=_
      rw [Bivariate.swap_Y,Bivariate.swap_C,Polynomial.map_C,C_sub]
    rw [both,natDegree_C]

theorem local_caps (J U:ℕ) {m l δ extraY : ℕ} (ok:m+l+l*extraY≤J) (seed:l*δ≤U) (x w:k)
    (F:Equation k δ extraY) (a:NodeAux k J U m l δ extraY) :
    (localSum J U x w F a).natDegree≤J ∧ (swap (localSum J U x w F a)).natDegree≤U := by
  have prod (a b c d:Raw k) (j i l n:ℕ) (da:a.natDegree=0)
      (ub:natDegree b ≤ i) (uc:natDegree c ≤ l) (ud:natDegree d ≤ n) :
      (a^j*b*c*d).natDegree ≤ i+l+n := by
    have aa:=natDegree_mul_le (p:=a^j) (q:=b)
    have bb:=natDegree_mul_le (p:=a^j*b) (q:=c)
    have cc:=natDegree_mul_le (p:=a^j*b*c) (q:=d)
    rw [natDegree_pow,da,Nat.mul_zero,Nat.zero_add] at aa;omega
  constructor
  · apply natDegree_sum_le_of_forall_le;intro j _
    have upper:=prod (phys (Polynomial.X-C x)) (main w^(m-j.val)) (F.form^(l-j.val)) (unpack (a j))
      j.val (m-j.val) ((l-j.val)*(1+extraY)) (J-order m l j.val extraY) (natDegree_C _)
      ((natDegree_pow_le ..).trans ((Nat.mul_le_mul_left _ (main_caps w).1).trans_eq (Nat.mul_one _)))
      ((natDegree_pow_le ..).trans (Nat.mul_le_mul_left _ F.ordinate)) (caps (a j)).1
    have smaller := Nat.mul_le_mul_right extraY (Nat.sub_le l j.val)
    exact upper.trans (by unfold order;rw [Nat.mul_add,Nat.mul_one];omega)
  · simp only [localSum,map_sum,map_mul,map_pow]
    apply natDegree_sum_le_of_forall_le;intro j _
    have upper:=prod (swap (phys (Polynomial.X-C x))) ((swap (main w))^(m-j.val)) ((swap F.form)^(l-j.val)) (swap (unpack (a j)))
      j.val 0 ((l-j.val)*δ) (U-(l-j.val)*δ)
      (by simp [swap,phys,Bivariate.swap_C])
      (by rw [natDegree_pow,(main_caps w).2,Nat.mul_zero])
      ((natDegree_pow_le ..).trans (Nat.mul_le_mul_left _ F.parameter)) (caps (a j)).2
    have small:=(Nat.mul_le_mul_right δ (Nat.sub_le l j.val)).trans seed
    exact upper.trans (by omega)

theorem local_zero (J U:ℕ) {m l δ extraY : ℕ} (x w:k) (F:Equation k δ extraY) (a:NodeAux k J U m l δ extraY)
    (cancel:∀ V,phys (Polynomial.X-C x)∣F.form*V → phys (Polynomial.X-C x)∣V)
    (div : phys (Polynomial.X-C x)^m∣localSum J U x w F a) : a=0 := by
  let D:=phys (Polynomial.X-C x)
  let piece (i:ℕ):Raw k := if h:i<m then main w^(m-i)*F.form^(l-i)*unpack (a ⟨i,h⟩) else 0
  have split:localSum J U x w F a=∑ i∈range m,D^i*(1:Raw k)^(m-i)*piece i := by
    rw [←Fin.sum_univ_eq_sum_range];simp [localSum,piece,D,mul_assoc]
  rw [split] at div
  have clear:∀ V,D∣main w*V → D∣V := cancel_coeff _ _ 1 0 (by simp [main,phys,coeff_sub,isCoprime_one_left])
  have zero (i:ℕ) (hi:i<m) (v:D∣piece i) : unpack (a ⟨i,hi⟩)=0 := by
    simp only [piece,dite_eq_left hi,mul_assoc] at v
    have first:=cancel_power D (main w) clear (m-i) (F.form^(l-i)*unpack (a ⟨i,hi⟩)) v
    have second:=cancel_power D F.form cancel (l-i) (unpack (a ⟨i,hi⟩)) first
    apply LineBlocks.small (Polynomial.X-C x) _ _ second
    intro y t;rw [degree_X_sub_C]
    exact mem_degreeLT.mp (unpack_short (a ⟨i,hi⟩) y t)
  have gone:=unique_layers (R:=Raw k) D 1 (by simpa only [D,phys,C_ne_zero] using X_sub_C_ne_zero x) (fun v h=>by simpa using h) m piece (by
    intro i hi v;simp [piece,hi,zero _ hi v]) div
  funext i
  exact unpack_zero _ (zero i.val i.isLt (by rw [gone _ i.isLt];exact dvd_zero _))

theorem of_box {J U} (P:Raw k) (E:k[X]) (em:E.Monic) (m:ℕ) (y:P.natDegree≤J) (t:(swap P).natDegree≤U)
    (obs:∀ (a:Fin (J+1)) (b:Fin (U+1)) (i:Fin (E.natDegree*m)), observe P (E^m) a b i=0) :
    phys E^m∣P := by
  rw [phys,←Polynomial.C_pow,←Polynomial.C_pow,Polynomial.C_dvd_iff_dvd_coeff]
  intro a;apply (Polynomial.C_dvd_iff_dvd_coeff ..).mpr;intro b
  by_cases ha:a<J+1
  · by_cases hb:b<U+1
    · exact of_readings _ _ (em.pow _) _ (by rw [natDegree_pow,Nat.mul_comm]) (obs ⟨a,ha⟩ ⟨b,hb⟩)
    · rw [show (P.coeff a).coeff b=((swap P).coeff b).coeff a from (CurvatureSquares.coeff_swap ..).symm,
        coeff_eq_zero_of_natDegree_lt (t.trans_lt (by omega : U < b)),coeff_zero];exact dvd_zero _
  · rw [coeff_eq_zero_of_natDegree_lt (y.trans_lt (by omega : J < a)),coeff_zero];exact dvd_zero _

theorem local_add (J U:ℕ) {m l δ extraY : ℕ} (x w:k) (F:Equation k δ extraY) (a b:NodeAux k J U m l δ extraY) :
    localSum J U x w F (a+b)=localSum J U x w F a+localSum J U x w F b := by
  simp only [localSum,Pi.add_apply,unpack_add,mul_add,Finset.sum_add_distrib]
theorem local_smul (J U:ℕ) {m l δ extraY : ℕ} (x w:k) (F:Equation k δ extraY) (s:k) (a:NodeAux k J U m l δ extraY) :
    localSum J U x w F (s • a)=s • localSum J U x w F a := by
  simp only [localSum,Pi.smul_apply,unpack_smul,mul_smul_comm,Finset.smul_sum]

theorem restore {R:Type*} [CommRing R] (a b c:R) (sub:a∣b-c) (div:a∣c) : a∣b := by
  simpa only [sub_add_cancel] using dvd_add sub div
theorem restore_zero {R:Type*} [CommRing R] (a b c:R) (zero:b=0) (diff:a∣b-c) : a∣c := by
  rwa [zero,zero_sub,dvd_neg] at diff

private theorem extra {R:Type*} [CommRing R] (E A B W:R) (m l j:ℕ) (hit:E∣B) :
    E^l∣E^j*A^(m-j)*B^(l-j)*W := by
  have h:=mul_dvd_mul (dvd_refl (E^j)) (pow_dvd_pow_of_dvd hit (l-j))
  have factor:E^(j+(l-j))∣E^j*B^(l-j) := (pow_add E j (l-j)).symm ▸ h
  have tot:=(pow_dvd_pow E (show l≤j+(l-j) by omega)).trans factor
  have inner:E^l∣(E^j*B^(l-j))*A^(m-j):=dvd_mul_of_dvd_left tot _
  exact dvd_mul_of_dvd_left ((mul_right_comm (E^j) (B^(l-j)) (A^(m-j))) ▸ inner) W

theorem at_form (J U:ℕ) {m l δ extraY : ℕ} (P:Raw k) (x w:k) (F:Equation k δ extraY)
    (a:NodeAux k J U m l δ extraY) (d:phys (Polynomial.X-C x)^m∣P-localSum J U x w F a)
    (t:k) (S:k[X]) (lm:l≤m) :
    (S.eval x=w → (Polynomial.X-C x)^m∣sample t S P) ∧
    (Polynomial.X-C x∣sample t S F.form → (Polynomial.X-C x)^l∣sample t S P) := by
  let E:=Polynomial.X-C x
  have physE:sample t S (phys E)=E := by simp [sample,phys]
  have mainW:sample t S (main w)=S-C w := by simp [sample,main,phys]
  have ds:=map_dvd (sample t S) d
  change sample t S ((phys E)^m)∣sample t S (P-localSum J U x w F a) at ds
  rw [map_pow,physE,map_sub] at ds
  have form : sample t S (localSum J U x w F a)=
      ∑ j:Fin m,E^j.val*(S-C w)^(m-j.val)*(sample t S F.form)^(l-j.val)*sample t S (unpack (a j)) := by
    dsimp only [localSum];rw [map_sum];apply sum_congr rfl;intro j _
    simp only [map_mul,map_pow,physE,mainW,E]
  constructor
  · intro hit
    have lin:E∣S-C w:=dvd_iff_isRoot.mpr (by simp [IsRoot,hit])
    have dg:E^m∣sample t S (localSum J U x w F a) := by
      rw [form];apply dvd_sum;intro j _
      have h:=mul_dvd_mul (dvd_refl (E^j.val)) (pow_dvd_pow_of_dvd lin (m-j.val))
      rw [←pow_add,show j.val+(m-j.val)=m by omega] at h
      exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h ((sample t S) F.form ^ (l-j.val))) ((sample t S) (unpack (a j))))
    exact restore (R:=k[X]) _ _ _ ds dg
  · intro hit
    have dg:E^l∣sample t S (localSum J U x w F a) := by
      rw [form];apply dvd_sum;intro j _
      exact extra (R:=k[X]) E (S-C w) (sample t S F.form) (sample t S (unpack (a j))) m l j.val hit
    exact restore (R:=k[X]) _ _ _ ((pow_dvd_pow E lm).trans ds) dg

end
end Research6977.AlternativeSource
end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Research6977.ContactBasis
noncomputable section
open Polynomial Finset LineBlocks LineRank LineContact LineSource AlternativeSource
open scoped Polynomial Classical
variable {k : Type} [Field k]

structure Shape where
  q : ℕ
  free : ℕ
  J : ℕ
  U : ℕ
  δ : ℕ
  fitsY : q + free ≤ J
  fitsSeed : δ ≤ U

abbrev Shape.top (s : Shape) := s.q + s.free
abbrev Shape.order (s : Shape) := s.top + 1

abbrev Bi (k : Type) [Field k] := Polynomial (Polynomial k)

structure Direction (k : Type) [Field k] (s : Shape) where
  poly : Bi k
  nonzero : poly ≠ 0
  ordinate : poly.natDegree ≤ s.q
  parameter : (Bivariate.swap poly).natDegree ≤ s.δ

abbrev Witness (k : Type) [Field k] (s : Shape) := Fin (s.free+1) → degreeLT k (s.U - s.δ + 1)
variable (cfg : Shape)
def quotient (a : Witness k cfg) : Bi k := pack (cfg.free+1) (fun i => (a i).val)

theorem quotient_zero (a : Witness k cfg) (zero : quotient cfg a = 0) : a = 0 := by
  funext i; apply Subtype.ext
  simpa [quotient, coeff_pack, i.isLt] using congrArg (fun f : Bi k => f.coeff i.val) zero

private theorem quotient_add (a b : Witness k cfg) : quotient cfg (a+b) = quotient cfg a + quotient cfg b := by
  apply AddMonoidAlgebra.ext; apply DFunLike.ext; intro j
  simp only [quotient, coeff_add, coeff_pack, Pi.add_apply]; split_ifs <;> simp
private theorem quotient_smul (s : k) (a : Witness k cfg) : quotient cfg (s • a) = s • quotient cfg a := by
  apply AddMonoidAlgebra.ext; apply DFunLike.ext; intro j
  simp only [quotient, AddMonoidAlgebra.coeff_smul_apply, coeff_pack, Pi.smul_apply]; split_ifs <;> simp

private theorem proportions (F : Direction k cfg) (a : Witness k cfg) :
    (F.poly * quotient cfg a).natDegree ≤ cfg.top ∧ (Bivariate.swap (F.poly * quotient cfg a)).natDegree ≤ cfg.U := by
  have y : (quotient cfg a).natDegree ≤ cfg.free := natDegree_le_iff_coeff_eq_zero.mpr (by
    intro j hj; simp [quotient, coeff_pack, show ¬j<cfg.free+1 by omega])
  have u : (Bivariate.swap (quotient cfg a)).natDegree ≤ cfg.U-cfg.δ := natDegree_le_iff_coeff_eq_zero.mpr (by
    intro j hj; apply AddMonoidAlgebra.ext; apply DFunLike.ext; intro i
    rw [CurvatureSquares.coeff_swap]
    simp only [quotient, coeff_pack, coeff_zero]; split_ifs with h
    · exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp (a ⟨i,h⟩).property) (by exact_mod_cast hj))
    · simp)
  exact ⟨natDegree_mul_le.trans (Nat.add_le_add F.ordinate y), by
    rw [map_mul]; exact natDegree_mul_le.trans ((Nat.add_le_add F.parameter u).trans (by have := cfg.fitsSeed; omega))⟩

private def constantAxis (z : k[X]) : Raw k := C (z.map (Polynomial.C : k →+* k[X]))
private def base (x w : k) (j : ℕ) := phys (Polynomial.X-C x)^(cfg.top-j) * (Polynomial.X-phys (C w))^j
private def lift (x w : k) (P : Bi k) : Raw k := ∑ j ∈ range cfg.order, base cfg x w j * constantAxis (P.coeff j)
def correction (x w : k) (F : Direction k cfg) (a : Witness k cfg) := lift cfg x w (F.poly * quotient cfg a)

theorem add (x w : k) (F : Direction k cfg) (a b : Witness k cfg) :
    correction cfg x w F (a+b) = correction cfg x w F a + correction cfg x w F b := by
  simp only [correction, quotient_add, mul_add, lift, coeff_add, constantAxis, Polynomial.map_add,
    C_add, sum_add_distrib]
theorem smul (x w : k) (F : Direction k cfg) (s : k) (a : Witness k cfg) :
    correction cfg x w F (s • a) = s • correction cfg x w F a := by
  simp only [correction, quotient_smul, mul_smul_comm, lift, AddMonoidAlgebra.coeff_smul_apply, constantAxis, Finset.smul_sum]
  apply sum_congr rfl; intro j _
  rw [←mul_smul_comm]; congr 1
  simp [Algebra.smul_def, Polynomial.algebraMap_apply, C_mul]

theorem zero (x w : k) (F : Direction k cfg) : correction cfg x w F 0 = 0 := by
  have eq := add cfg x w F (0 : Witness k cfg) 0
  simpa only [add_zero] using (add_right_cancel (show 0 + correction cfg x w F 0 = correction cfg x w F 0 + correction cfg x w F 0 by simpa using eq)).symm

theorem caps (x w : k) (F : Direction k cfg) (a : Witness k cfg) :
    (correction cfg x w F a).natDegree ≤ cfg.J ∧ (swap (correction cfg x w F a)).natDegree ≤ cfg.U := by
  let P := F.poly * quotient cfg a
  have lim := proportions cfg F a
  have y : (Polynomial.X-phys (C w) : Raw k).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (max_le natDegree_X_le (by simp [phys]))
  have no : swap (Polynomial.X-phys (C w) : Raw k) = C (Polynomial.X-C (C w)) := by
    change Bivariate.swap (Polynomial.X-C (C (C w)))=_
    rw [map_sub,Bivariate.swap_Y,Bivariate.swap_C,Polynomial.map_C,C_sub]
  constructor
  · apply natDegree_sum_le_of_forall_le; intro j hj
    have d₀ : (phys (Polynomial.X-C x) : Raw k).natDegree = 0 := natDegree_C _
    have d₁ : (constantAxis (P.coeff j)).natDegree = 0 := natDegree_C _
    have d₂ : (base cfg x w j).natDegree ≤ j := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, d₀, Nat.mul_zero, Nat.zero_add, natDegree_pow]
      simpa using Nat.mul_le_mul_left j y
    have small : j ≤ cfg.J := (Nat.le_of_lt_succ (mem_range.mp hj)).trans cfg.fitsY
    apply natDegree_mul_le.trans
    exact (Nat.add_le_add d₂ d₁.le).trans (by simpa only [Nat.add_zero] using small)
  · change (swap (lift cfg x w P)).natDegree ≤ cfg.U
    simp only [lift, map_sum, map_mul]
    apply natDegree_sum_le_of_forall_le; intro j _
    have z : (swap (base cfg x w j)).natDegree = 0 := by
      simp only [base, map_mul, map_pow, no]
      have axis : (swap (phys (Polynomial.X-C x)) : Raw k).natDegree=0 := by simp [swap,phys,Bivariate.swap_C]
      have both := natDegree_mul_le (p:=swap (phys (Polynomial.X-C x))^(cfg.top-j)) (q:=C (Polynomial.X-C (C w))^j)
      simp only [natDegree_pow, axis, natDegree_C, Nat.mul_zero, Nat.zero_add] at both
      exact Nat.eq_zero_of_le_zero both
    have coeff : (P.coeff j).natDegree ≤ cfg.U := by
      apply natDegree_le_iff_coeff_eq_zero.mpr; intro i h
      rw [←CurvatureSquares.coeff_swap, coeff_eq_zero_of_natDegree_lt (lim.2.trans_lt h), coeff_zero]
    have cdeg : (swap (constantAxis (P.coeff j))).natDegree ≤ cfg.U := by
      change (Bivariate.swap (C ((P.coeff j).map (Polynomial.C : k →+* k[X])))).natDegree ≤ _
      rw [Bivariate.swap_C]; exact natDegree_map_le.trans (natDegree_map_le.trans coeff)
    exact natDegree_mul_le.trans (by rw [z, Nat.zero_add]; exact cdeg)

private theorem formula (x w t : k) (S V : k[X]) (P : Bi k)
    (deg : P.natDegree ≤ cfg.top) (word : S-C w = (Polynomial.X-C x)*V) :
    sample t S (lift cfg x w P) = (Polynomial.X-C x)^cfg.top * (P.map (evalRingHom t)).eval₂ C V := by
  let E := Polynomial.X-C x
  have const (z : k[X]) : sample t S (constantAxis z) = C (z.eval t) := by
    simp only [sample, constantAxis, coe_eval₂RingHom, eval₂_C, coe_evalRingHom]
    exact Polynomial.eval_map_apply C t
  have expand := (P.map (evalRingHom t)).as_sum_range_C_mul_X_pow' (n:=cfg.order) (by
    exact Nat.lt_succ_of_le (natDegree_map_le.trans deg))
  rw [expand, eval₂_finsetSum, Finset.mul_sum]
  simp only [lift, map_sum]
  apply sum_congr rfl; intro j hj
  simp only [base, map_mul, map_pow, map_sub, const, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, coeff_map, coe_evalRingHom]
  simp only [sample,phys,coe_eval₂RingHom,eval₂_X,eval₂_C,coe_evalRingHom,eval_C]
  change E^(cfg.top-j)*(S-C w)^j*C ((P.coeff j).eval t) = E^cfg.top*(C ((P.coeff j).eval t)*V^j)
  rw [word, mul_pow, ←mul_assoc, ←pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj) : j≤cfg.top)]
  ring

theorem contact (x w t : k) (S : k[X]) (F : Direction k cfg) (a : Witness k cfg)
    (hit : S.eval x = w) (slope : (F.poly.map (evalRingHom t)).eval (S.derivative.eval x) = 0) :
    (Polynomial.X-C x)^cfg.order ∣ sample t S (correction cfg x w F a) := by
  let E := Polynomial.X-C x
  obtain ⟨V, word⟩ : E ∣ S-C w := dvd_iff_isRoot.mpr (by simp [IsRoot,hit])
  have v : V.eval x = S.derivative.eval x := by
    have eq := congrArg (fun P : k[X] => P.derivative.eval x) word
    simpa [E, derivative_mul] using eq.symm
  rw [correction, formula cfg x w t S V _ (proportions cfg F a).1 word, show (cfg.order:ℕ)=cfg.top+1 by rfl, pow_succ]
  apply mul_dvd_mul_left
  apply dvd_iff_isRoot.mpr
  change (( (F.poly * quotient cfg a).map (evalRingHom t)).eval₂ C V).eval x=0
  rw [←Polynomial.comp,eval_comp, v, Polynomial.map_mul,eval_mul,slope,zero_mul]

theorem recover [Infinite k] (x w : k) (F : Direction k cfg) (a : Witness k cfg)
    (drop : ∀ t c : k, (Polynomial.X-C x)^cfg.order ∣
      sample t (C w+(Polynomial.X-C x)*C c) (correction cfg x w F a)) : a=0 := by
  let E := Polynomial.X-C x
  have zero (t c : k) : ((F.poly * quotient cfg a).map (evalRingHom t)).eval c=0 := by
    have h := drop t c
    rw [correction,formula cfg x w t _ (C c) _ (proportions cfg F a).1 (by ring),
      show (cfg.order:ℕ)=cfg.top+1 by rfl,pow_succ] at h
    have h' := (mul_dvd_mul_iff_left (pow_ne_zero cfg.top (X_sub_C_ne_zero x))).mp h
    have atx := (dvd_iff_isRoot.mp h')
    change (((F.poly * quotient cfg a).map (evalRingHom t)).eval₂ C (C c)).eval x=0 at atx
    change ((((F.poly * quotient cfg a).map (evalRingHom t)).comp (C c)).eval x)=0 at atx
    simpa [eval_comp] using atx
  have gone : F.poly * quotient cfg a = 0 := by
    apply AddMonoidAlgebra.ext; apply DFunLike.ext; intro j
    apply Polynomial.funext; intro t
    have eq : (F.poly * quotient cfg a).map (evalRingHom t)=0 := Polynomial.funext (fun c=>by simpa using zero t c)
    simpa only [coeff_map, coe_evalRingHom, coeff_zero, eval_zero] using congrArg (fun Q : k[X] => Q.coeff j) eq
  exact quotient_zero cfg a ((mul_eq_zero.mp gone).resolve_left F.nonzero)
end
end Research6977.ContactBasis
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Research6977.MixedContactSource
noncomputable section
open Polynomial Finset LineBlocks LineRank LineSource LineContact AlternativeSource
open scoped Polynomial Classical
variable {k : Type} [Field k]
structure Shape (extraY : ℕ := 0) extends ContactBasis.Shape where
  extra : ℕ
  enoughY : toShape.order+extra+extra+extra*extraY ≤ J
  enoughSeed : extra*δ ≤ U
  poles : J*2130706433≤U

abbrev Shape.axis {extraY : ℕ} (c : Shape extraY) := c.δ
variable {extraY : ℕ} (cfg : Shape extraY)
local notation "basis" => cfg.toShape
local notation "ordCap" => cfg.J
local notation "seedWidth" => cfg.U
local notation "ord" => cfg.toShape.order
local notation "bonus" => cfg.extra

def width (r h e : ℕ) (j : Fin (ordCap+1)) := ord*179720 + bonus*r + 2*e*ordCap - (131071+h)*j.val
abbrev Source (k : Type) [Field k] (r h e : ℕ) := Coeffs k ordCap seedWidth (width cfg r h e)
abbrev Inputs (k : Type) [Field k] (ι κ : Type) (active : Finset κ) (r h e : ℕ) :=
  Source cfg k r h e × (ι → NodeAux k ordCap seedWidth (ord+bonus) bonus cfg.axis extraY) × (κ → NodeAux k ordCap seedWidth ord 0 cfg.axis) × ((i : active) → ContactBasis.Witness k basis) × ((i:Fin 2) → Layers k ordCap seedWidth e (weight i))
abbrev Read (k ι : Type) (m : ℕ) := ι → Fin (ordCap+1) → Fin (seedWidth+1) → Fin m → k
abbrev Outputs (k ι κ : Type) (e : ℕ) := Read cfg k ι (ord+bonus) × Read cfg k κ ord × Read cfg k (Fin 2) (e*ordCap)
private def dummy : Equation k cfg.axis := ⟨1,by simp,by simp⟩

private def bonusTerm {κ : Type} (active : Finset κ) [DecidablePred (· ∈ active)]
    (x w : κ → k) (dir : active → ContactBasis.Direction k basis)
    (a : active → ContactBasis.Witness k basis) (i : κ) : Raw k :=
  if yes : i ∈ active then ContactBasis.correction basis (x i) (w i) (dir ⟨i,yes⟩) (a ⟨i,yes⟩) else 0

private theorem bonus_add {κ : Type} (active : Finset κ) [DecidablePred (· ∈ active)]
    (x w : κ → k) (dir : active → ContactBasis.Direction k basis)
    (a b : active → ContactBasis.Witness k basis) (i : κ) :
    bonusTerm cfg active x w dir (a+b) i=bonusTerm cfg active x w dir a i+bonusTerm cfg active x w dir b i := by
  unfold bonusTerm;split_ifs <;> simp [ContactBasis.add]

private theorem bonus_smul {κ : Type} (active : Finset κ) [DecidablePred (· ∈ active)]
    (x w : κ → k) (dir : active → ContactBasis.Direction k basis)
    (a : active → ContactBasis.Witness k basis) (s:k) (i : κ) :
    bonusTerm cfg active x w dir (s • a) i=s • bonusTerm cfg active x w dir a i := by
  unfold bonusTerm;split_ifs <;> simp [ContactBasis.smul]

private def system {ι κ : Type} {r h e} (active : Finset κ) [DecidablePred (· ∈ active)] (x w : ι→k) (z v : κ→k) (F : ι→Equation k cfg.axis extraY)
    (dir : active→ContactBasis.Direction k basis) (bs : (i:Fin 2)→WeightedPole k e (weight i)) :
    Inputs cfg k ι κ active r h e →ₗ[k] Outputs cfg k ι κ e where
  toFun a := (fun i y t b => observe (row a.1 - localSum ordCap seedWidth (x i) (w i) (F i) (a.2.1 i))
      ((Polynomial.X-C (x i))^(ord+bonus)) y t b,
    fun i y t b => observe (row a.1 - (localSum ordCap seedWidth (z i) (v i) (dummy cfg) (a.2.2.1 i) +
      bonusTerm cfg active z v dir a.2.2.2.1 i)) ((Polynomial.X-C (z i))^ord) y t b,
    fun i y t b => let B := bs i; observe (row a.1-blockSum B.E B.eqn (a.2.2.2.2 i)) (B.E^ordCap) y t b)
  map_add' a b := by
    apply Prod.ext
    · funext i y t n; simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,row_add,local_add,observe_sub,observe_add]; abel
    apply Prod.ext
    · funext i y t n; simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,row_add,local_add,bonus_add,observe_sub,observe_add]; abel
    · funext i y t n; simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,row_add,block_add,observe_sub,observe_add]; abel
  map_smul' c a := by
    apply Prod.ext
    · funext i y t n; simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,row_smul,local_smul,observe_sub,observe_smul,RingHom.id_apply,smul_eq_mul,mul_sub]
    apply Prod.ext
    · funext i y t n; simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,row_smul,local_smul,bonus_smul,observe_sub,observe_add,observe_smul,RingHom.id_apply,smul_eq_mul,mul_sub,mul_add]
    · funext i y t n; simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,row_smul,block_smul,observe_sub,observe_smul,RingHom.id_apply,smul_eq_mul,mul_sub]

private theorem congruence (x : k) (m : ℕ) (P : Raw k) (y:P.natDegree≤ordCap) (s:(swap P).natDegree≤seedWidth)
    (obs : ∀ (a:Fin (ordCap+1)) (b:Fin (seedWidth+1)) (j:Fin m), observe P ((Polynomial.X-C x)^m) a b j=0) :
    phys (Polynomial.X-C x)^m ∣ P := by
  apply of_box (J:=ordCap) (U:=seedWidth) P _ (monic_X_sub_C x) m y s
  intro a b i; exact obs a b ⟨_,by simpa only [natDegree_X_sub_C,Nat.one_mul] using i.isLt⟩

private theorem read_sum (x w:k) (a:NodeAux k ordCap seedWidth ord 0 cfg.axis) (t:k) (S:k[X])
    (hit:S.eval x=w) : (Polynomial.X-C x)^ord ∣ sample t S (localSum ordCap seedWidth x w (dummy cfg) a) :=
  (at_form ordCap seedWidth (localSum ordCap seedWidth x w (dummy cfg) a) x w (dummy cfg) a (by simp) t S (by omega)).1 hit

private theorem remove_summand {R : Type*} [CommRing R] {g a b d : R}
    (h : g ∣ a-(b+d)) (hb : g ∣ b) : g ∣ a-d := by
  have eq : a-d=(a-(b+d))+b := by ring
  rw [eq]; exact dvd_add h hb

/-- One row imposes a first-direction condition on hits at ordinary nodes
and the complementary ordinate condition on misses at radial nodes. -/
theorem exists_row [Infinite k] {ι κ : Type} [Fintype ι] [Fintype κ]
    (r h e:ℕ) (active:Finset κ) [DecidablePred (· ∈ active)]
    (budget:Module.finrank k (Outputs cfg k ι κ e)<Module.finrank k (Inputs cfg k ι κ active r h e))
    (x w:ι→k) (z v:κ→k) (F:ι→Equation k cfg.axis extraY)
    (cancel:∀ i P,phys (Polynomial.X-C (x i))∣(F i).form*P → phys (Polynomial.X-C (x i))∣P)
    (dir:active→ContactBasis.Direction k basis) (bs:(i:Fin 2)→WeightedPole k e (weight i)) :
    ∃ src:Source cfg k r h e, row src≠0 ∧
      (∀ i t S,S.eval (x i)=w i → (Polynomial.X-C (x i))^(ord+bonus) ∣ sample t S (row src)) ∧
      (∀ i t S,Polynomial.X-C (x i)∣sample t S (F i).form → (Polynomial.X-C (x i))^bonus∣sample t S (row src)) ∧
      (∀ i t S,S.eval (z i)=v i → (∀ hi:i∈active,((dir ⟨i,hi⟩).poly.map (evalRingHom t)).eval (S.derivative.eval (z i))=0) →
        (Polynomial.X-C (z i))^ord∣sample t S (row src)) ∧
      ∀ i t S,(bs i).E∣sample t S (bs i).eqn.form → (bs i).E^ordCap∣sample t S (row src) := by
  let f:=system cfg (r:=r) (h:=h) active x w z v F dir bs
  have kern:LinearMap.ker f≠⊥:=fun eq=>budget.not_ge
    (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp eq))
  obtain ⟨a,ha,ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot kern
  have zero:f a=0:=ha
  let L₁ (i:ι):=localSum ordCap seedWidth (x i) (w i) (F i) (a.2.1 i)
  let L₂ (i:κ):=localSum ordCap seedWidth (z i) (v i) (dummy cfg) (a.2.2.1 i)
  let D₂ (i:κ):=bonusTerm cfg active z v dir a.2.2.2.1 i
  have dl (i:ι):phys (Polynomial.X-C (x i))^(ord+bonus)∣row a.1-L₁ i := by
    have width := local_caps ordCap seedWidth cfg.enoughY cfg.enoughSeed (x i) (w i) (F i) (a.2.1 i)
    apply congruence cfg _ _ _ ((natDegree_sub_le ..).trans (max_le (row_caps a.1).1 width.1))
    · rw [map_sub];exact (natDegree_sub_le ..).trans (max_le (row_caps a.1).2 width.2)
    · intro y t j;exact congrFun (congrFun (congrFun (congrFun (congrArg Prod.fst zero) i) y) t) j
  have dr (i:κ):phys (Polynomial.X-C (z i))^ord∣row a.1-(L₂ i+D₂ i) := by
    have width:=local_caps ordCap seedWidth (by have := cfg.enoughY;omega : ord+0≤ordCap) (by simp) (z i) (v i) (dummy cfg) (a.2.2.1 i)
    have corr : (D₂ i).natDegree ≤ ordCap ∧ (swap (D₂ i)).natDegree ≤ seedWidth := by
      dsimp only [D₂,bonusTerm];split_ifs with yes
      · exact ContactBasis.caps basis _ _ _ _
      · simp
    apply congruence cfg _ _ _ ((natDegree_sub_le ..).trans (max_le (row_caps a.1).1 ((natDegree_add_le ..).trans (max_le width.1 corr.1))))
    · rw [map_sub,map_add];exact (natDegree_sub_le ..).trans (max_le (row_caps a.1).2 ((natDegree_add_le ..).trans (max_le width.2 corr.2)))
    · intro y t j;exact congrFun (congrFun (congrFun (congrFun (congrArg (fun p:Outputs cfg k ι κ e=>p.2.1) zero) i) y) t) j
  have poles:=congrArg (fun p:Outputs cfg k ι κ e=>p.2.2) zero
  have consume (i:κ) (t:k) (S:k[X]) (hit:S.eval (z i)=v i) :
      (Polynomial.X-C (z i))^ord∣sample t S (row a.1)-sample t S (D₂ i) := by
    have give:=map_dvd (sample t S) (dr i)
    have physical : sample t S (phys (Polynomial.X-C (z i))) = Polynomial.X-C (z i) := by simp [sample,phys]
    rw [map_pow,physical,map_sub,map_add] at give
    have free:=read_sum cfg (z i) (v i) (a.2.2.1 i) t S hit
    change (Polynomial.X-C (z i))^ord ∣ sample t S (L₂ i) at free
    exact remove_summand (g:=(Polynomial.X-C (z i))^ord) (a:=sample t S (row a.1)) (b:=sample t S (L₂ i)) (d:=sample t S (D₂ i)) give free
  have live:row a.1≠0 := by
    intro killed
    have gone (i:active):a.2.2.2.1 i=0 := by
      apply ContactBasis.recover basis (z i.val) (v i.val) (dir i)
      intro t c
      have d:=consume i.val t (C (v i.val)+(Polynomial.X-C (z i.val))*C c) (by simp)
      simpa only [killed,map_zero,zero_sub,dvd_neg,D₂,bonusTerm,dite_eq_left i.property] using d
    apply ne;apply Prod.ext (row_zero a.1 killed);apply Prod.ext
    · funext i;exact local_zero ordCap seedWidth (x i) (w i) (F i) (a.2.1 i) (cancel i) (restore_zero (R:=Raw k) _ _ _ killed (dl i))
    apply Prod.ext
    · funext i;apply local_zero ordCap seedWidth (z i) (v i) (dummy cfg) (a.2.2.1 i) (fun P d=>by simpa [dummy] using d)
      have d:=restore_zero (R:=Raw k) _ _ _ killed (dr i)
      have dz : D₂ i=0 := by
        dsimp only [D₂,bonusTerm];split_ifs with yes
        · rw [gone,ContactBasis.zero]
        · rfl
      simpa only [dz,add_zero,L₂] using d
    apply Prod.ext
    · exact funext gone
    · funext i;apply residue_zero (by have lim:=cfg.poles; fin_cases i <;> simp [weight] <;> omega : ordCap*weight i≤seedWidth) (bs i).E (bs i).eqn
          (bs i).monic (bs i).degree (bs i).regular
      funext y t b;have obs:=congrFun (congrFun (congrFun (congrFun poles i) y) t) b
      change observe (row a.1-blockSum _ _ _) _ _ _ _=0 at obs
      simpa [killed,observe,residue,neg_modByMonic] using obs
  refine ⟨a.1,live,?_,?_,?_,?_⟩
  · intro i t S;exact (at_form ordCap seedWidth _ _ _ _ _ (dl i) t S (by omega)).1
  · intro i t S;exact (at_form ordCap seedWidth _ _ _ _ _ (dl i) t S (by omega)).2
  · intro i t S hit slope
    apply restore (R:=k[X]) _ _ _ (consume i t S hit)
    dsimp only [D₂,bonusTerm];split_ifs with yes
    · exact ContactBasis.contact basis _ _ _ _ _ _ hit (slope yes)
    · simp
  · intro i t S hit;apply block_read (bs i) a.1 (a.2.2.2.2 i) (by have lim:=cfg.poles; fin_cases i <;> simp [weight] <;> omega) _ t S hit
    intro y j b;exact congrFun (congrFun (congrFun (congrFun poles i) y) j) b
end
end Research6977.MixedContactSource
end

end Merged_CP_LightPacketQuadRows
