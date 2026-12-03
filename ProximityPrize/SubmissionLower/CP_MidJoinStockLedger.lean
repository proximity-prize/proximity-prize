import ProximityPrize.SubmissionLower.CP_MidJoinStockHelper
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinRates_12e2a37960c09fbd
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockFreeRows0_b4ef5cc009453c8a
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.R6960MarkedEvaluationLedger
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969Pack0559
set_option Elab.async false

-- merge9 module CP_MidJoinStockRefit
section Merged_CP_MidJoinStockRefit

section Z6969Source0680
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000

namespace Lower6960.Stock6971Refit

open Research6969
open Research6969.TransitionBanks
open K1_14 (L)
open K1_14_1 (PoleData CRTLift evaluated)
open Lower6960.HelperSource
open P1_7_4 (Mass)

abbrev count : ℕ := 21
abbrev firstHeight : ℕ := 2433
abbrev lastHeight : ℕ := 2579
abbrev agreement : ℕ := 179720

def reserve (i : Fin count) : ℕ := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 21, 36, 41, 41, 65, 76, 76, 76, 76] i
def bank (i : Fin count) : P1_7.Bank :=
  ![bank2 1121, bank8 1238, bank14 1349, bank21 1459, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank73 3927, bank85 2394, bank74 4330, bank116 3050, bank132 6342, bank148 5351, bank117 13588, bank198 7884, bank207 9165, bank179 23197, bank173 27639, bank169 29097] i

theorem free_checked (i : Fin count) : Stock6971Sources.Free firstHeight (reserve i) (bank i) := by
  fin_cases i
  · exact Checkpoint.MidJoinStockFreeRows.free_0_2_1121
  · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
  · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
  · exact Checkpoint.MidJoinStockFreeRows.free_3_21_1459
  · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
  · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
  · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
  · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
  · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
  · exact Checkpoint.MidJoinStockFreeRows.free_20_73_3927
  · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
  · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
  · exact Checkpoint.MidJoinStockFreeRows.free_21_116_3050
  · exact Checkpoint.MidJoinStockFreeRows.free_36_132_6342
  · exact Checkpoint.MidJoinStockFreeRows.free_41_148_5351
  · exact Checkpoint.MidJoinStockFreeRows.free_41_117_13588
  · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
  · exact Checkpoint.MidJoinStockFreeRows.free_76_207_9165
  · exact Checkpoint.MidJoinStockFreeRows.free_76_179_23197
  · exact Checkpoint.MidJoinStockFreeRows.free_76_173_27639
  · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097

def cutoff (h : ℕ) (i : Fin count) : ℕ :=
  cutoffCount (bank i).shape agreement h (reserve i) - 1

theorem cutoff_fit {h : ℕ} (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (i : Fin count) :
    cutoff h i + 2 * h * reserve i < (bank i).shape.m * agreement := by
  have cert := free_checked i
  have hw := width_at_height _ _ _ _ _ lo (hi.trans (by decide)) cert.reserve_fit cert.width
  exact Lower6960.FreeSource.buffered_fit (bank i) agreement h (reserve i) hw

theorem free_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (i : Fin count) :
    ∃ P ∈ evaluated Crt word (bank i).shape (cutoff h i), P ≠ 0 :=
  (free_checked i).row Crt word ((by decide : 0 < firstHeight).trans_le lo) lo (hi.trans (by decide))

def suppliedHistory : List Mass :=
  [![13965, 132038, 617429, 2575787],
   ![23965/2, 117225, 530602, 2285348],
   ![17372/3, 56658, 464056, 1819801],
   ![7059/2, 275387/8, 2507156/9, 10773256/9],
   ![16211/9, 316579/18, 721709/4, 2832489/4],
   ![24292/27, 757702/81, 860801/9, 3978130/9],
   ![73478/121, 885276/121, 3989008/49, 21133008/49],
   ![73478/121, 885276/121, 3989008/49, 3562780/9],
   ![73478/121, 871744/121, 79672, 261121],
   ![77324/147, 2631610/441, 2892938/49, 261121],
   ![77324/147, 2631610/441, 2892938/49, 261121],
   ![61324/121, 2631610/441, 12193984/225, 261121],
   ![61324/121, 714731/121, 12193984/225, 9302500/49],
   ![61324/121, 714731/121, 8979376/169, 9302500/49],
   ![61324/121, 8541656/1681, 38410064/841, 39511784/225],
   ![1322245/3362, 8541656/1681, 38410064/841, 39511784/225],
   ![1322245/3362, 893488/189, 21080676/529, 349292736/2209],
   ![1322245/3362, 12482743/2738, 3717935/96, 349292736/2209],
   ![470505/1369, 12482743/2738, 3717935/96, 349292736/2209],
   ![461692/1369, 12482743/2738, 3717935/96, 349292736/2209],
   ![459151/1369, 12482743/2738, 3717935/96, 349292736/2209]]

def suppliedDegreeRates : List ℕ := [287567366, 388126102, 388260904, 388304270, 386845787, 389010179, 388311592, 388691591, 162716559, 163566869, 163638726, 163457698, 81970807, 80817237, 79023214, 82363343, 87671467, 115428840, 148643765, 100000000, 227860168]
def suppliedHeightRates : List ℕ := [1255852, 884129, 883759, 883640, 887643, 881702, 883620, 882576, 2359064, 2344905, 2343709, 2346723, 4872421, 4941025, 5061108, 4849076, 4539710, 3396494, 2593402, 3960723, 1632730]
def retainedCredit (i : Fin 4) : ℕ := ![120952734377760, 1614589970072, 205074151200, 5399834440] i
abbrev prefixCap : ℕ := 166096874625895206

end Lower6960.Stock6971Refit
end Z6969Source0680

section Z6969Source0681
set_option autoImplicit true
set_option Elab.async false

section Merged_R6960MainGeometry

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

namespace Lower6960.Stock6971Refit
open Finset Polynomial
open K1 (I K)
open K1_14 (L Shape Jet jetAt seedHasse)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient toJet jetMarkHom)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart)
open K1_14_2_2R (chainCompatible)
open HelperPrefix (timesShape)
open Stock6971Helper (helperBank helperCutoff)
open MainPrefixSource (hasse_at_mark)
open Mid6971RescueGeometry (Model Family word OnMark contact_at_mark zero_of_contact)
open DifferentialContact (Native)
open PrefixRows (Prepared)
open P1_7_4 (ODEGuard degreeVector introJump introWeight)
open scoped Classical

def terminalShape : Shape := ⟨3000, 4184, 900, 530820⟩

def copies (i : Fin count) : ℕ := (reserve i + 11) / 11

theorem reserve_small (i : Fin count) : reserve i < K1.p := by
  fin_cases i <;> decide +kernel

def freeShape (i : Fin 21) : Shape := (bank i).shape

def movingShape (i : Fin 21) : Shape := timesShape (copies i) helperBank.shape

def stage (i : Fin 21) : P1_7.Stage := ⟨reserve i,bank i,⟨movingShape i,0,0⟩⟩

def cutShape (i : ℕ) : Shape :=
  if hi : i+1<21 then HighCore82258_3.envelope (stage ⟨i+1,hi⟩) else terminalShape

theorem cutShape_fit (i : ℕ) : (cutShape i).J≤(cutShape i).B := by
  unfold cutShape
  split
  · exact Nat.le_add_left _ _
  · decide

def introIndices : List (Fin 21) := [1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def introAccount (k : Fin 4) : List (Fin 21) → (Fin 3→ℕ) → (Fin 3→ℕ) → ℕ
  | [], cap, old =>
      introJump cap old (movingShape 0) k +
        K1_14_2_2_2.ordinaryBudget (cap 2) (cap 0) k
  | i::rest, cap, old =>
      let s := freeShape i
      introJump cap old s k + introAccount k rest
        (fun j=>min (cap j) (degreeVector s j/(reserve i+1)))
        (fun j=>max (old j) (introWeight s k j))

def initialCap (k : Fin 4) : ℕ :=
  introAccount k introIndices (degreeVector (freeShape 0)) (fun _=>0)

theorem initial_small (k : Fin 4) : initialCap k < K1.p := by
  fin_cases k <;> decide +kernel

theorem free_ode_guard (i : Fin 21) : ODEGuard (freeShape i).B (freeShape i).J := by
  fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩

theorem moving_ode_guard (i : Fin 21) : ODEGuard (movingShape i).B (movingShape i).J := by
  fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩

theorem free_seed_small (i : Fin 21) : (freeShape i).U<K1.p := by
  fin_cases i <;> decide +kernel

theorem moving_seed_small (i : Fin 21) : (movingShape i).U<K1.p := by
  fin_cases i <;> decide +kernel

theorem reserve_pos {i : Fin 21} (hi : 0 < i.val) : 0<reserve i := by
  have checks (j : Fin 21) : (j.val=0) ∨ 0<reserve j := by
    fin_cases j <;> decide +kernel
  exact (checks i).resolve_left (by omega)

/-- The main branch retains the single preparation object, including the
original helper, its one possible exception, and the 21 stripped free rows. -/
structure Rows {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) where
  source : Fin 21→Jet
  out : Prepared source freeShape copies
    (evaluated Crt (word M) helperBank.shape (helperCutoff M.overhead.toNat)) helperBank.shape
  contact : ∀ i γ, γ∈Γ → jetAt out.exception (M.label γ) (F.scalar γ)≠0 →
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i+1) (out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i+1) (out.helper^copies i)
  fixedFree : ∀ i, FixedPart (out.free i) (freeShape i)
  fixedMoving : ∀ i, FixedPart (out.helper^copies i) (movingShape i)

theorem rows {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2433≤M.overhead.toNat) (hi : M.overhead.toNat≤2579)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    Nonempty (Rows F Crt) := by
  have hiAll : M.overhead.toNat ≤ 33775 := hi.trans (by decide)
  choose P inside nz using free_rows Crt (word M) lo hi
  obtain ⟨out⟩ := PrefixRows.prepare P freeShape copies _ _ nz
    (fun i => evaluated_shape Crt (word M) (inside i))
    (Stock6971Helper.helper_nonzero Crt (word M) lo hiAll)
    (fun Q hQ => evaluated_shape Crt (word M) hQ)
    (fun _ _ g h cop => Stock6971Helper.helper_not_two Crt (word M) lo hiAll
      g.1 h.1 cop g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2)
  refine ⟨⟨P,out,?_,?_,?_⟩⟩
  · intro i γ mem regular
    have fit : reserve i+1 ≤ copies i*11 := by
      change reserve i+1≤((reserve i+11)/11)*11
      omega
    refine out.contacts i _ (RingHom.ker_isPrime _) ?_ (reserve i+1) 11 fit ?_ ?_
    · intro van
      apply regular
      simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp van
    · exact contact_at_mark F Crt noPole residues (inside i) (cutoff_fit lo hi i) γ mem
    · intro H hm
      have wh := Stock6971Helper.helper_width lo hiAll
      have width : helperCutoff M.overhead.toNat+2*M.overhead.toNat*10 < helperBank.shape.m*179720 :=
        FreeSource.buffered_fit helperBank 179720 _ 10 wh
      exact contact_at_mark F Crt noPole residues hm width γ mem
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (out.free_ne i) (out.free_caps i))
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ out.helper_ne) (out.moving_caps i))

def Rows.marks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) : Finset K :=
  Γ.filter (fun γ=>jetAt R.out.exception (M.label γ) (F.scalar γ)≠0)

def Rows.family {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) : Family M R.marks :=
  ⟨F.scalar,fun γ hγ=>F.mark γ (mem_filter.mp hγ).1,F.distinct.mono (filter_subset _ _)⟩

theorem Rows.main_contact {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 21) (γ : K) (mem : γ∈R.marks) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i+1) (R.out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i+1) (R.out.helper^copies i) :=
  R.contact i γ (mem_filter.mp mem).1 (mem_filter.mp mem).2

theorem Rows.intro_tests {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 21) (j : Fin 2) (a : ℕ) (ha : a≤reserve i) (γ : K) (mem : γ∈R.marks) :
    jetAt (seedHasse j a (R.out.free i)) (M.label γ) (R.family.scalar γ)=0 :=
  hasse_at_mark (R.main_contact i γ mem).1 j a ha (ha.trans_lt (reserve_small i))

def Rows.Passes {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 21) (J : Ideal Ambient) : Prop :=
  orderOn J (R.out.free i) (reserve i+1) ∧
  orderOn J (R.out.helper^copies i) (reserve i+1) ∧ chainCompatible (R.out.free i) (R.out.helper^copies i) J

theorem Rows.failed_cut {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 21) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬R.Passes i J) :
    ∃ C : Jet,(RowCaps C (freeShape i) ∨ RowCaps C (movingShape i)) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  rcases PrefixStage.order_or_cut active dualJ (reserve_small i) (R.out.free_caps i) (R.out.moving_caps i)
    (pow_ne_zero _ R.out.helper_ne) (moving_ode_guard i).jpos with passes | ⟨C,cap,proper,zero⟩
  · exact (fail passes).elim
  · refine ⟨C,cap,proper,?_⟩
    intro γ hγ on
    obtain ⟨free,moving⟩ := R.main_contact i γ hγ
    exact zero _ _ on free moving

end Lower6960.Stock6971Refit

end
end Merged_R6960MainGeometry

section Merged_R6960MainGeometryIntro

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Stock6971Refit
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
open Mid6971RescueGeometry (Model Family OnMark label_injective zero_of_contact)
open P1_7_4_1 (irreducible_cut terminal_piece)
open P0_10R_1 (seed_projection)
open scoped Classical BigOperators

private theorem intro_components
    {P Q : Jet} (hQ : Q ≠ 0) (hnc : NoMovingCommon P Q)
    (hQc : RowCaps Q (movingShape 0)) (later : Fin 21 → Jet)
    (rows : ∀ i, later i ≠ 0 ∧ RowCaps (later i) (freeShape i)) :
    ∀ (is : List (Fin 21)),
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
    have gt := moving_ode_guard 0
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
          simp only [introAccount]
          ac_rfl
    · intro z R _ hq ⟨f, hf, hz⟩
      exact hC f hf z R ⟨hz, hq⟩
  | cons i is ih =>
    intro D cap hD hcap
    let s := freeShape i
    let r := reserve i
    let T := D.filter fun f => ∀ j a, a ≤ r → f ∣ seedHasse j a (later i)
    have hT : T ⊆ D := Finset.filter_subset _ _
    have gt := free_ode_guard i
    obtain ⟨hrow, hc⟩ := rows i
    have hTcap (j : Fin 3) :
        factorMass T j ≤ min (cap j) (degreeVector s j / (r+1)) :=
      le_min ((factorMass_mono hT j).trans (hcap j))
        (retained_mass (hD.mono hT) hrow hc (free_seed_small i) r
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) (G : ODE) : Finset K :=
  R.marks.filter (fun γ=>fixedAt G (R.family.scalar γ)=0)

def Rows.fixedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) : Finset K :=
  (univ : Finset (Fin 21)).biUnion (fun i=>
    R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation)

theorem Rows.mem_fixed_free {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 21)
    (root : fixedAt (R.fixedFree i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨mark,root⟩)⟩

theorem Rows.mem_fixed_moving {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 21)
    (root : fixedAt (R.fixedMoving i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨mark,root⟩)⟩

def Rows.Clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) (J : Ideal Ambient) : Prop :=
  ∀ i, ¬ fixedOn (R.fixedFree i).equation J ∧ ¬ fixedOn (R.fixedMoving i).equation J

private theorem Rows.fixed_of_not_clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) :
    ∃ S : Finset (Ideal Ambient),SectionGeometry S ∧ Fits S initialCap ∧
      ∃ content : Seeds, content≠0 ∧ content.totalDegree≤(freeShape 0).U ∧
      ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨ ∃ J∈S,OnMark R.family J γ := by
  obtain ⟨a⟩ := strip (R.out.free_ne 0) (R.out.free_caps 0) (R.fixedFree 0)
  obtain ⟨A,hA,hcap,hroot⟩ := initial_factors a
  obtain ⟨S,geom,fit,cover⟩ := intro_components (pow_ne_zero _ R.out.helper_ne)
    (R.out.no_moving 0) (R.out.moving_caps 0) R.out.free
    (fun i=>⟨R.out.free_ne i,R.out.free_caps i⟩) introIndices A _ hA hcap
  refine ⟨S,geom,?_,a.content,a.content_ne,a.content_le,?_⟩
  · intro k
    simpa only [initialCap,weightedDegree,zero_mul,Finset.sum_const_zero,Nat.add_zero] using fit k (fun _=>0)
  · intro γ hγ
    obtain ⟨p,q⟩ := R.main_contact 0 γ hγ
    rcases a.covers _ _ (zero_of_contact p) with hs | hf | hp
    · exact Or.inr (Or.inl hs)
    · exact Or.inl (R.mem_fixed_free hγ 0 hf)
    · exact Or.inr (Or.inr (cover _ _ (fun i _ j r hr=>R.intro_tests i j r hr γ hγ)
        (zero_of_contact q) (hroot _ _ hp)))

structure Initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) where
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) :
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
    have small (k : Fin 4) := (length_le_mass hin k).trans_lt ((fit k).trans_lt (initial_small k))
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ∃ E : ODE, ODECaps E (mass ini.rankExit 2) (mass ini.rankExit 1) ∧
      ∀ γ∈R.marks,(∃ J∈ini.rankExit,OnMark R.family J γ) → fixedAt E (R.family.scalar γ)=0 := by
  obtain ⟨E,caps,roots⟩ := P1_7_4.rank_equation ini.rankExit ini.rank_geom le_rfl le_rfl
  refine ⟨E,caps,?_⟩
  rintro γ _ ⟨J,hJ,on⟩
  simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on (roots J hJ))

end Lower6960.Stock6971Refit

end
end Merged_R6960MainGeometryIntro

section Merged_R6960MainGeometryProcess

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Stock6971Refit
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
open Mid6971RescueGeometry (Model Family OnMark OnSurface word contact_at_mark zero_of_contact)
open HighCore82258_3 (envelope_caps)
open Lower6960.Mid6971RescueGeometry (proper_cut)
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) :=
  ini.parents.filter (fun J=>∀ i : Fin 21,0 < i.val → i.val≤n → R.Passes i J)

theorem Initial.kept_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ini.kept 0=ini.parents := by
  ext J
  constructor
  · exact fun h=>(mem_filter.mp h).1
  · intro h
    apply mem_filter.mpr
    refine ⟨h,fun i pos zero=>?_⟩
    omega

theorem Initial.kept_anti {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    Antitone ini.kept := by
  intro m n le J mem
  obtain ⟨p,pass⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨p,fun i hi hm=>pass i hi (hm.trans le)⟩

theorem Initial.kept_geom {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {n : ℕ} {J : Ideal Ambient} (mem : J∈ini.kept n) :
    Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J :=
  ini.parent_geom J (mem_filter.mp mem).1

def Initial.final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    Finset (Ideal Ambient) :=
  (ini.kept 20).filter (TerminalPass Crt (word M))

def Initial.live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := if n<21 then ini.kept n else ini.final

def Initial.lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := ini.live n \ ini.live (n+1)

theorem Initial.live_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ini.live 0=ini.parents := by
  rw [Initial.live,ite_eq_left (by decide : 0<21),ini.kept_zero]

theorem Initial.next_sub {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) : ini.live (i+1)⊆ini.live i := by
  by_cases hn : i+1<21
  · simp only [Initial.live,ite_eq_left hi,ite_eq_left hn]
    exact ini.kept_anti (Nat.le_succ _)
  · have eq : i=20 := by omega
    subst i
    exact filter_subset _ _

theorem Initial.stage_mass {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (i : Fin 21) (hi : 0 < i.val) {n : ℕ} (step : i.val≤n) (k : Fin 4) :
    massQ (ini.kept n) k≤pairedCap (freeShape i) (movingShape i) (reserve i) true k := by
  have s := free_ode_guard i
  have t := moving_ode_guard i
  apply P1_7_4_2.proof (freeShape i) (movingShape i) (reserve i) true (R.out.free i)
    (R.out.helper^copies i) (reserve_pos hi) (reserve_small i) s.small t.small
    (free_seed_small i) (moving_seed_small i) s.jb t.jb (R.out.free_ne i)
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal Ambient} (hi : i<21) (mem : J∈ini.lost i) :
    ∃ C : Jet,RowCaps C (cutShape i) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  obtain ⟨prev,lost⟩ := mem_sdiff.mp mem
  rw [Initial.live,ite_eq_left hi] at prev
  by_cases hn : i+1<21
  · let j : Fin 21 := ⟨i+1,hn⟩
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
    rw [cutShape,dite_eq_left hn]
    exact envelope_caps (s:=stage j) (free_ode_guard j).jb (moving_ode_guard j).jb cap
  · have eq : i=20 := by omega
    subst i
    have hf : ¬ TerminalPass Crt (word M) J := fun p =>
      lost (mem_filter.mpr ⟨prev,p⟩)
    obtain ⟨s,C,sm,inside,cap,proper⟩ := terminal_failure Crt (word M) hf
    refine ⟨C,cap,proper,?_⟩
    intro γ hγ _
    apply zero_of_contact (r:=0)
    exact contact_at_mark R.family Crt noPole
      (fun δ hd=>residues δ (mem_filter.mp hd).1) inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<179720)) (by decide : 0<1)) γ hγ

theorem Initial.cutCover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} (hi : i<21) :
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {J : Ideal Ambient} (mem : J∈ini.parents) :
    J∈ini.final ∨ ∃ i<21,J∈ini.lost i := by
  by_cases h : ∃ i<21,J∈ini.lost i
  · exact Or.inr h
  · have alive : ∀ n≤21,J∈ini.live n := by
      intro n hn
      induction n with
      | zero => exact ini.live_zero.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
    exact Or.inl (by simpa [Initial.live] using alive 21 le_rfl)

theorem Initial.terminal_surfaces_with_origins {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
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

theorem Initial.terminal_surfaces {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈R.marks,(∃ J∈ini.final,OnMark R.family J γ) → ∃ q∈S,OnSurface F q γ := by
  obtain ⟨S,geom,_,marks⟩:=ini.terminal_surfaces_with_origins
  exact ⟨S,geom,marks⟩

end Lower6960.Stock6971Refit

end
end Merged_R6960MainGeometryProcess

section Merged_R6960MainGeometryBills

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

namespace Lower6960.Stock6971Refit
open Finset Polynomial
open K1 (K)
open K1_14 (Jet atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass mass_mono weight dot CutCover emptyCut)
open P1_7_4 (Mass massQ massQ_mono dotQ pairedCap weightedBill bill_bound)
open Mid6971RescueGeometry (Model Family OnMark label_injective beforeCuts)
open Stock6971Rates (fixedFee fixed_count)
open scoped Classical BigOperators

def initialMass : Mass := fun k=>initialCap k

private abbrev historyTable := suppliedHistory

def history (i : ℕ) : Mass := historyTable.getD i initialMass

theorem history_zero (k : Fin 4) : history 0 k=initialMass k := by
  fin_cases k <;> decide +kernel

theorem history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val+1,by have := i.isLt; omega⟩
    history (i.val+1) k =
      min (history i.val k) (pairedCap (freeShape j) (movingShape j) (reserve j) true k) := by
  fin_cases i <;> fin_cases k <;> decide +kernel

theorem Initial.cap_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) (k : Fin 4) : massQ (ini.kept n) k ≤ initialMass k := by
  exact (Nat.cast_le (α:=ℚ)).mpr ((mass_mono
    ((filter_subset _ _).trans subset_union_right) k).trans (ini.fits k))

theorem Initial.cap_kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) (k : Fin 4) : massQ (ini.kept i) k≤history i k := by
  induction i with
  | zero => rw [history_zero]; exact ini.cap_initial _ _
  | succ i ih =>
    have hl : i<20 := by omega
    have hstep := history_step ⟨i,hl⟩ k
    dsimp only at hstep
    rw [hstep]
    exact le_min ((massQ_mono (ini.kept_anti (Nat.le_succ i)) k).trans (ih (by omega)))
      (ini.stage_mass ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k)

theorem Initial.cap_live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) (k : Fin 4) : massQ (ini.live i) k≤history i k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_kept hi k

theorem Initial.live_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) (k : Fin 4) : massQ (ini.live i) k ≤ initialMass k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_initial _ k

def cutWeight (fee : Fin 3) (i : ℕ) : Mass := fun k=>weight (cutShape i) fee k

def seedLimit : ℚ := weightedBill 21 (cutWeight 0) history

def pointLimit : ℚ := weightedBill 21 (cutWeight 2) (fun _=>initialMass)

def initialSeedLimit : ℕ := (K1.p+1)*initialCap 2+initialCap 3

def contentLimit : ℕ := (K1.p+1)*(freeShape 0).U

def fixedLimit : ℕ :=
  ∑ i : Fin 21, (fixedFee (freeShape i).B (freeShape i).J+fixedFee (movingShape i).B (movingShape i).J)

theorem seed_limit_small : seedLimit < (K1.p : ℚ) := by decide +kernel

theorem Initial.ordinary_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)).card ≤ initialCap 0 := by
  apply (card_le_card_of_injOn (fun γ=>atX (R.family.scalar γ))
    (fun _ hγ=>(mem_filter.mp hγ).2) ?_).trans ini.ordinate_cap
  intro γ hγ δ hδ eq
  exact R.family.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1
    (K1_14_3.scalar_atX_injective eq)

theorem Initial.seed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))).card ≤ initialSeedLimit := by
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))) (label_injective M).injOn ini.seed
    (ini.seed_cap.trans_lt (initial_small 2)) (fun _ hγ=>(mem_filter.mp hγ).2)
  exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.seed_cap) ini.seed_points)

theorem Initial.content_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤contentLimit := by
  let C : K1_14_3.SeedCover := ⟨ini.content,ini.content_ne,∅⟩
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)) (label_injective M).injOn C
    (ini.content_cap.trans_lt (free_seed_small 0)) (fun _ hγ=>Or.inl (mem_filter.mp hγ).2)
  exact (by simpa only [C,card_empty,Nat.add_zero] using bound :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤(K1.p+1)*ini.content.totalDegree)
    |>.trans (Nat.mul_le_mul_left _ ini.content_cap)

theorem Rows.fixed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) (hi : M.overhead.toNat≤2579) :
    R.fixedMarks.card≤fixedLimit := by
  calc
    _ ≤ ∑ i : Fin 21, (R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation).card :=
      card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _=>(card_union_le _ _).trans (Nat.add_le_add
      (Stock6971Rates.fixed_count R.family hi (free_ode_guard i) _ (R.fixedFree i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2))
      (Stock6971Rates.fixed_count R.family hi (moving_ode_guard i) _ (R.fixedMoving i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2)))

structure CutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) where
  cover : ℕ→CutCover
  cost : ∀ i<21,∀ fee,(cover i).cost fee ≤ dot (weight (cutShape i) fee) (mass (ini.lost i))
  covers : ∀ i<21,∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) →
    γ∈(cover i).direct ∨ ∃ Q∈(cover i).curves,OnMark R.family Q γ

theorem Initial.cutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) : Nonempty (CutBooks ini) := by
  have pick (i : ℕ) : ∃ C : CutCover,i<21 →
      (∀ fee,C.cost fee ≤ dot (weight (cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    by_cases hi : i<21
    · obtain ⟨C,cap,cover⟩ := ini.cutCover noPole residues hi
      exact ⟨C,fun _=>⟨cap,cover⟩⟩
    · exact ⟨emptyCut,fun h=>(hi h).elim⟩
  choose C hC using pick
  exact ⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩

theorem CutBooks.costQ {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) {i : ℕ} (hi : i<21) (fee : Fin 3) :
    ((C.cover i).cost fee : ℚ)≤dotQ (cutWeight fee i) (massQ (ini.lost i)) := by
  have bound := (Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
  simpa only [cutWeight,dotQ,dot,massQ,Nat.cast_sum,Nat.cast_mul] using bound

theorem CutBooks.seed_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : (∑ i∈range 21,((C.cover i).cost 0 : ℚ))≤seedLimit :=
  (sum_le_sum fun _ h=>C.costQ (mem_range.mp h) 0).trans
    (bill_bound 21 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.cap_live hi))

def CutBooks.pointMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K := (range 21).biUnion fun i=>(C.cover i).direct

theorem CutBooks.point_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : (C.pointMarks.card : ℚ) ≤ pointLimit := by
  calc
    _ ≤ ∑ i∈range 21,((C.cover i).cost 2 : ℚ) := by
      exact_mod_cast (show C.pointMarks.card ≤ ∑ i∈range 21,(C.cover i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range 21,dotQ (cutWeight 2 i) (massQ (ini.lost i)) :=
      sum_le_sum fun i h=>C.costQ (mem_range.mp h) 2
    _ ≤ _ := bill_bound 21 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.live_initial hi)

private def Initial.jointLive {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ℕ→Finset (Ideal Ambient)
  | 0 => ini.rankExit∪ini.parents
  | i+1 => ini.live i

private def Initial.jointLost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ℕ→Finset (Ideal Ambient)
  | 0 => ini.rankExit
  | i+1 => ini.lost i

/-- The rank exit and the seventeen cut bins spend a single weighted
history, starting from the mass of the initial proper cover. -/
theorem Initial.joint_bill_with_final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ ini.rankExit) + (∑ i∈range 21,dotQ (cut i) (massQ (ini.lost i))) +
      dotQ (P1_7_4.running (beforeCuts rank cut) 22) (massQ ini.final) ≤
      weightedBill 22 (beforeCuts rank cut) (beforeCuts (initialMass) (history)) := by
  have bill := P1_7_4.bill_bound_with_final 22 (beforeCuts rank cut) (beforeCuts (initialMass) (history))
    ini.jointLive ini.jointLost ?_ ?_ ?_
  · rw [show 22=21+1 by decide,sum_range_succ'] at bill
    have final : ini.jointLive 22 = ini.final := by simp [Initial.jointLive,Initial.live]
    simpa only [beforeCuts,Initial.jointLost,final,add_comm] using bill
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ ini.rankExit) + (∑ i∈range 21,dotQ (cut i) (massQ (ini.lost i))) ≤
      weightedBill 22 (beforeCuts rank cut) (beforeCuts initialMass history) :=
  (le_add_of_nonneg_right (P1_7_4.final_credit_nonneg 22 (beforeCuts rank cut) ini.final)).trans
    (ini.joint_bill_with_final rank cut)

end Lower6960.Stock6971Refit

end
end Merged_R6960MainGeometryBills

section Merged_R6960MainGeometryInvoice

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

namespace Lower6960.Stock6971Refit
open Finset
open K1 (p)
open P1_7_4 (Mass dotQ weightedBill)
open Mid6971RescueGeometry (beforeCuts)
open Stock6971Rates (RateOK curveUnit endpointDegree)
open scoped Classical BigOperators

abbrev degreeRates := suppliedDegreeRates
abbrev heightRates := suppliedHeightRates

def lambda : ℚ := ((262144 : ℚ) / 179720) * endpointDegree
def mu : ℚ := ((262144 - endpointDegree : ℕ) : ℚ) / (179720 - endpointDegree : ℕ)
def tau : ℚ := 1 / 2

def degreeRate (i : ℕ) : ℕ := degreeRates.getD i 0

def heightRate (i : ℕ) : ℕ := heightRates.getD i 0

private def heightTerms (a : ℕ) : List ℚ :=
  (List.range 80).map (fun i : ℕ =>
    let g := i+1
    max 0 (1-(a : ℚ)*(g : ℚ)/((p+1 : ℕ) : ℚ))*curveUnit g)

def heightBound (a : ℕ) : ℚ := (heightTerms a).foldr max 0

private theorem le_max_fold {q : ℚ} {terms : List ℚ} (mem : q∈terms) :
    q ≤ terms.foldr max 0 := by
  induction terms with
  | nil => simp at mem
  | cons a rest ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with eq | h
    · exact eq.symm ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem height_spec (a g : ℕ) (pos : 0<g) (small : g≤80) :
    max 0 (1-(a : ℚ)*g/((p+1 : ℕ) : ℚ))*curveUnit g≤heightBound a := by
  apply le_max_fold
  unfold heightTerms
  apply List.mem_map.mpr
  refine ⟨g-1,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.sub_add_cancel (by omega : 1≤g)]

private theorem checked_rates (i : Fin 21) :
    ((p+1 : ℕ) : ℚ)/81 ≤ (degreeRate i.val : ℚ) ∧
      min seedLimit (dotQ (cutWeight 0 i.val) (history i.val)) ≤ (degreeRate i.val : ℚ) ∧
      heightBound (degreeRate i.val) ≤ (heightRate i.val : ℚ) := by
  fin_cases i <;> decide +kernel

theorem rate_spec {i : ℕ} (hi : i<21) :
    RateOK (degreeRate i) (heightRate i) ∧
      min seedLimit (dotQ (cutWeight 0 i) (history i)) ≤ degreeRate i := by
  obtain ⟨base,degree,height⟩ := checked_rates ⟨i,hi⟩
  exact ⟨⟨base,Nat.cast_nonneg _,fun g hp hg=>(height_spec _ g hp hg).trans height⟩,degree⟩

def rankB : ℕ := initialCap 2+2

def rankJ : ℕ := initialCap 1+1

def pivot : ℚ := min ((3/5 : ℚ) * rankJ) (tau*rankB)

def rankWeight : Mass :=
  ![0,4*lambda*rankB*tau+mu-4*lambda*pivot,4*lambda*rankJ*(1-tau)+rankB,0]

def rankRound : ℚ := rankWeight 1+2*rankWeight 2+2*lambda*pivot^2+1

def lossWeight (i : ℕ) : Mass :=
  fun k=>(degreeRate i : ℚ)*cutWeight 0 i k+(heightRate i : ℚ)*cutWeight 1 i k

def lossLimit : ℚ :=
  weightedBill 22 (beforeCuts rankWeight lossWeight) (beforeCuts initialMass history)+seedLimit+rankRound

def mainFee : ℕ := lossLimit.ceil.toNat+pointLimit.ceil.toNat+initialSeedLimit+initialCap 0+
  fixedLimit+contentLimit

theorem main_fee_exact : mainFee = prefixCap := by decide +kernel

theorem retained_credit_guard (k : Fin 4) :
    (retainedCredit k : ℚ) ≤ P1_7_4.running (beforeCuts rankWeight lossWeight) 22 k := by
  fin_cases k <;> decide +kernel

theorem rank_guard : rankB<p ∧ 0≤rankWeight 1 ∧ 0≤rankWeight 2 := by decide +kernel

end Lower6960.Stock6971Refit

end
end Merged_R6960MainGeometryInvoice
end Z6969Source0681

section Z6969Source0682
set_option autoImplicit true
set_option Elab.async false

section Merged_R6960MainGeometryFee
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.Stock6971Refit
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient ODE)
open K1_14_2_2 (mass mass_mono ODECaps)
open K1_14_3 (Surface Parent)
open P1_7_4 (ODEGuard Mass massQ dotQ dotQ_mono_mass massQ_mono dotQ_scale_add)
open HighCore82268JointRank (fixed_fee_linear)
open Mid6971RescueGeometry (Model Family OnMark OnSurface word beforeCuts)
open Stock6971Rates (curveMarks mem_curveMarks curve_tariff rated_curve_count fixedFee fixed_count
  persistentTotal persistentTop siteRatio density endpointDegree)
open P1_7_4_3 (mix)
open scoped Classical BigOperators
theorem fixedFee_eq (B J : ℕ) :
    fixedFee B J = (mix B J (mu+2*lambda*(B-1 : ℕ))
      (min (mu+2*lambda*(B-1 : ℕ)) (lambda*(2*J-1 : ℕ)))).ceil.toNat+B^2 := by
  have he : 2*density*(endpointDegree : ℚ)=2*lambda := by unfold lambda density; ring
  have hl : density*(endpointDegree : ℚ)=lambda := rfl
  have hm : siteRatio endpointDegree=mu := rfl
  unfold fixedFee persistentTop persistentTotal
  rw [he,hl,hm]
def Initial.rankMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>∃ J∈ini.rankExit,OnMark R.family J γ)
theorem Initial.rank_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) (hi : M.overhead.toNat≤2579) :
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
  obtain ⟨small,cJ,cB⟩ := rank_guard
  have guard : ODEGuard B J := ⟨hB2,hJ1,hJB,hB.trans_lt small⟩
  have count : ini.rankMarks.card≤fixedFee B J :=
    Stock6971Rates.fixed_count R.family hi guard E ocaps (filter_subset _ _)
      (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := fixed_fee_linear lambda mu tau pivot (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hJB hB hJ
  have fee : (fixedFee B J : ℚ) ≤
      rankWeight 1 * J + rankWeight 2 * B + 2*lambda*pivot^2+1 := by
    rw [fixedFee_eq]
    exact lin
  have hJq : (J : ℚ)≤(mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ)≤(mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ rankWeight (massQ ini.rankExit) =
      rankWeight 1 * (mass S 1 : ℚ)+rankWeight 2 * (mass S 2 : ℚ) := by
    simp [dotQ,rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,rankRound]
  linarith only [hjfee,hbfee]
private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ)≤q) : a≤q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem CutBooks.curve_bin_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hiM : M.overhead.toNat≤2579) {i : ℕ} (hi : i<21) :
    ((curveMarks R.family (C.cover i)).card : ℚ)≤
      dotQ (lossWeight i) (massQ (ini.lost i))+((C.cover i).cost 0 : ℚ) := by
  have global : ((C.cover i).cost 0 : ℚ)≤seedLimit :=
    (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
      (mem_range.mpr hi)).trans C.seed_bill
  have localCap : ((C.cover i).cost 0 : ℚ)≤ dotQ (cutWeight 0 i) (history i) :=
    (C.costQ hi 0).trans (dotQ_mono_mass (fun _=>Nat.cast_nonneg _)
      (fun k=>(massQ_mono sdiff_subset k).trans (ini.cap_live hi k)))
  have prime : (C.cover i).cost 0 < p := by exact_mod_cast global.trans_lt seed_limit_small
  obtain ⟨ok,degree⟩ := rate_spec hi
  have count := rated_curve_count R.family (curve_tariff R.family hiM) ok (C.cover i)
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R} (C : CutBooks ini) :
    Finset K := ini.rankMarks ∪ (range 21).biUnion (fun i=>curveMarks R.family (C.cover i))
/-- The retained weight is charged on every component of the terminal parent mass. -/
def retainedCharge (S : Finset (Ideal Ambient)) : ℕ :=
  ∑ k : Fin 4, retainedCredit k * mass S k

theorem retainedCharge_cast_le (S : Finset (Ideal Ambient)) :
    (retainedCharge S : ℚ) ≤
      dotQ (P1_7_4.running (beforeCuts rankWeight lossWeight) 22) (massQ S) := by
  unfold retainedCharge dotQ massQ
  push_cast
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
    (retained_credit_guard k) (Nat.cast_nonneg _))

theorem CutBooks.loss_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hi : M.overhead.toNat≤2579) : C.lossMarks.card + retainedCharge ini.final ≤ lossLimit.ceil.toNat := by
  apply card_round
  have cum : (C.lossMarks.card : ℚ) ≤ (ini.rankMarks.card : ℚ) +
      ∑ i∈range 21,((curveMarks R.family (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ ini.rankMarks.card +
      ∑ i∈range 21,(curveMarks R.family (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have sum_cuts := sum_le_sum (fun _ mem=>C.curve_bin_count hi (mem_range.mp mem))
    (s:=range 21)
  rw [sum_add_distrib] at sum_cuts
  have both := add_le_add (ini.rank_count hi) sum_cuts
  have joint := ini.joint_bill_with_final rankWeight lossWeight
  have seed := C.seed_bill
  have total := cum.trans both
  have retained := retainedCharge_cast_le ini.final
  push_cast
  unfold lossLimit
  linarith only [total, joint, seed, retained]
def Initial.seedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))
def Initial.ordinateMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)
def Initial.contentMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)
def CutBooks.paid {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K :=
  (C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks) ∪ (R.fixedMarks ∪ ini.contentMarks)
theorem CutBooks.paid_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hi : M.overhead.toNat≤2579) : C.paid.card + retainedCharge ini.final ≤ mainFee := by
  have combined := card_union_le
    ((C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks)) (R.fixedMarks ∪ ini.contentMarks)
  have left := card_union_le (C.lossMarks ∪ C.pointMarks) (ini.seedMarks ∪ ini.ordinateMarks)
  have cuts := card_union_le C.lossMarks C.pointMarks
  have low := card_union_le ini.seedMarks ini.ordinateMarks
  have fixed := card_union_le R.fixedMarks ini.contentMarks
  have loss := C.loss_count hi
  have points := card_round C.point_bill
  have seeds : ini.seedMarks.card ≤ initialSeedLimit := ini.seed_count
  have ordinates : ini.ordinateMarks.card ≤ initialCap 0 := ini.ordinary_count
  have content : ini.contentMarks.card ≤ contentLimit := ini.content_count
  have fixedCard := R.fixed_count hi
  unfold mainFee CutBooks.paid
  omega
theorem Rows.main_prefix {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    (hi : M.overhead.toNat≤2579) (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (ini : Initial R) (C : CutBooks ini) (S : Finset Surface),
      C.paid.card + retainedCharge ini.final ≤ prefixCap ∧
      (∀ k, massQ ini.final k ≤ history 20 k) ∧
      (∀ q∈S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S, ∃ J∈ini.final, q.asIdeal = J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks, γ∈C.paid ∨ ∃ q∈S, OnSurface F q γ := by
  obtain ⟨ini⟩ := R.initial_cover
  obtain ⟨C⟩ := ini.cutBooks noPole residues
  obtain ⟨S, geom, origin, surface⟩ := ini.terminal_surfaces_with_origins
  refine ⟨ini, C, S, main_fee_exact ▸ C.paid_count hi, ?_, geom, origin, ?_⟩
  intro k
  exact (massQ_mono (filter_subset _ _) k).trans (ini.cap_kept (by decide) k)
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
      · have mark : γ∈(range 21).biUnion (fun i=>curveMarks R.family (C.cover i)) :=
          mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks (F:=R.family) hγ hQ hmark⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))
/-- Construct the actual wide prefix from the model's CRT data and the verified banks. -/
theorem main_prefix {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2433 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2579)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (R : Rows F Crt) (ini : Initial R) (C : CutBooks ini) (S : Finset Surface),
      C.paid.card + retainedCharge ini.final ≤ prefixCap ∧
      (∀ k, massQ ini.final k ≤ history 20 k) ∧
      (∀ q∈S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S, ∃ J∈ini.final, q.asIdeal = J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks, γ∈C.paid ∨ ∃ q∈S, OnSurface F q γ := by
  obtain ⟨R⟩ := rows F Crt lo hi noPole residues
  obtain ⟨ini, C, S, paid, massCap, regular, origins, covered⟩ :=
    R.main_prefix hi noPole residues
  exact ⟨R, ini, C, S, paid, massCap, regular, origins, covered⟩

end Lower6960.Stock6971Refit

end
end Merged_R6960MainGeometryFee
end Z6969Source0682

end Merged_CP_MidJoinStockRefit

-- merge9 module CP_Batch_MidJoinStockMarked_63f77907d0b083b7
section Merged_CP_Batch_MidJoinStockMarked_63f77907d0b083b7

/- Transported from Checkpoint.MidJoinStockMarked. -/
section PackedOriginalSource





set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

namespace Checkpoint.MidJoinStockMarked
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
private theorem pure_node_price {w s T} (W : Word 179720 133650 w s T)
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
end Checkpoint.MidJoinStockMarked

namespace Checkpoint.MidJoinStockMarked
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
abbrev wordDegree : ℕ := 133650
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
    {Q : Ordinate} (ir : Irreducible Q) (n : ℕ) (lo : 3≤n) (hi : n<48)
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
          ⟨_,(degree.trans_lt hi).trans (by decide : 48 < 64)⟩ three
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
          (Or.inl ⟨y.symm ▸ degree.trans_lt hi, by decide⟩) (Nat.pos_of_ne_zero (z.symm ▸ hv)) (y.symm ▸ wt) pure mark'
    rw [y,z] at charge
    exact charge.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (rate_mono degree))
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right degree 1)))

/-- The factored tariff for any integral retained ordinate, with no
dependency on how the marks or the integral equation were produced. -/
private theorem price {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K → L) (inject : Function.Injective label)
    (P : Ordinate) (pn : P≠0) (n B : ℕ) (lo : 3≤n) (hi : n<48)
    (degree : P.natDegree≤n) (bound : (zView P).natDegree≤B)
    (marks : ∀ γ∈T, MarkedFiber P (label γ) (liftPoly (s γ))) :
    T.card≤rate n*B+(n-1)*P.natDegree := by
  have chosen := aggregate P T label (fun j=>liftPoly (s j)) (rate n) (n-1) pn marks (by
    intro Q ir dvd U sub mark
    have W : Word agreement wordDegree w s U :=
      ⟨words.distinct.mono sub,fun j hj=>words.degree j (sub hj),fun j hj=>words.hits j (sub hj)⟩
    exact factor W label inject ir n lo hi ((natDegree_le_of_dvd dvd pn).trans degree) mark)
  exact chosen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)

end Checkpoint.MidJoinStockMarked

namespace Checkpoint.MidJoinStockMarked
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
end Checkpoint.MidJoinStockMarked


namespace Checkpoint.MidJoinStockMarked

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
    (words : Word 179720 133650 w s Γ) (sub : T ⊆ Γ)
    (label : K → K) (injective : Function.Injective label)
    (f : Equation) (positive : 0 < f.natDegree) (degree : f.natDegree < 48)
    (separable : (f.map (algebraMap Seeds SeedField)).Separable)
    {v : ℕ} (total : seedDegree f ≤ v) (vbound : v ≤ 6434)
    {b : ℕ} (axis : axisDegree f 1 ≤ b) (roots : ∀ γ ∈ T, atMark f (label γ) (s γ) = 0) :
    T.card ≤ localTariff f.natDegree v b := by
  classical
  have coeffs : ∀ i, (f.coeff i).totalDegree ≤ v := (seedDegree_le_iff f v).mp total
  have axis0 : axisDegree f 0 ≤ v :=
    (axisDegree_le_iff f 0 v).mpr fun i =>
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans (coeffs i)
  have tame : (2*f.natDegree-1)*axisDegree f 0 < p :=
    (Nat.mul_le_mul (show 2*f.natDegree-1 ≤ 125 by omega) (axis0.trans vbound)).trans_lt
      (by decide : 125*6434 < p)
  have evals (γ : K) (hγ : γ ∈ T) : (f.map (graphEval (label γ))).eval (atX (s γ)) = 0 := by
    rw [eval_map]
    exact roots γ hγ
  obtain ⟨S,P,inside,pn,pe,wide,marks,covered⟩ :=
    split label s injective.injOn positive separable (coeff_cap coeffs axis0 axis) tame evals
  have subΓ := inside.trans sub
  have wordsS : Word 179720 133650 w s S :=
    ⟨words.distinct.mono subΓ, fun γ hγ => words.degree γ (subΓ hγ),
      fun γ hγ => words.hits γ (subΓ hγ)⟩
  let n := max 3 f.natDegree
  have legal : n < 48 := max_lt (by decide) degree
  have paid := price wordsS (fun γ => algebraMap K L (label γ))
    ((algebraMap K L).injective.comp injective) P pn n _ (le_max_left ..) legal
    (pe.le.trans (le_max_right ..)) wide marks
  rw [pe] at paid
  have width_eq : width v v b = min (p*v) (p*b+v) := by rw [width, add_comm v]
  refine covered.trans ((Nat.add_le_add_left paid _).trans_eq ?_)
  rw [localTariff, ← width_eq, Nat.add_mul]
  ac_rfl

theorem count {w : I → K} {s : K → K[X]} {Γ T : Finset K}
    (words : Word 179720 133650 w s Γ) (sub : T ⊆ Γ)
    (label : K → K) (injective : Function.Injective label)
    (f : Equation) (positive : 0 < f.natDegree) (degree : f.natDegree ≤ 24)
    (separable : (f.map (algebraMap Seeds SeedField)).Separable)
    {v : ℕ} (total : seedDegree f ≤ v) (vbound : v ≤ 6434)
    (axis : axisDegree f 1 ≤ 3217) (roots : ∀ γ ∈ T, atMark f (label γ) (s γ) = 0) :
    T.card ≤ tariff f.natDegree v :=
  count_local words sub label injective f positive (by omega) separable total vbound axis roots

/-- The uniform retained-ordinate tariff for actual 69.71 words through
height 2579, for the seed cap shared by the stock middle prefix. -/
theorem owned_count {u del} {M:P1.ModelAt 33775 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179720 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤2579) (f:Equation)
    (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (grade:f.natDegree<48) {v:ℕ} (cap:seedDegree f≤v) (small:v≤6434)
    (roots:∀γ∈S,atMark f (M.label γ) (F.scalar γ)=0) :
    S.card ≤ (if f.natDegree = 0 then 0 else
      (rate (max 3 f.natDegree)+(2*f.natDegree-1))*(p*v)+(max 3 f.natDegree-1)*f.natDegree) := by
  classical
  by_cases zero : f.natDegree = 0
  · have unit := Research6969.JointOwnership.zero_grade_unit prim zero
    have empty : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (unit.map (eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z)))).ne_zero (roots z hz)
    simp [empty,zero]
  have words : Word 179720 133650 M.word F.scalar Γ := by
    refine ⟨F.distinct,?_,?_⟩
    · intro γ hγ
      rcases (F.mark γ hγ).scalar_degree with zero|degree
      · simp [zero]
      · change ((F.scalar γ).natDegree : ℤ) ≤ 131071+M.overhead at degree
        omega
    · intro γ hγ
      let m:=F.mark γ hγ
      exact ⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩
  have axis : axisDegree f 1≤v := (axisDegree_le_iff _ _ _).mpr
    fun i=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans ((seedDegree_le_iff _ _).mp cap i)
  have inj : Function.Injective M.label := fun _ _ h=>sub_left_inj.mp h
  have bill := count_local words sub M.label inj f (Nat.pos_of_ne_zero zero) grade sep cap small axis roots
  rw [ite_eq_right zero]
  exact bill.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _)

#print axioms owned_count

end Checkpoint.MidJoinStockMarked

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinMarked. -/
section PackedOriginalSource





set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

namespace Checkpoint.EarlyJoinMarked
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
private theorem pure_node_price {w s T} (W : Word 179720 133503 w s T)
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
end Checkpoint.EarlyJoinMarked

namespace Checkpoint.EarlyJoinMarked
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
abbrev wordDegree : ℕ := 133503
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

end Checkpoint.EarlyJoinMarked

namespace Checkpoint.EarlyJoinMarked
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
end Checkpoint.EarlyJoinMarked


namespace Checkpoint.EarlyJoinMarked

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
    (words : Word 179720 133503 w s Γ) (sub : T ⊆ Γ)
    (label : K → K) (injective : Function.Injective label)
    (f : Equation) (positive : 0 < f.natDegree) (degree : f.natDegree < 64)
    (separable : (f.map (algebraMap Seeds SeedField)).Separable)
    {v : ℕ} (total : seedDegree f ≤ v) (vbound : (2*f.natDegree-1)*v<p)
    {b : ℕ} (axis : axisDegree f 1 ≤ b) (roots : ∀ γ ∈ T, atMark f (label γ) (s γ) = 0) :
    T.card ≤ localTariff f.natDegree v b := by
  classical
  have coeffs : ∀ i, (f.coeff i).totalDegree ≤ v := (seedDegree_le_iff f v).mp total
  have axis0 : axisDegree f 0 ≤ v :=
    (axisDegree_le_iff f 0 v).mpr fun i =>
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans (coeffs i)
  have tame : (2*f.natDegree-1)*axisDegree f 0 < p :=
    (Nat.mul_le_mul_left _ axis0).trans_lt vbound
  have evals (γ : K) (hγ : γ ∈ T) : (f.map (graphEval (label γ))).eval (atX (s γ)) = 0 := by
    rw [eval_map]
    exact roots γ hγ
  obtain ⟨S,P,inside,pn,pe,wide,marks,covered⟩ :=
    split label s injective.injOn positive separable (coeff_cap coeffs axis0 axis) tame evals
  have subΓ := inside.trans sub
  have wordsS : Word 179720 133503 w s S :=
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

/-- The uniform retained-ordinate tariff for actual 69.71 words through
height 2579, for the seed cap shared by the stock middle prefix. -/
theorem owned_count {u del} {M:P1.ModelAt 33775 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179720 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤2432) (f:Equation)
    (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (grade:f.natDegree<64) {v:ℕ} (cap:seedDegree f≤v) (small:(2*f.natDegree-1)*v<p)
    (roots:∀γ∈S,atMark f (M.label γ) (F.scalar γ)=0) :
    S.card ≤ (if f.natDegree = 0 then 0 else
      (rate (max 3 f.natDegree)+(2*f.natDegree-1))*(p*v)+(max 3 f.natDegree-1)*f.natDegree) := by
  classical
  by_cases zero : f.natDegree = 0
  · have unit := Research6969.JointOwnership.zero_grade_unit prim zero
    have empty : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (unit.map (eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z)))).ne_zero (roots z hz)
    simp [empty,zero]
  have words : Word 179720 133503 M.word F.scalar Γ := by
    refine ⟨F.distinct,?_,?_⟩
    · intro γ hγ
      rcases (F.mark γ hγ).scalar_degree with zero|degree
      · simp [zero]
      · change ((F.scalar γ).natDegree : ℤ) ≤ 131071+M.overhead at degree
        omega
    · intro γ hγ
      let m:=F.mark γ hγ
      exact ⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩
  have axis : axisDegree f 1≤v := (axisDegree_le_iff _ _ _).mpr
    fun i=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans ((seedDegree_le_iff _ _).mp cap i)
  have inj : Function.Injective M.label := fun _ _ h=>sub_left_inj.mp h
  have bill := count_local words sub M.label inj f (Nat.pos_of_ne_zero zero) grade sep cap small axis roots
  rw [ite_eq_right zero]
  exact bill.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _)

theorem owned_count_eval {u del} {M:P1.ModelAt 33775 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179720 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤2432) (f:Equation)
    (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (grade:f.natDegree<64) {v:ℕ} (cap:seedDegree f≤v) (small:(2*f.natDegree-1)*v<p)
    (roots:∀γ∈S,(f.map (graphEval (M.label γ))).eval (atX (F.scalar γ))=0) :
    S.card ≤ Research6969.JointMarked.price f.natDegree v := by
  have amount := owned_count F sub hi f prim sep grade cap small
    (by simpa [atMark, Polynomial.eval_map] using roots)
  by_cases zero : f.natDegree=0
  · simpa only [zero, Research6969.JointMarked.price, ite_true] using amount
  have same : rate (max 3 f.natDegree)+(2*f.natDegree-1) =
      Research6969.Near6969FactorPrice.rate (max 3 f.natDegree)+2*f.natDegree-1 := by
    change rate (max 3 f.natDegree)+(2*f.natDegree-1) = rate (max 3 f.natDegree)+2*f.natDegree-1
    omega
  simpa only [Research6969.JointMarked.price, ite_eq_right zero, same] using amount

#print axioms owned_count_eval

end Checkpoint.EarlyJoinMarked

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockMarked_63f77907d0b083b7

-- merge9 module CP_Batch_MidJoinStockSpread_4fd475a38edb55dc
section Merged_CP_Batch_MidJoinStockSpread_4fd475a38edb55dc

/- Transported from Checkpoint.MidJoinStockSpread. -/
section PackedOriginalSource



set_option Elab.async false

namespace Checkpoint.MidJoinStockSpread

noncomputable section
open Finset Polynomial
open K1 (p)
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966
open Research6969
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
abbrev agreement : ℕ:=179720
def grade (b:Fin 8):ℕ:=![22,23,25,28,33,41,50,64] b
def content (b:Fin 8):ℕ:=![9,9,9,9,9,9,10,12] b
def maxGraph (b:Fin 8):ℕ:=![6,6,5,4,4,3,3,2] b

private theorem excluded {h e a n : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (ap : 0 < a) (ep : 0 < e)
    (full : 2*SpreadInterval.D*SpreadInterval.maxOrder SpreadCatalogue.shape e <
      SpreadCatalogue.shape.m*agreement)
    (cost : SpreadInterval.costSum SpreadCatalogue.shape agreement e a n 2433 2579 ≤ 1334273185) :
    PadeCutoff.excluded agreement h e a n SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  apply SpreadInterval.excluded (by decide) lo hi (by decide) (by decide) ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;> apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;> decide +kernel

private theorem cost_22_7_20 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 7 20 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_22_8_21 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 8 21 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_22_9_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 9 22 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial22 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 7 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 22 a (22-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_7_20
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_8_21
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_9_22

private theorem cost_22_12_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 12 22 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_22_13_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 13 22 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full22 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 12 ≤ a) (ah : a ≤ 13) :
    PadeCutoff.excluded agreement h 22 a 22 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_12_22
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_13_22

private theorem cost_23_7_21 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 7 21 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_8_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 8 22 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_9_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 9 23 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial23 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 7 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 23 a (23-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_7_21
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_8_22
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_9_23

private theorem cost_23_12_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 12 23 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_13_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 13 23 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_14_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 14 23 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full23 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 12 ≤ a) (ah : a ≤ 14) :
    PadeCutoff.excluded agreement h 23 a 23 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_12_23
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_13_23
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_14_23

private theorem cost_25_6_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 6 22 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_7_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 7 23 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_8_24 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 8 24 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_9_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 9 25 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial25 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 6 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 25 a (25-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_6_22
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_7_23
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_8_24
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_9_25

private theorem cost_25_13_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 13 25 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_14_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 14 25 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_15_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 15 25 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_16_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 16 25 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full25 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 13 ≤ a) (ah : a ≤ 16) :
    PadeCutoff.excluded agreement h 25 a 25 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_13_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_14_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_15_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_16_25

private theorem cost_28_5_24 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 5 24 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_6_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 6 25 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_7_26 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 7 26 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_8_27 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 8 27 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_9_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 9 28 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial28 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 5 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 28 a (28-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_5_24
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_6_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_7_26
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_8_27
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_9_28

private theorem cost_28_15_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 15 28 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_16_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 16 28 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_17_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 17 28 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_18_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 18 28 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_19_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 19 28 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full28 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 15 ≤ a) (ah : a ≤ 19) :
    PadeCutoff.excluded agreement h 28 a 28 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_15_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_16_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_17_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_18_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_19_28

private theorem cost_33_5_29 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 5 29 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_6_30 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 6 30 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_7_31 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 7 31 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_8_32 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 8 32 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_9_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 9 33 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial33 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 5 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 33 a (33-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_5_29
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_6_30
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_7_31
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_8_32
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_9_33

private theorem cost_33_17_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 17 33 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_18_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 18 33 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_19_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 19 33 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_20_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 20 33 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_21_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 21 33 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_22_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 22 33 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_23_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 23 33 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_24_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 24 33 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full33 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 17 ≤ a) (ah : a ≤ 24) :
    PadeCutoff.excluded agreement h 33 a 33 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_17_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_18_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_19_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_20_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_21_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_22_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_23_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_24_33

private theorem cost_41_4_36 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 4 36 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_5_37 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 5 37 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_6_38 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 6 38 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_7_39 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 7 39 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_8_40 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 8 40 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_9_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 9 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial41 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 4 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 41 a (41-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_4_36
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_5_37
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_6_38
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_7_39
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_8_40
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_9_41

private theorem cost_41_21_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 21 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_22_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 22 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_23_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 23 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_24_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 24 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_25_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 25 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_26_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 26 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_27_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 27 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_28_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 28 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_29_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 29 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_30_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 30 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_31_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 31 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_32_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 32 41 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full41 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 21 ≤ a) (ah : a ≤ 32) :
    PadeCutoff.excluded agreement h 41 a 41 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_21_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_22_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_23_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_24_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_25_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_26_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_27_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_28_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_29_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_30_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_31_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_32_41

private theorem cost_50_4_44 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 4 44 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_5_45 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 5 45 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_6_46 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 6 46 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_7_47 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 7 47 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_8_48 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 8 48 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_9_49 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 9 49 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_10_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 10 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial50 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 4 ≤ a) (ah : a ≤ 10) :
    PadeCutoff.excluded agreement h 50 a (50-10+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_4_44
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_5_45
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_6_46
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_7_47
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_8_48
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_9_49
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_10_50

private theorem cost_50_26_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 26 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_27_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 27 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_28_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 28 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_29_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 29 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_30_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 30 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_31_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 31 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_32_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 32 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_33_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 33 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_34_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 34 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_35_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 35 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_36_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 36 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_37_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 37 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_38_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 38 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_39_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 39 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_40_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 40 50 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full50 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 26 ≤ a) (ah : a ≤ 40) :
    PadeCutoff.excluded agreement h 50 a 50 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_26_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_27_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_28_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_29_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_30_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_31_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_32_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_33_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_34_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_35_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_36_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_37_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_38_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_39_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_40_50

private theorem cost_64_3_55 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 3 55 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_4_56 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 4 56 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_5_57 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 5 57 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_6_58 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 6 58 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_7_59 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 7 59 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_8_60 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 8 60 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_9_61 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 9 61 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_10_62 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 10 62 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_11_63 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 11 63 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_12_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 12 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial64 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 3 ≤ a) (ah : a ≤ 12) :
    PadeCutoff.excluded agreement h 64 a (64-12+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_3_55
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_4_56
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_5_57
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_6_58
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_7_59
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_8_60
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_9_61
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_10_62
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_11_63
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_12_64

private theorem cost_64_33_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 33 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_34_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 34 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_35_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 35 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_36_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 36 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_37_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 37 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_38_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 38 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_39_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 39 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_40_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 40 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_41_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 41 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_42_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 42 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_43_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 43 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_44_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 44 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_45_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 45 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_46_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 46 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_47_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 47 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_48_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 48 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_49_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 49 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_50_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 50 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_51_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 51 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_52_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 52 64 2433 2579 ≤ 1334273185 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full64 {h a : ℕ} (lo : 2433 ≤ h) (hi : h ≤ 2579)
    (al : 33 ≤ a) (ah : a ≤ 52) :
    PadeCutoff.excluded agreement h 64 a 64 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_33_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_34_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_35_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_36_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_37_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_38_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_39_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_40_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_41_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_42_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_43_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_44_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_45_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_46_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_47_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_48_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_49_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_50_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_51_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_52_64

theorem prices (b:Fin 8) {h:ℕ} (lo:2433≤h) (hi:h≤2579) :
    (∀a,maxGraph b<a → a≤content b →
      PadeCutoff.excluded agreement h (grade b) a (grade b-content b+a)
        SpreadCatalogue.shape SpreadCatalogue.box SpreadCatalogue.nodes SpreadCatalogue.moment) ∧
    (∀a,grade b+1-(grade b+1)/2≤a → a≤grade b-content b →
      PadeCutoff.excluded agreement h (grade b) a (grade b)
        SpreadCatalogue.shape SpreadCatalogue.box SpreadCatalogue.nodes SpreadCatalogue.moment) := by
  fin_cases b
  · exact ⟨fun _=>fun low high => partial22 lo hi (Nat.succ_le_of_lt low) high,fun _=>full22 lo hi⟩
  · exact ⟨fun _=>fun low high => partial23 lo hi (Nat.succ_le_of_lt low) high,fun _=>full23 lo hi⟩
  · exact ⟨fun _=>fun low high => partial25 lo hi (Nat.succ_le_of_lt low) high,fun _=>full25 lo hi⟩
  · exact ⟨fun _=>fun low high => partial28 lo hi (Nat.succ_le_of_lt low) high,fun _=>full28 lo hi⟩
  · exact ⟨fun _=>fun low high => partial33 lo hi (Nat.succ_le_of_lt low) high,fun _=>full33 lo hi⟩
  · exact ⟨fun _=>fun low high => partial41 lo hi (Nat.succ_le_of_lt low) high,fun _=>full41 lo hi⟩
  · exact ⟨fun _=>fun low high => partial50 lo hi (Nat.succ_le_of_lt low) high,fun _=>full50 lo hi⟩
  · exact ⟨fun _=>fun low high => partial64 lo hi (Nat.succ_le_of_lt low) high,fun _=>full64 lo hi⟩

theorem classify {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (lo:2433≤h) (hi:h≤2579) (b:Fin 8) (S:Finset Surface) (live:S.Nonempty)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement SpreadCatalogue.shape q)
    {f:Equation} (whole:ProjectedProduct S f) (large:grade b≤f.natDegree) :
    ∃ G:Pade.Row SeedField, G.primitive ∧ G.graphDegree≤maxGraph b ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content b) := by
  have fits:TerminalBanks.inside SpreadCatalogue.shape SpreadCatalogue.shape:=by unfold TerminalBanks.inside;decide
  have width:SpreadCatalogue.shape.B*(131071-h)≤SpreadCatalogue.shape.m*agreement:=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo _)).trans (by decide)
  have ok:2≤grade b ∧ 2*content b<grade b:=by fin_cases b <;> decide
  obtain ⟨l,r⟩:=prices b lo hi
  obtain ⟨g,proj,small|graph⟩:=PadeCutoff.counted_packet (by omega) (hi.trans (by decide))
    (hi.trans_lt (by decide)) Crt word SpreadCatalogue.box fits (by decide) (by decide)
    (by decide) (by decide) width SpreadCatalogue.node_eq.le SpreadCatalogue.pole_cap S live geo pass ok.1 ok.2 l r
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proj)) small).elim
  · exact graph

def band (e:ℕ):Fin 8:=
  if e<23 then 0 else if e<25 then 1 else if e<28 then 2 else if e<33 then 3
  else if e<41 then 4 else if e<50 then 5 else if e<64 then 6 else 7

theorem lower_bound {e:ℕ} (large:22≤e) : grade (band e)≤e := by
  unfold band
  split_ifs <;> dsimp [grade] <;> omega

/-- The actual terminal union has an admissible native graph in the
grade band containing its own degree. -/
theorem graph_above_twenty_one {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (lo:2433≤h) (hi:h≤2579) (S:Finset Surface) (live:S.Nonempty)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement SpreadCatalogue.shape q)
    {f:Equation} (whole:ProjectedProduct S f) (large:22≤f.natDegree) :
    ∃ G:Pade.Row SeedField,G.primitive ∧ G.graphDegree≤maxGraph (band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content (band f.natDegree)) :=
  classify Crt word lo hi (band f.natDegree) S live geo pass whole (lower_bound large)

end

#print axioms graph_above_twenty_one
end Checkpoint.MidJoinStockSpread

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinSpread. -/
section PackedOriginalSource



set_option Elab.async false

namespace Checkpoint.EarlyJoinSpread

noncomputable section
open Finset Polynomial
open K1 (p)
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966
open Research6969
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
abbrev agreement : ℕ:=179720
def grade (b:Fin 8):ℕ:=![22,23,25,28,33,41,50,64] b
def content (b:Fin 8):ℕ:=![9,9,9,9,9,9,10,12] b
def maxGraph (b:Fin 8):ℕ:=![6,6,5,4,4,3,3,2] b

private theorem excluded {h e a n : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (ap : 0 < a) (ep : 0 < e)
    (full : 2*SpreadInterval.D*SpreadInterval.maxOrder SpreadCatalogue.shape e <
      SpreadCatalogue.shape.m*agreement)
    (cost : SpreadInterval.costSum SpreadCatalogue.shape agreement e a n 2334 2411 ≤ 1330900000) :
    PadeCutoff.excluded agreement h e a n SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  apply SpreadInterval.excluded (by decide) lo hi (by decide) (by decide) ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;> apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;> decide +kernel

private theorem cost_22_7_20 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 7 20 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_22_8_21 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 8 21 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_22_9_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 9 22 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial22 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 7 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 22 a (22-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_7_20
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_8_21
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_9_22

private theorem cost_22_12_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 12 22 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_22_13_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 13 22 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full22 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 12 ≤ a) (ah : a ≤ 13) :
    PadeCutoff.excluded agreement h 22 a 22 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_12_22
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_13_22

private theorem cost_23_7_21 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 7 21 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_8_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 8 22 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_9_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 9 23 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial23 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 7 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 23 a (23-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_7_21
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_8_22
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_9_23

private theorem cost_23_12_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 12 23 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_13_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 13 23 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_14_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 14 23 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full23 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 12 ≤ a) (ah : a ≤ 14) :
    PadeCutoff.excluded agreement h 23 a 23 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_12_23
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_13_23
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_14_23

private theorem cost_25_6_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 6 22 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_7_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 7 23 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_8_24 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 8 24 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_9_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 9 25 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial25 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 6 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 25 a (25-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_6_22
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_7_23
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_8_24
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_9_25

private theorem cost_25_13_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 13 25 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_14_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 14 25 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_15_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 15 25 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_16_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 16 25 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full25 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 13 ≤ a) (ah : a ≤ 16) :
    PadeCutoff.excluded agreement h 25 a 25 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_13_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_14_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_15_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_16_25

private theorem cost_28_5_24 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 5 24 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_6_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 6 25 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_7_26 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 7 26 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_8_27 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 8 27 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_9_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 9 28 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial28 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 5 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 28 a (28-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_5_24
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_6_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_7_26
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_8_27
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_9_28

private theorem cost_28_15_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 15 28 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_16_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 16 28 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_17_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 17 28 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_18_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 18 28 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_19_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 19 28 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full28 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 15 ≤ a) (ah : a ≤ 19) :
    PadeCutoff.excluded agreement h 28 a 28 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_15_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_16_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_17_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_18_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_19_28

private theorem cost_33_5_29 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 5 29 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_6_30 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 6 30 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_7_31 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 7 31 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_8_32 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 8 32 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_9_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 9 33 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial33 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 5 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 33 a (33-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_5_29
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_6_30
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_7_31
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_8_32
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_9_33

private theorem cost_33_17_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 17 33 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_18_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 18 33 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_19_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 19 33 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_20_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 20 33 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_21_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 21 33 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_22_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 22 33 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_23_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 23 33 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_24_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 24 33 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full33 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 17 ≤ a) (ah : a ≤ 24) :
    PadeCutoff.excluded agreement h 33 a 33 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_17_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_18_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_19_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_20_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_21_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_22_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_23_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_24_33

private theorem cost_41_4_36 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 4 36 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_5_37 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 5 37 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_6_38 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 6 38 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_7_39 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 7 39 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_8_40 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 8 40 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_9_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 9 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial41 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 4 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 41 a (41-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_4_36
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_5_37
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_6_38
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_7_39
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_8_40
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_9_41

private theorem cost_41_21_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 21 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_22_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 22 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_23_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 23 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_24_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 24 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_25_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 25 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_26_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 26 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_27_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 27 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_28_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 28 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_29_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 29 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_30_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 30 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_31_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 31 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_32_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 32 41 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full41 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 21 ≤ a) (ah : a ≤ 32) :
    PadeCutoff.excluded agreement h 41 a 41 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_21_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_22_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_23_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_24_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_25_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_26_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_27_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_28_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_29_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_30_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_31_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_32_41

private theorem cost_50_4_44 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 4 44 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_5_45 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 5 45 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_6_46 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 6 46 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_7_47 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 7 47 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_8_48 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 8 48 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_9_49 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 9 49 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_10_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 10 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial50 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 4 ≤ a) (ah : a ≤ 10) :
    PadeCutoff.excluded agreement h 50 a (50-10+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_4_44
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_5_45
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_6_46
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_7_47
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_8_48
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_9_49
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_10_50

private theorem cost_50_26_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 26 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_27_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 27 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_28_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 28 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_29_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 29 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_30_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 30 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_31_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 31 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_32_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 32 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_33_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 33 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_34_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 34 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_35_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 35 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_36_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 36 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_37_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 37 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_38_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 38 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_39_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 39 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_40_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 40 50 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full50 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 26 ≤ a) (ah : a ≤ 40) :
    PadeCutoff.excluded agreement h 50 a 50 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_26_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_27_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_28_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_29_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_30_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_31_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_32_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_33_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_34_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_35_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_36_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_37_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_38_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_39_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_40_50

private theorem exclude_64_3_55_left {h : ℕ}
    (lo : 2334 ≤ h) (hi : h ≤ 2350) :
    PadeCutoff.excluded agreement h 64 3 55 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  have cost : SpreadInterval.costSum SpreadCatalogue.shape agreement 64 3 55 2334 2350 ≤ 1331511457 :=
    ZSpreadFast.costSum_le_of_fast (by decide +kernel)
  apply SpreadInterval.excluded (by decide) lo hi (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;> apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;> decide +kernel

private theorem exclude_64_3_55_right {h : ℕ}
    (lo : 2351 ≤ h) (hi : h ≤ 2411) :
    PadeCutoff.excluded agreement h 64 3 55 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  have cost : SpreadInterval.costSum SpreadCatalogue.shape agreement 64 3 55 2351 2411 ≤ 1332429621 :=
    ZSpreadFast.costSum_le_of_fast (by decide +kernel)
  apply SpreadInterval.excluded (by decide) lo hi (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;> apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;> decide +kernel
private theorem cost_64_4_56 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 4 56 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_5_57 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 5 57 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_6_58 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 6 58 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_7_59 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 7 59 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_8_60 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 8 60 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_9_61 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 9 61 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_10_62 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 10 62 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_11_63 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 11 63 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_12_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 12 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial64 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 3 ≤ a) (ah : a ≤ 12) :
    PadeCutoff.excluded agreement h 64 a (64-12+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · by_cases first : h ≤ 2350
    · exact exclude_64_3_55_left lo first
    · exact exclude_64_3_55_right (by omega) hi
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_4_56
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_5_57
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_6_58
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_7_59
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_8_60
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_9_61
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_10_62
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_11_63
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_12_64

private theorem cost_64_33_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 33 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_34_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 34 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_35_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 35 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_36_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 36 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_37_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 37 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_38_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 38 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_39_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 39 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_40_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 40 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_41_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 41 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_42_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 42 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_43_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 43 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_44_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 44 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_45_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 45 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_46_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 46 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_47_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 47 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_48_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 48 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_49_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 49 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_50_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 50 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_51_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 51 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_52_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 52 64 2334 2411 ≤ 1330900000 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full64 {h a : ℕ} (lo : 2334 ≤ h) (hi : h ≤ 2411)
    (al : 33 ≤ a) (ah : a ≤ 52) :
    PadeCutoff.excluded agreement h 64 a 64 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_33_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_34_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_35_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_36_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_37_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_38_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_39_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_40_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_41_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_42_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_43_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_44_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_45_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_46_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_47_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_48_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_49_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_50_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_51_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_52_64

theorem prices (b:Fin 8) {h:ℕ} (lo:2334≤h) (hi:h≤2411) :
    (∀a,maxGraph b<a → a≤content b →
      PadeCutoff.excluded agreement h (grade b) a (grade b-content b+a)
        SpreadCatalogue.shape SpreadCatalogue.box SpreadCatalogue.nodes SpreadCatalogue.moment) ∧
    (∀a,grade b+1-(grade b+1)/2≤a → a≤grade b-content b →
      PadeCutoff.excluded agreement h (grade b) a (grade b)
        SpreadCatalogue.shape SpreadCatalogue.box SpreadCatalogue.nodes SpreadCatalogue.moment) := by
  fin_cases b
  · exact ⟨fun _=>fun low high => partial22 lo hi (Nat.succ_le_of_lt low) high,fun _=>full22 lo hi⟩
  · exact ⟨fun _=>fun low high => partial23 lo hi (Nat.succ_le_of_lt low) high,fun _=>full23 lo hi⟩
  · exact ⟨fun _=>fun low high => partial25 lo hi (Nat.succ_le_of_lt low) high,fun _=>full25 lo hi⟩
  · exact ⟨fun _=>fun low high => partial28 lo hi (Nat.succ_le_of_lt low) high,fun _=>full28 lo hi⟩
  · exact ⟨fun _=>fun low high => partial33 lo hi (Nat.succ_le_of_lt low) high,fun _=>full33 lo hi⟩
  · exact ⟨fun _=>fun low high => partial41 lo hi (Nat.succ_le_of_lt low) high,fun _=>full41 lo hi⟩
  · exact ⟨fun _=>fun low high => partial50 lo hi (Nat.succ_le_of_lt low) high,fun _=>full50 lo hi⟩
  · exact ⟨fun _=>fun low high => partial64 lo hi (Nat.succ_le_of_lt low) high,fun _=>full64 lo hi⟩

theorem classify {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (lo:2334≤h) (hi:h≤2411) (b:Fin 8) (S:Finset Surface) (live:S.Nonempty)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement SpreadCatalogue.shape q)
    {f:Equation} (whole:ProjectedProduct S f) (large:grade b≤f.natDegree) :
    ∃ G:Pade.Row SeedField, G.primitive ∧ G.graphDegree≤maxGraph b ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content b) := by
  have fits:TerminalBanks.inside SpreadCatalogue.shape SpreadCatalogue.shape:=by unfold TerminalBanks.inside;decide
  have width:SpreadCatalogue.shape.B*(131071-h)≤SpreadCatalogue.shape.m*agreement:=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo _)).trans (by decide)
  have ok:2≤grade b ∧ 2*content b<grade b:=by fin_cases b <;> decide
  obtain ⟨l,r⟩:=prices b lo hi
  obtain ⟨g,proj,small|graph⟩:=PadeCutoff.counted_packet (by omega) (hi.trans (by decide))
    (hi.trans_lt (by decide)) Crt word SpreadCatalogue.box fits (by decide) (by decide)
    (by decide) (by decide) width SpreadCatalogue.node_eq.le SpreadCatalogue.pole_cap S live geo pass ok.1 ok.2 l r
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proj)) small).elim
  · exact graph

def band (e:ℕ):Fin 8:=
  if e<23 then 0 else if e<25 then 1 else if e<28 then 2 else if e<33 then 3
  else if e<41 then 4 else if e<50 then 5 else if e<64 then 6 else 7

theorem lower_bound {e:ℕ} (large:22≤e) : grade (band e)≤e := by
  unfold band
  split_ifs <;> dsimp [grade] <;> omega

/-- The actual terminal union has an admissible native graph in the
grade band containing its own degree. -/
theorem graph_above_twenty_one {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (lo:2334≤h) (hi:h≤2411) (S:Finset Surface) (live:S.Nonempty)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement SpreadCatalogue.shape q)
    {f:Equation} (whole:ProjectedProduct S f) (large:22≤f.natDegree) :
    ∃ G:Pade.Row SeedField,G.primitive ∧ G.graphDegree≤maxGraph (band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content (band f.natDegree)) :=
  classify Crt word lo hi (band f.natDegree) S live geo pass whole (lower_bound large)

end

#print axioms graph_above_twenty_one
end Checkpoint.EarlyJoinSpread

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeSpread. -/
section PackedOriginalSource



set_option Elab.async false

namespace Checkpoint.EarlyJoinBridgeSpread

noncomputable section
open Finset Polynomial
open K1 (p)
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966
open Research6969
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
abbrev agreement : ℕ:=179720
def grade (b:Fin 8):ℕ:=![22,23,25,28,33,41,50,64] b
def content (b:Fin 8):ℕ:=![9,9,9,9,9,9,10,12] b
def maxGraph (b:Fin 8):ℕ:=![6,6,5,4,4,3,3,2] b

private theorem excluded {h e a n : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (ap : 0 < a) (ep : 0 < e)
    (full : 2*SpreadInterval.D*SpreadInterval.maxOrder SpreadCatalogue.shape e <
      SpreadCatalogue.shape.m*agreement)
    (cost : SpreadInterval.costSum SpreadCatalogue.shape agreement e a n 2412 2432 ≤ 1332257468) :
    PadeCutoff.excluded agreement h e a n SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  apply SpreadInterval.excluded (by decide) lo hi (by decide) (by decide) ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;> apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;> decide +kernel

private theorem cost_22_7_20 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 7 20 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_22_8_21 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 8 21 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_22_9_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 9 22 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial22 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 7 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 22 a (22-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_7_20
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_8_21
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_9_22

private theorem cost_22_12_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 12 22 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_22_13_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 22 13 22 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full22 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 12 ≤ a) (ah : a ≤ 13) :
    PadeCutoff.excluded agreement h 22 a 22 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_12_22
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_22_13_22

private theorem cost_23_7_21 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 7 21 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_8_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 8 22 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_9_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 9 23 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial23 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 7 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 23 a (23-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_7_21
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_8_22
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_9_23

private theorem cost_23_12_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 12 23 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_13_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 13 23 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_23_14_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 23 14 23 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full23 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 12 ≤ a) (ah : a ≤ 14) :
    PadeCutoff.excluded agreement h 23 a 23 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_12_23
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_13_23
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_23_14_23

private theorem cost_25_6_22 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 6 22 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_7_23 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 7 23 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_8_24 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 8 24 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_9_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 9 25 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial25 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 6 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 25 a (25-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_6_22
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_7_23
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_8_24
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_9_25

private theorem cost_25_13_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 13 25 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_14_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 14 25 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_15_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 15 25 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_25_16_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 25 16 25 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full25 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 13 ≤ a) (ah : a ≤ 16) :
    PadeCutoff.excluded agreement h 25 a 25 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_13_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_14_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_15_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_25_16_25

private theorem cost_28_5_24 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 5 24 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_6_25 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 6 25 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_7_26 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 7 26 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_8_27 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 8 27 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_9_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 9 28 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial28 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 5 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 28 a (28-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_5_24
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_6_25
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_7_26
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_8_27
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_9_28

private theorem cost_28_15_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 15 28 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_16_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 16 28 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_17_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 17 28 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_18_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 18 28 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_28_19_28 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 28 19 28 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full28 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 15 ≤ a) (ah : a ≤ 19) :
    PadeCutoff.excluded agreement h 28 a 28 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_15_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_16_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_17_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_18_28
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_28_19_28

private theorem cost_33_5_29 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 5 29 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_6_30 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 6 30 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_7_31 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 7 31 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_8_32 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 8 32 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_9_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 9 33 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial33 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 5 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 33 a (33-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_5_29
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_6_30
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_7_31
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_8_32
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_9_33

private theorem cost_33_17_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 17 33 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_18_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 18 33 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_19_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 19 33 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_20_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 20 33 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_21_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 21 33 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_22_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 22 33 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_23_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 23 33 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_33_24_33 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 33 24 33 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full33 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 17 ≤ a) (ah : a ≤ 24) :
    PadeCutoff.excluded agreement h 33 a 33 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_17_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_18_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_19_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_20_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_21_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_22_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_23_33
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_33_24_33

private theorem cost_41_4_36 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 4 36 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_5_37 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 5 37 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_6_38 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 6 38 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_7_39 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 7 39 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_8_40 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 8 40 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_9_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 9 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial41 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 4 ≤ a) (ah : a ≤ 9) :
    PadeCutoff.excluded agreement h 41 a (41-9+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_4_36
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_5_37
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_6_38
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_7_39
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_8_40
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_9_41

private theorem cost_41_21_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 21 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_22_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 22 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_23_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 23 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_24_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 24 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_25_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 25 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_26_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 26 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_27_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 27 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_28_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 28 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_29_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 29 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_30_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 30 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_31_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 31 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_41_32_41 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 41 32 41 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full41 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 21 ≤ a) (ah : a ≤ 32) :
    PadeCutoff.excluded agreement h 41 a 41 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_21_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_22_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_23_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_24_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_25_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_26_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_27_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_28_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_29_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_30_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_31_41
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_41_32_41

private theorem cost_50_4_44 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 4 44 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_5_45 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 5 45 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_6_46 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 6 46 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_7_47 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 7 47 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_8_48 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 8 48 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_9_49 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 9 49 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_10_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 10 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial50 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 4 ≤ a) (ah : a ≤ 10) :
    PadeCutoff.excluded agreement h 50 a (50-10+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_4_44
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_5_45
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_6_46
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_7_47
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_8_48
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_9_49
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_10_50

private theorem cost_50_26_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 26 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_27_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 27 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_28_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 28 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_29_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 29 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_30_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 30 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_31_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 31 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_32_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 32 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_33_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 33 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_34_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 34 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_35_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 35 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_36_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 36 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_37_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 37 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_38_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 38 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_39_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 39 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_50_40_50 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 50 40 50 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full50 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 26 ≤ a) (ah : a ≤ 40) :
    PadeCutoff.excluded agreement h 50 a 50 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_26_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_27_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_28_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_29_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_30_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_31_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_32_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_33_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_34_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_35_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_36_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_37_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_38_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_39_50
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_50_40_50

private theorem cost_64_3_55 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 3 55 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_4_56 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 4 56 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_5_57 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 5 57 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_6_58 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 6 58 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_7_59 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 7 59 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_8_60 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 8 60 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_9_61 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 9 61 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_10_62 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 10 62 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_11_63 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 11 63 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_12_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 12 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem partial64 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 3 ≤ a) (ah : a ≤ 12) :
    PadeCutoff.excluded agreement h 64 a (64-12+a) SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_3_55
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_4_56
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_5_57
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_6_58
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_7_59
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_8_60
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_9_61
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_10_62
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_11_63
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_12_64

private theorem cost_64_33_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 33 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_34_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 34 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_35_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 35 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_36_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 36 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_37_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 37 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_38_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 38 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_39_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 39 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_40_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 40 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_41_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 41 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_42_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 42 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_43_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 43 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_44_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 44 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_45_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 45 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_46_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 46 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_47_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 47 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_48_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 48 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_49_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 49 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_50_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 50 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_51_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 51 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)
private theorem cost_64_52_64 :
    SpreadInterval.costSum SpreadCatalogue.shape agreement 64 52 64 2412 2432 ≤ 1332257468 :=
  ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem full64 {h a : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2432)
    (al : 33 ≤ a) (ah : a ≤ 52) :
    PadeCutoff.excluded agreement h 64 a 64 SpreadCatalogue.shape SpreadCatalogue.box
      SpreadCatalogue.nodes SpreadCatalogue.moment := by
  interval_cases a
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_33_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_34_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_35_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_36_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_37_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_38_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_39_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_40_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_41_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_42_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_43_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_44_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_45_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_46_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_47_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_48_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_49_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_50_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_51_64
  · exact excluded lo hi (by decide) (by decide) (by decide) cost_64_52_64

theorem prices (b:Fin 8) {h:ℕ} (lo:2412≤h) (hi:h≤2432) :
    (∀a,maxGraph b<a → a≤content b →
      PadeCutoff.excluded agreement h (grade b) a (grade b-content b+a)
        SpreadCatalogue.shape SpreadCatalogue.box SpreadCatalogue.nodes SpreadCatalogue.moment) ∧
    (∀a,grade b+1-(grade b+1)/2≤a → a≤grade b-content b →
      PadeCutoff.excluded agreement h (grade b) a (grade b)
        SpreadCatalogue.shape SpreadCatalogue.box SpreadCatalogue.nodes SpreadCatalogue.moment) := by
  fin_cases b
  · exact ⟨fun _=>fun low high => partial22 lo hi (Nat.succ_le_of_lt low) high,fun _=>full22 lo hi⟩
  · exact ⟨fun _=>fun low high => partial23 lo hi (Nat.succ_le_of_lt low) high,fun _=>full23 lo hi⟩
  · exact ⟨fun _=>fun low high => partial25 lo hi (Nat.succ_le_of_lt low) high,fun _=>full25 lo hi⟩
  · exact ⟨fun _=>fun low high => partial28 lo hi (Nat.succ_le_of_lt low) high,fun _=>full28 lo hi⟩
  · exact ⟨fun _=>fun low high => partial33 lo hi (Nat.succ_le_of_lt low) high,fun _=>full33 lo hi⟩
  · exact ⟨fun _=>fun low high => partial41 lo hi (Nat.succ_le_of_lt low) high,fun _=>full41 lo hi⟩
  · exact ⟨fun _=>fun low high => partial50 lo hi (Nat.succ_le_of_lt low) high,fun _=>full50 lo hi⟩
  · exact ⟨fun _=>fun low high => partial64 lo hi (Nat.succ_le_of_lt low) high,fun _=>full64 lo hi⟩

theorem classify {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (lo:2412≤h) (hi:h≤2432) (b:Fin 8) (S:Finset Surface) (live:S.Nonempty)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement SpreadCatalogue.shape q)
    {f:Equation} (whole:ProjectedProduct S f) (large:grade b≤f.natDegree) :
    ∃ G:Pade.Row SeedField, G.primitive ∧ G.graphDegree≤maxGraph b ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content b) := by
  have fits:TerminalBanks.inside SpreadCatalogue.shape SpreadCatalogue.shape:=by unfold TerminalBanks.inside;decide
  have width:SpreadCatalogue.shape.B*(131071-h)≤SpreadCatalogue.shape.m*agreement:=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo _)).trans (by decide)
  have ok:2≤grade b ∧ 2*content b<grade b:=by fin_cases b <;> decide
  obtain ⟨l,r⟩:=prices b lo hi
  obtain ⟨g,proj,small|graph⟩:=PadeCutoff.counted_packet (by omega) (hi.trans (by decide))
    (hi.trans_lt (by decide)) Crt word SpreadCatalogue.box fits (by decide) (by decide)
    (by decide) (by decide) width SpreadCatalogue.node_eq.le SpreadCatalogue.pole_cap S live geo pass ok.1 ok.2 l r
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proj)) small).elim
  · exact graph

def band (e:ℕ):Fin 8:=
  if e<23 then 0 else if e<25 then 1 else if e<28 then 2 else if e<33 then 3
  else if e<41 then 4 else if e<50 then 5 else if e<64 then 6 else 7

theorem lower_bound {e:ℕ} (large:22≤e) : grade (band e)≤e := by
  unfold band
  split_ifs <;> dsimp [grade] <;> omega

/-- The actual terminal union has an admissible native graph in the
grade band containing its own degree. -/
theorem graph_above_twenty_one {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (lo:2412≤h) (hi:h≤2432) (S:Finset Surface) (live:S.Nonempty)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement SpreadCatalogue.shape q)
    {f:Equation} (whole:ProjectedProduct S f) (large:22≤f.natDegree) :
    ∃ G:Pade.Row SeedField,G.primitive ∧ G.graphDegree≤maxGraph (band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content (band f.natDegree)) :=
  classify Crt word lo hi (band f.natDegree) S live geo pass whole (lower_bound large)

end

#print axioms graph_above_twenty_one
end Checkpoint.EarlyJoinBridgeSpread

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockSpread_4fd475a38edb55dc

-- merge9 module CP_MidJoinStockLedger
section Merged_CP_MidJoinStockLedger

set_option Elab.async false

namespace Checkpoint.MidJoinStockLedger

open Research6969 Research6966
namespace TerminalLedger

/-- Charge the two seed coordinates together. The narrower axis is also
bounded by the total seed degree, even when one of the net coefficients
is negative after applying the prefix credits. -/
theorem clipped_axes (c k v x cap narrow:ℤ) (nonneg:0≤k) (vx:x≤v)
    (vCap:v≤cap) (xCap:x≤narrow) (xn:0≤x):
    c*v+k*x ≤ max 0 c*cap + (max 0 (c+k)-max 0 c)*min narrow cap := by
  let base:=max 0 c
  let peak:=max 0 (c+k)
  have bb:0≤base:=le_max_left ..
  have p:base≤peak:=max_le_max_left _ (by omega)
  have off:=mul_le_mul_of_nonneg_right (le_max_right 0 c) (show 0≤v-x by omega)
  have on:=mul_le_mul_of_nonneg_right (le_max_right 0 (c+k)) xn
  have main:=mul_le_mul_of_nonneg_left vCap bb
  have side:=mul_le_mul_of_nonneg_left (le_min xCap (vx.trans vCap)) (sub_nonneg.mpr p)
  dsimp [base,peak] at main side
  linarith only [off,on,main,side]

theorem choose_degree (coefficient i lo hi : ℤ) (lower : lo ≤ i) (upper : i ≤ hi) :
    coefficient * i ≤ coefficient * (if 0 ≤ coefficient then hi else lo) := by
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left upper h
  · exact mul_le_mul_of_nonpos_left lower (le_of_not_ge h)

/-- One ledger for every ordinary native, affine, surface and rectangular
tariff. Its result charges only the excess over the actual terminal degrees
already paid by the prefix. -/
theorem split_cost (marks inside outside deg offDegree v w axis:ℤ)
    (gradeLo gradeHi seedMax narrowMax totalSeed:ℤ)
    (creditDegree creditSeed rawOff offTail constant ordinate seed axisRate:ℤ)
    (split:marks=inside+outside)
    (onFee:inside≤constant+ordinate*deg+seed*v+axisRate*axis)
    (offFee:outside≤rawOff*w+offTail)
    (bounds:gradeLo≤deg ∧ deg≤gradeHi ∧ v≤seedMax ∧ axis≤narrowMax ∧ axis≤v)
    (source:v+w≤totalSeed) (wn:0≤w) (xn:0≤axis) (dn:0≤offDegree)
    (ordNonneg:0≤creditDegree) (axisNonneg:0≤axisRate):
    let off:=max 0 (rawOff-creditSeed)
    let c:=seed-creditSeed-off
    marks-creditDegree*(deg+offDegree)-creditSeed*(v+w) ≤
      off*totalSeed+offTail+constant+
      (ordinate-creditDegree)*(if 0≤ordinate-creditDegree then gradeHi else gradeLo)+
      max 0 c*seedMax+(max 0 (c+axisRate)-max 0 c)*min narrowMax seedMax := by
  intro off c
  obtain ⟨dl,dh,vc,ac,av⟩:=bounds
  have offN:0≤off:=le_max_left ..
  have x1:=mul_le_mul_of_nonneg_right (le_max_right 0 (rawOff-creditSeed)) wn
  have x2:=mul_le_mul_of_nonneg_left source offN
  have y:=choose_degree (ordinate-creditDegree) deg gradeLo gradeHi dl dh
  have z:=clipped_axes c axisRate v axis seedMax narrowMax axisNonneg av vc ac xn
  have free:=mul_nonneg ordNonneg dn
  change (rawOff-creditSeed)*w≤off*w at x1
  dsimp only [c] at z ⊢
  linarith only [split,onFee,offFee,x1,x2,y,z,free]

end TerminalLedger

namespace OrdinaryLedger
open JointLedger (Book)
open K1 (p)

def raw (off:ℕ):ℕ:=if off=0 then 0 else JointLedger.coefficient off
def due (m:Book) (gradeCap off minDegree maxOn maxSeed:ℕ) (whole:Bool) (fixed y seed:ℤ):ℤ:=
  let offNet:=max 0 ((raw off:ℤ)-m.seedCredit)
  let ord:ℤ:=if whole then 0 else m.ordinateCredit
  let full:ℤ:=if whole then (m.ordinateCredit:ℤ)*minDegree else 0
  (m.fee:ℤ)+2*(gradeCap:ℤ)^2+offNet*m.seedMass+fixed-full+
    (y-ord)*(if 0≤y-ord then (maxOn:ℤ) else ((minDegree-off:ℕ):ℤ))+
    max 0 (seed-m.seedCredit-offNet)*maxSeed

theorem counts (m:Book) (gradeCap off minDegree maxOn maxSeed:ℕ) (whole:Bool) (fixed y seed:ℤ)
    {total paid onMarks offMarks onDegree offDegree onSeed offSeed:ℕ}
    (coverage:total≤paid+(onMarks+offMarks)) (prefixBill:paid+m.ordinateCredit*(onDegree+offDegree)+
      m.seedCredit*(onSeed+offSeed)≤m.fee) (small:offDegree≤off) (large:minDegree≤onDegree+offDegree)
    (yCap:onDegree≤maxOn) (vCap:onSeed≤maxSeed) (seedBound:onSeed+offSeed≤m.seedMass)
    (onFee:(onMarks:ℤ)≤(gradeCap:ℤ)^2+fixed+y*onDegree+seed*onSeed)
    (offFee:(offMarks:ℤ)≤(raw off:ℤ)*offSeed+(gradeCap:ℤ)^2):
    (total:ℤ)≤due m gradeCap off minDegree maxOn maxSeed whole fixed y seed := by
  let ord:ℤ:=if whole then 0 else m.ordinateCredit
  let extra:ℤ:=if whole then (m.ordinateCredit:ℤ)*minDegree else 0
  have paid':(paid:ℤ)+ord*((onDegree:ℤ)+offDegree)+m.seedCredit*((onSeed:ℤ)+offSeed)+extra ≤m.fee:=by
    have p:(paid:ℤ)+m.ordinateCredit*((onDegree:ℤ)+offDegree)+m.seedCredit*((onSeed:ℤ)+offSeed)≤m.fee:=by exact_mod_cast prefixBill
    cases whole with
    | false=>simpa [ord,extra] using p
    | true=>
      have h:(m.ordinateCredit:ℤ)*minDegree≤m.ordinateCredit*((onDegree:ℤ)+offDegree):=by exact_mod_cast Nat.mul_le_mul_left m.ordinateCredit large
      simp only [ord,extra,ite_true,zero_mul,add_zero]
      linarith
  have ordN:0≤ord:=by cases whole <;> simp [ord]
  have low:minDegree-off≤onDegree:=by omega
  have z:=TerminalLedger.split_cost ((onMarks:ℤ)+offMarks) onMarks offMarks onDegree offDegree
    onSeed offSeed 0 (minDegree-off:ℕ) maxOn maxSeed 0 m.seedMass ord m.seedCredit (raw off) ((gradeCap:ℤ)^2)
    ((gradeCap:ℤ)^2+fixed) y seed 0 rfl (by simpa using onFee) offFee
    ⟨by exact_mod_cast low,by exact_mod_cast yCap,by exact_mod_cast vCap,le_rfl,by positivity⟩
    (by exact_mod_cast seedBound) (by positivity) (by decide) (by positivity) ordN (by decide)
  simp only [add_zero,sub_self,zero_mul,add_zero] at z
  have total':(total:ℤ)≤paid+((onMarks:ℤ)+offMarks):=by exact_mod_cast coverage
  unfold due
  change (total:ℤ)≤_+_+_+fixed-extra+(y-ord)*(if 0≤y-ord then (maxOn:ℤ) else ((minDegree-off:ℕ):ℤ))+_
  linarith only [paid',z,total']

end OrdinaryLedger

namespace OffFirst
noncomputable section
open K1 (K p)
open K1_14 (Jet Equation Seeds SeedBound FX graphEval atX jetAt)
open K1_14_3 (Surface Parent SeedField ProjectedProduct)
open PadeNativeQuotient (Native)
open Finset Polynomial
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

/-- The non-native word tariffs are valid on the exclusive quotient because
a label that is not a root of the global off-graph polynomial has an actual
on-graph parent. Counting the entire specialized off factor first also gives
the exact seed credit of the original full projection. -/
abbrev On {u del} {M:P1.ModelAt 33775 u del} {Γ} (F:P1.FamilyAt 179720 M Γ)
    (q : Surface) (z : K) : Prop := ∀ P∈q.asIdeal, jetAt P (M.label z) (F.scalar z)=0

structure Parts {u del} {M:P1.ModelAt 33775 u del} {Γ} (F:P1.FamilyAt 179720 M Γ) (T:Finset K)
    (parents:Finset Surface) (G:Jet) (f H J:Equation) where
  onEq:Equation
  offLabels:Finset K
  onLabels:Finset K
  full_eq:f=J*onEq
  divides:onEq∣H
  nz:onEq≠0
  primitive:onEq.IsPrimitive
  separable:(onEq.map (algebraMap Seeds SeedField)).Separable
  degree:J.natDegree+onEq.natDegree=f.natDegree
  seed:K1_14_4.seedDegree J+K1_14_4.seedDegree onEq=K1_14_4.seedDegree f
  onSub:onLabels⊆T
  offSub:offLabels⊆T
  partition:onLabels.card+offLabels.card=T.card
  onRoots:∀z∈onLabels,(onEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0
  offRoots:∀z∈offLabels,(J.map (graphEval (M.label z))).eval (atX (F.scalar z))=0
  onSurface:∀z∈onLabels,∃q∈NearBook.owning G parents,On (M:=M) (Γ:=Γ) F q z

theorem parts {u del} {M:P1.ModelAt 33775 u del} {Γ} (F:P1.FamilyAt 179720 M Γ) {T:Finset K}
    (parents:Finset Surface) (G:Jet) {f H J:Equation} (full:JointProjection.Product parents f)
    (on:JointProjection.Product (NearBook.owning G parents) H) (off:JointProjection.Product (NearBook.outside G parents) J)
    (marks:∀z∈T,∃q∈parents,On (M:=M) (Γ:=Γ) F q z) : Nonempty (Parts F T parents G f H J) := by
  classical
  have union:NearBook.outside G parents∪NearBook.owning G parents=parents:=by
    ext q;simp only [NearBook.outside,NearBook.owning,mem_union,mem_filter];tauto
  obtain ⟨Q,eq,dvd,nz,deg,sep⟩:=JointProjection.exclusive off on (union ▸ full)
  let val (z:K):Equation→+*FX:=eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let B:=T.filter (fun z=>val z J=0)
  let A:=T\B
  have cap:B⊆T:=filter_subset _ _
  have aSub:A⊆T:=sdiff_subset
  have miss z (hz:z∈A):val z J≠0:=fun hit=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨aSub hz,hit⟩)
  have from_mark z (q:Surface) (atQ:On (M:=M) (Γ:=Γ) F q z) (s:Equation) (mem:C s∈q.asIdeal): val z s=0:=by
    simpa only [jetAt,Polynomial.eval₂_C,Polynomial.coe_eval₂RingHom,val] using atQ _ mem
  have root z (hz:z∈A): val z Q=0:=by
    obtain ⟨q,hq,atQ⟩:=marks z (aSub hz)
    have h:=from_mark z q atQ f (full.vanishes hq)
    rw [eq,map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (miss z hz)
  have read (z) (q:Equation):val z q=(q.map (graphEval (M.label z))).eval (atX (F.scalar z)):=by simp [val,Polynomial.eval_map]
  refine ⟨⟨Q,B,A,eq,dvd,nz,(JointProjection.remainder on dvd).1,sep,deg,?_,aSub,cap,card_sdiff_add_card_eq_card cap,
    fun z hz=>(read z Q).symm.trans (root z hz),fun z hz=>(read z J).symm.trans (mem_filter.mp hz).2,?_⟩⟩
  · rw [eq,K1_14_4.seedDegree_mul off.primitive.ne_zero nz]
  · intro z hz
    obtain ⟨q,hq,atQ⟩:=marks z (aSub hz)
    by_cases owner:G∈q.asIdeal
    · exact ⟨q,mem_filter.mpr ⟨hq,owner⟩,atQ⟩
    · exact (miss z hz (from_mark z q atQ J (off.vanishes (mem_filter.mpr ⟨hq,owner⟩)))).elim

end
end OffFirst

noncomputable section

open K1 (I K p)
open K1_14 (Jet Equation L atMark jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface Parent ProjectedProduct)
open PadeNativeQuotient (Native)
open JointLedger (Book coefficient)
open Finset Polynomial
open scoped Classical

private def markedPrice (e v : ℕ) : ℕ :=
  if e=0 then 0 else coefficient e*v+(max 3 e-1)*e

private theorem coefficient_mono : Monotone coefficient := by
  intro e n le
  unfold coefficient
  apply Nat.mul_le_mul_right
  exact Nat.sub_le_sub_right (Nat.add_le_add (Near6969FactorPrice.rate_mono (max_le_max_left 3 le))
    (Nat.mul_le_mul_left 2 le)) _

private theorem marked_fee {e n v grade:ℕ} (le:e≤n) (bound:e≤grade) (ge:3≤grade) :
    markedPrice e v≤OrdinaryLedger.raw n*v+grade^2 := by
  by_cases z:e=0
  · simp [z,markedPrice]
  · have npos:n≠0:=by omega
    rw [markedPrice,ite_eq_right z,OrdinaryLedger.raw,ite_eq_right npos,pow_two]
    have tail:max 3 e-1≤grade:=(Nat.sub_le ..).trans (max_le ge bound)
    exact Nat.add_le_add (Nat.mul_le_mul_right v (coefficient_mono le)) (Nat.mul_le_mul tail bound)

structure Packet {u : P1.Words} {del : Finset I} {M : P1.ModelAt 33775 u del}
    {Γ : Finset K} (F : P1.FamilyAt 179720 M Γ)
    {D : PoleData M.overhead.toNat} (crt : CRTLift D) (m : Book) (grade : ℕ) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : JointProjection.Product parents projected
  geometry : ∀ q∈parents, Parent q
  terminal : ∀ q∈parents, TerminalBanks.Pass crt (fun i => algebraMap K L (M.word i))
    179720 SpreadCatalogue.shape q
  degree_cap : projected.natDegree≤grade
  seed_cap : K1_14_4.seedDegree projected≤m.seedMass
  bill : paid.card+m.ordinateCredit*projected.natDegree+m.seedCredit*K1_14_4.seedDegree projected≤m.fee
  covers : ∀ z∈Γ, z∈paid ∨ ∃ q∈parents, OffFirst.On (M:=M) (Γ:=Γ) F q z

variable {u : P1.Words} {del : Finset I} {M : P1.ModelAt 33775 u del} {Γ : Finset K}
variable {F : P1.FamilyAt 179720 M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}
variable {m : Book} {gc : ℕ} (P : Packet F crt m gc)

abbrev remaining := Γ\P.paid

theorem remaining_marks : ∀ z∈remaining P, ∃ q∈P.parents, OffFirst.On (M:=M) (Γ:=Γ) F q z :=
  fun z hz => (P.covers z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2

variable {G : Pade.Row SeedField} (N : Native G) {H J : Equation}
variable (S : OffFirst.Parts F (remaining P) P.parents N.poly P.projected H J)

/-- Pay the actual off-graph factor and debit both retained credits. -/
theorem invoice (hi : M.overhead.toNat≤2579) (degreeCap : 3≤gc) (massFit : m.seedMass≤6434)
    (moff : JointProjection.Product (NearBook.outside N.poly P.parents) J)
    {off minG maxOn maxSeed : ℕ} (offDeg : J.natDegree≤off) (tiny : off<48)
    (lower : minG≤P.projected.natDegree) (gd : S.onEq.natDegree≤maxOn)
    (seed : K1_14_4.seedDegree S.onEq≤maxSeed)
    (mode : Bool) (fixed y z : ℤ)
    (onCost : (S.onLabels.card:ℤ)≤(gc:ℤ)^2+fixed+y*S.onEq.natDegree+z*K1_14_4.seedDegree S.onEq) :
    (Γ.card:ℤ)≤OrdinaryLedger.due m gc off minG maxOn maxSeed mode fixed y z := by
  let v:=K1_14_4.seedDegree J
  have cap:v≤m.seedMass:=((Nat.le_add_right ..).trans_eq S.seed).trans P.seed_cap
  have pay := MidJoinStockMarked.owned_count F (S.offSub.trans sdiff_subset) hi J moff.primitive moff.separable
    (offDeg.trans_lt tiny) le_rfl (cap.trans massFit)
    (fun x hx => by simpa [atMark,Polynomial.eval_map] using S.offRoots x hx)
  have rounded : S.offLabels.card ≤ markedPrice J.natDegree v := by
    by_cases zero : J.natDegree = 0
    · simpa [markedPrice,zero] using pay
    · have move : MidJoinStockMarked.rate (max 3 J.natDegree)+(2*J.natDegree-1) =
          MidJoinStockMarked.rate (max 3 J.natDegree)+2*J.natDegree-1 := by omega
      rw [ite_eq_right zero,move] at pay
      simpa [markedPrice,zero,coefficient,v,Nat.mul_assoc] using pay
  have tail := rounded.trans (marked_fee offDeg ((Nat.le_add_right ..).trans (S.degree.le.trans P.degree_cap)) degreeCap)
  have total:Γ.card≤P.paid.card+(S.onLabels.card+S.offLabels.card):=by
    rw [S.partition,Nat.add_comm]
    exact card_le_card_sdiff_add_card
  have prefixPaid:P.paid.card+m.ordinateCredit*(S.onEq.natDegree+J.natDegree)+
      m.seedCredit*(K1_14_4.seedDegree S.onEq+v)≤m.fee:=by
    rw [Nat.add_comm S.onEq.natDegree,S.degree]
    change _+m.seedCredit*(K1_14_4.seedDegree S.onEq+K1_14_4.seedDegree J)≤m.fee
    rw [Nat.add_comm (K1_14_4.seedDegree S.onEq),S.seed]
    exact P.bill
  have ground:minG≤S.onEq.natDegree+J.natDegree:=by rw [Nat.add_comm,S.degree];exact lower
  have seedCap:K1_14_4.seedDegree S.onEq+v≤m.seedMass:=by
    rw [Nat.add_comm];exact S.seed.le.trans P.seed_cap
  exact OrdinaryLedger.counts m gc off minG maxOn maxSeed mode fixed y z total prefixPaid offDeg ground gd seed seedCap
    onCost (by exact_mod_cast tail)

#print axioms OffFirst.parts
#print axioms invoice

end
end Checkpoint.MidJoinStockLedger

end Merged_CP_MidJoinStockLedger
