import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinHelper_b79d5afc7215f8b7
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinRates_12e2a37960c09fbd
import ProximityPrize.SubmissionLower.CP_EarlyJoinNormal
import ProximityPrize.SubmissionLower.CP_EarlyJoinSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinPower
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescueEngine
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescueBase
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
set_option Elab.async false

-- merge9 module CP_EarlyJoinWide
section Merged_CP_EarlyJoinWide

set_option Elab.async false

section Z6969Source0601
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000

namespace Lower6960.EarlyJoinWide

open Research6969
open Research6969.TransitionBanks
open K1_14 (L)
open K1_14_1 (PoleData CRTLift evaluated)
open Lower6960.HelperSource
open P1_7_4 (Mass)

abbrev count : ℕ := 21
abbrev firstHeight : ℕ := 2334
abbrev lastHeight : ℕ := 2411
abbrev agreement : ℕ := 179720

def reserve (i : Fin count) : ℕ := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 21, 36, 41, 41, 65, 76, 76, 76, 76] i
def bank (i : Fin count) : P1_7.Bank :=
  ![bank2 1529, bank8 1694, bank14 1831, bank21 1963, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank73 5660, bank85 2903, bank74 6544, bank116 3644, bank132 9317, bank148 6656, bank117 49199, bank198 9780, bank207 11435, bank179 76613, bank173 184768, bank169 292467] i

theorem free_checked (i : Fin count) : Stock6971Sources.Free firstHeight (reserve i) (bank i) := by
  fin_cases i
  · exact ⟨rank2 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank8 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank14 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank21 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank32 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank41 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank42 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank48 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank61 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank73 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank85 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank74 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank116 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank132 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank148 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank117 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank198 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank207 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank179 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank173 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨rank169 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide, by decide +kernel, by decide +kernel⟩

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
  [![13965, 178234, 835524, 4738040],
   ![23965/2, 638225/4, 1444437/2, 8475929/2],
   ![17372/3, 230512/3, 629864, 3352561],
   ![7059/2, 743997/16, 376305, 19643741/9],
   ![16211/9, 851639/36, 482245/2, 5031049/4],
   ![24292/27, 12821, 524355/4, 29910923/36],
   ![73478/121, 1314218/121, 5925831/49, 29910923/36],
   ![73478/121, 1314218/121, 5925831/49, 6160324/9],
   ![73478/121, 1141617/121, 99855, 401956],
   ![77324/147, 3687442/441, 8102131/98, 401956],
   ![77324/147, 3687442/441, 8102131/98, 401956],
   ![61324/121, 3687442/441, 5856386/75, 401956],
   ![61324/121, 923839/121, 1790408/25, 9116377/32],
   ![61324/121, 923839/121, 1790408/25, 9116377/32],
   ![61324/121, 11170728/1681, 58368, 9116377/32],
   ![1322245/3362, 11170728/1681, 58368, 9116377/32],
   ![1322245/3362, 8168588/1323, 55043139/1058, 95648400/361],
   ![1322245/3362, 16330489/2738, 49014791/972, 160202063/605],
   ![470505/1369, 16330489/2738, 49014791/972, 160202063/605],
   ![461692/1369, 16330489/2738, 49014791/972, 160202063/605],
   ![459151/1369, 16330489/2738, 49014791/972, 160202063/605]]

def suppliedDegreeRates : List ℕ := [389083703, 388126102, 388260904, 388304270, 386845787, 389010179, 388311592, 388691591, 162716559, 163566869, 163638726, 163457698, 87370845, 87370845, 80626634, 107152128, 115478646, 115428840, 148643765, 183775545, 243003640]
def suppliedHeightRates : List ℕ := [880392, 883017, 882648, 882529, 886527, 880594, 882509, 881467, 2356099, 2341958, 2340763, 2343773, 4549167, 4549167, 4946135, 3677896, 3390832, 3392225, 2590142, 2066723, 1506137]
def retainedCredit (i : Fin 4) : ℕ := ![128991192184800, 1597290774980, 218703276000, 4035632720] i
abbrev prefixCap : ℕ := 222682272009284907

end Lower6960.EarlyJoinWide
end Z6969Source0601
section Z6969Source0602
set_option autoImplicit true
set_option Elab.async false

section Merged_R6960MainGeometry

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

namespace Lower6960.EarlyJoinWide
open Finset Polynomial
open K1 (I K)
open K1_14 (L Shape Jet jetAt seedHasse)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient toJet jetMarkHom)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart)
open K1_14_2_2R (chainCompatible)
open HelperPrefix (timesShape)
open EarlyJoinHelper (helperBank helperCutoff)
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
    (lo : 2334≤M.overhead.toNat) (hi : M.overhead.toNat≤2411)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    Nonempty (Rows F Crt) := by
  have hiAll : M.overhead.toNat ≤ 33775 := hi.trans (by decide)
  choose P inside nz using free_rows Crt (word M) lo hi
  obtain ⟨out⟩ := PrefixRows.prepare P freeShape copies _ _ nz
    (fun i => evaluated_shape Crt (word M) (inside i))
    (EarlyJoinHelper.helper_nonzero Crt (word M) lo hiAll)
    (fun Q hQ => evaluated_shape Crt (word M) hQ)
    (fun _ _ g h cop => EarlyJoinHelper.helper_not_two Crt (word M) lo hiAll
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
      have wh := EarlyJoinHelper.helper_width lo hiAll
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

end Lower6960.EarlyJoinWide

end
end Merged_R6960MainGeometry

section Merged_R6960MainGeometryIntro

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.EarlyJoinWide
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

end Lower6960.EarlyJoinWide

end
end Merged_R6960MainGeometryIntro

section Merged_R6960MainGeometryProcess

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.EarlyJoinWide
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

end Lower6960.EarlyJoinWide

end
end Merged_R6960MainGeometryProcess

section Merged_R6960MainGeometryBills

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

namespace Lower6960.EarlyJoinWide
open Finset Polynomial
open K1 (K)
open K1_14 (Jet atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass mass_mono weight dot CutCover emptyCut)
open P1_7_4 (Mass massQ massQ_mono dotQ pairedCap weightedBill bill_bound)
open Mid6971RescueGeometry (Model Family OnMark label_injective beforeCuts)
open EarlyJoinRates (fixedFee fixed_count)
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) (hi : M.overhead.toNat≤2411) :
    R.fixedMarks.card≤fixedLimit := by
  calc
    _ ≤ ∑ i : Fin 21, (R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation).card :=
      card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _=>(card_union_le _ _).trans (Nat.add_le_add
      (EarlyJoinRates.fixed_count R.family hi (free_ode_guard i) _ (R.fixedFree i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2))
      (EarlyJoinRates.fixed_count R.family hi (moving_ode_guard i) _ (R.fixedMoving i).equation_caps (filter_subset _ _)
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

end Lower6960.EarlyJoinWide

end
end Merged_R6960MainGeometryBills

section Merged_R6960MainGeometryInvoice

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

namespace Lower6960.EarlyJoinWide
open Finset
open K1 (p)
open P1_7_4 (Mass dotQ weightedBill)
open Mid6971RescueGeometry (beforeCuts)
open EarlyJoinRates (RateOK curveUnit endpointDegree)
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

end Lower6960.EarlyJoinWide

end
end Merged_R6960MainGeometryInvoice
end Z6969Source0602

section Z6969Source0603
set_option autoImplicit true
set_option Elab.async false

section Merged_R6960MainGeometryFee
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.EarlyJoinWide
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
open EarlyJoinRates (curveMarks mem_curveMarks curve_tariff rated_curve_count fixedFee fixed_count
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
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) (hi : M.overhead.toNat≤2411) :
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
    EarlyJoinRates.fixed_count R.family hi guard E ocaps (filter_subset _ _)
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
    (C : CutBooks ini) (hiM : M.overhead.toNat≤2411) {i : ℕ} (hi : i<21) :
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
    (C : CutBooks ini) (hi : M.overhead.toNat≤2411) : C.lossMarks.card + retainedCharge ini.final ≤ lossLimit.ceil.toNat := by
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
    (C : CutBooks ini) (hi : M.overhead.toNat≤2411) : C.paid.card + retainedCharge ini.final ≤ mainFee := by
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
    (hi : M.overhead.toNat≤2411) (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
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
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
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

end Lower6960.EarlyJoinWide

end
end Merged_R6960MainGeometryFee
end Z6969Source0603

end Merged_CP_EarlyJoinWide

-- merge9 module CP_EarlyJoinOuter
section Merged_CP_EarlyJoinOuter

set_option Elab.async false

section Z6969Source0677
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000

namespace Lower6960.EarlyJoinOuter
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

/-- Split using the actual outer prefix, and derive the native physical
baseline of every nontrivial exception at the near endpoint. -/
theorem split {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ R : EarlyJoinWide.Rows F Crt, R.out.exception = 1 ∨
      ∃ phys : HelperPhysicalModel.Model Crt R.out.exception,
        PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
          (EarlyJoinHelper.helperCutoff M.overhead.toNat)) R.out.exception ∧
        R.out.exception.natDegree = 1 ∧
        1 ≤ jetDegree R.out.exception ∧ jetDegree R.out.exception ≤ 7 ∧
        1 ≤ seedDegree R.out.exception ∧ seedDegree R.out.exception ≤ 61 ∧
        (2 ≤ jetDegree R.out.exception → seedDegree R.out.exception ≤ 56) ∧
        jetDegree R.out.exception * 128660 - 1 ≤ RawPhysicalDegree.weight
          (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw := by
  obtain ⟨R⟩ := EarlyJoinWide.rows F Crt lo hi noPole residues
  refine ⟨R, ?_⟩
  rcases R.out.kind with unit | common
  · exact Or.inl unit
  have hiAll : M.overhead.toNat ≤ 33775 := hi.trans (by decide)
  obtain ⟨line, jd, jmax, sd, smax, nonlinear⟩ :=
    EarlyJoinHelper.helper_common_caps Crt (word M) lo hiAll
      common.1 common.2.2.1 common.2.1 common.2.2.2
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model Crt common.1 common.2.1
  have hraw : 0 < 131071-M.overhead.toNat := by omega
  have lower := HelperWeightCap.weight_lower phys common.1.ne_zero _ hraw
  have endpoint : 128660 ≤ 131071-M.overhead.toNat := by omega
  have m := Nat.mul_le_mul_left (jetDegree R.out.exception) endpoint
  rw [Nat.mul_comm (jetDegree R.out.exception) (131071-M.overhead.toNat)] at m
  rw [line] at lower
  exact Or.inr ⟨phys, common, line, jd, jmax, sd, smax, nonlinear, by omega⟩

end
end Lower6960.EarlyJoinOuter
end Z6969Source0677

section Z6969Source0678
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.EarlyJoinOuter
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (toJet)
open K1_14_2_2 (Active mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open Mid6971RescueGeometry (Model Family OnSurface word)
open Research6969 Research6966
open scoped Classical BigOperators Differential

abbrev affineFee : ℕ :=
  p*61+(3*(133482*61)^2*(262144-133482)^3)/(179720-133482)^3

private theorem affine_roots {u deleted} {M : Model u deleted} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) (hi : M.overhead.toNat≤2411)
    {G : Jet} (prime : Prime G) (slope : G.natDegree=1) (affine : jetDegree G=1)
    (width : seedDegree G≤61) (roots : ∀γ∈T,jetAt G (M.label γ) (F.scalar γ)=0) :
    T.card≤affineFee := by
  obtain ⟨graph,N,gp,eq,deg⟩ := HelperGraph.of_prime prime slope
  let ev (γ : K) := eval₂RingHom (eval₂RingHom (graphEval (M.label γ)) (atX (F.scalar γ)))
    (atX (F.scalar γ).derivative)
  let q (γ : K) : Surface := ⟨RingHom.ker (ev γ), RingHom.ker_isPrime _⟩
  have own : NativeAffineRows.Owned F T (T.image q) N := by
    intro z hz
    refine ⟨q z,mem_image.mpr ⟨z,hz,rfl⟩,?_,fun _ h=>h⟩
    rw [eq]
    exact roots z hz
  have cap j i : (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _=>1) 61 := by
    rw [eq]
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [←Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans ((K1_14_2_2_2_1.seedDegree_le G 61).mp width j i)
  exact NativeAffineTariff.price_floor F sub N gp (deg.trans affine) 61 (by decide) cap
    (by decide) 133482 (by omega) (by decide) (by decide) (by decide) (by decide) own

/-- The refitted actual main packet transfers when the outer exception is
a unit or its affine zero marks have been paid. -/
theorem ordinary {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : EarlyJoinWide.Rows F Crt)
    (hi : M.overhead.toNat≤2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (mode : R.out.exception=1 ∨ Prime R.out.exception ∧ R.out.exception.natDegree=1 ∧
      jetDegree R.out.exception=1 ∧ seedDegree R.out.exception≤61) :
    Nonempty (EarlyJoinPrefix.Packet F Crt 234329630343844473 133994566145700 1590006772040 351 6143) := by
  obtain ⟨J,C,A,pay,ms,mg,mo,covered⟩:=R.main_prefix hi noPole residues
  let T := Γ.filter (fun γ=>jetAt R.out.exception (M.label γ) (F.scalar γ)=0)
  have affinePay : T.card≤affineFee := by
    rcases mode with unit | ⟨prime,slope,affine,width⟩
    · have empty : T=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro γ mem
        have root := (mem_filter.mp mem).2
        simpa [unit,jetAt] using root
      simp [empty]
    · exact affine_roots F (filter_subset _ _) hi prime slope affine width
        (fun _ h=>(mem_filter.mp h).2)
  have ma (P) (mem : P∈J.final) : Active P := (J.kept_geom (mem_filter.mp mem).1).1
  obtain ⟨f,project⟩ := JointProjection.exists_product A (fun q h => (mg q h).1)
  have measures := JointProjection.measures project J.final ma mo
  have md : mass J.final 0≤335 := by
    apply Nat.le_of_lt_succ
    have q := ms 0
    change (mass J.final 0:ℚ)≤459151/1369 at q
    exact_mod_cast q.trans_lt (by decide +kernel : (459151:ℚ)/1369<336)
  have mv : mass J.final 1≤5964 := by
    apply Nat.le_of_lt_succ
    have q := ms 1
    change (mass J.final 1:ℚ)≤16330489/2738 at q
    exact_mod_cast q.trans_lt (by decide +kernel : (16330489:ℚ)/2738<5965)
  let ordCredit : ℕ := 133994566145700
  let seedCredit : ℕ := 1590006772040
  let w := EarlyJoinWide.retainedCredit
  let adjust := (ordCredit-w 0)*335+(seedCredit-w 1)*5964
  have adj : ordCredit*f.natDegree+seedCredit*K1_14_4.seedDegree f ≤
      EarlyJoinWide.retainedCharge J.final+adjust := by
    have cov0 := EarlyJoinPairExit.compensate ordCredit (w 0) (mass J.final 0) 335 md
    have cov1 := EarlyJoinPairExit.compensate seedCredit (w 1) (mass J.final 1) 5964 mv
    have pr0 := Nat.mul_le_mul_left ordCredit measures.1
    have pr1 := Nat.mul_le_mul_left seedCredit measures.2
    unfold EarlyJoinWide.retainedCharge adjust
    change _ ≤ (∑k,w k*mass J.final k)+_
    simp only [Fin.sum_univ_four]
    omega
  have total : EarlyJoinWide.prefixCap+adjust+affineFee≤234329630343844473 := by decide +kernel
  refine ⟨⟨C.paid∪T,A,f,project,fun q h=>(mg q h).1,fun q h=>(mg q h).2,
    (measures.1.trans md).trans (by decide),(measures.2.trans mv).trans (by decide),?_,?_⟩⟩
  · have union := card_union_le C.paid T
    change (C.paid∪T).card+ordCredit*f.natDegree+seedCredit*K1_14_4.seedDegree f≤234329630343844473
    omega
  · intro γ mem
    by_cases root : jetAt R.out.exception (M.label γ) (F.scalar γ)=0
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem,root⟩))
    · rcases covered γ (mem_filter.mpr ⟨mem,root⟩) with paid | surface
      · exact Or.inl (mem_union_left _ paid)
      · exact Or.inr surface

end
end Lower6960.EarlyJoinOuter
end Z6969Source0678

end Merged_CP_EarlyJoinOuter

-- merge9 module CP_EarlyJoinLightBound
section Merged_CP_EarlyJoinLightBound

set_option Elab.async false

set_option autoImplicit true

namespace Lower6960.EarlyJoinPrefix

noncomputable section
open K1 (K I p)
open K1_14 (Jet L jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open Mid6971RescueGeometry (Model Family)
open Research6966
open Finset

abbrev lowFee : ℕ := 23296222606163623
abbrev seed (i : Fin 56) : ℕ := i.val+1
def threshold (i : Fin 56) : ℕ :=
  ![308377,308369,308357,308339,308316,308288,308251,308209,
    308161,308107,308048,307983,307912,307836,307754,307664,
    307566,307462,307353,307237,307116,306989,306855,306716,
    306571,306420,306263,306100,305932,305757,305576,305390,
    305197,304999,304795,304585,304368,304146,303918,303684,
    303445,303199,302947,302690,302426,302157,301881,301600,
    301313,301020,300721,300416,300105,299788,299466,299137] i

theorem low_quadratic_count {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (lo : 2334≤M.overhead.toNat) (hi : M.overhead.toNat≤2411)
    (noPole : ∀ j i,(D.block j).eval (K1_14_1.nodeL i)≠0)
    (residues : ∀ γ∈T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (ns : G.natDegree=1) (quad : K1_14_2_2_2_1.jetDegree G=2) (i : Fin 56)
    (cap : K1_14_2_2_2_1.seedDegree G≤seed i)
    (low : RawPhysicalDegree.weight (131071-M.overhead.toNat)
       (131071-M.overhead.toNat-1) phys.raw<threshold i)
    (root : ∀ γ∈T,jetAt G (M.label γ) (F.scalar γ)=0) : T.card≤lowFee := by
  have nodes (j : I) : (poleProduct D).eval (algebraMap K L (K1.node j))≠0 := by
    rw [poleProduct,Polynomial.eval_mul]
    exact mul_ne_zero (noPole 0 j) (noPole 1 j)
  have ok (i : Fin 56) : Checkpoint.EarlyJoinNode.Valid 2411 (seed i) (threshold i) lowFee := by
    fin_cases i <;> decide +kernel
  have small : 3*seed i<p := by have h := i.isLt; unfold seed; change 3*(i.val+1)<2130706433; omega
  exact Checkpoint.EarlyJoinNode.family F sub rfl (by omega) hi (by decide) phys prime ns quad small
    ((K1_14_2_2_2_1.seedDegree_le G _).mp cap) nodes residues root low (ok i)

end
end Lower6960.EarlyJoinPrefix

end Merged_CP_EarlyJoinLightBound

-- merge9 module CP_EarlyJoinFast
section Merged_CP_EarlyJoinFast

namespace Checkpoint.EarlyJoinHist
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

open Lower6960.EarlyJoinMain in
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

open Lower6960.EarlyJoinMain in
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

open Lower6960.EarlyJoinMain in
abbrev histOK (s : Plan) : Bool := histOKUsing s #[]

open Lower6960.EarlyJoinMain in
theorem history_step_of_fast (s : Plan) (h : histOK s = true) :
    ∀ (i : Fin s.last) (k : Fin 4),
      let j : Fin s.count := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      min (s.history i.val k)
        (pairedCap (s.freeShape j) (s.movingShape j) (s.reserve j) true k) ≤
          s.history (i.val + 1) k :=
  history_step_of_fast_using s #[] h


end Checkpoint.EarlyJoinHist
section Z6969Source0690
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Lower6960.EarlyJoinMain.Pricing
noncomputable section

open K1 (p)

private def ratio (a : ℕ) : ℚ := (a : ℚ) / ((p+1 : ℕ) : ℚ)
private def slope (b : Band) : ℚ := 2*(1+2*b.lambda)
private def constant (b : Band) : ℚ := b.mu-(1+2*b.lambda)

def quadratic (b : Band) (a : ℕ) : ℚ := ratio a * slope b
def linear (b : Band) (a : ℕ) : ℚ := slope b - ratio a * constant b

private def raw (b : Band) (a : ℕ) (g : ℚ) : ℚ :=
  (1-ratio a*g)*(slope b*g+constant b)

private theorem unit_eq (b : Band) (g : ℕ) :
    b.curveUnit g = slope b*(g : ℚ)+constant b := by
  cases b
  · change (2*(g:ℚ)-1)*(1+2*EarlyJoinRates.density*EarlyJoinRates.endpointDegree)+
      EarlyJoinMath.mu = _
    unfold slope constant Band.lambda Band.mu EarlyJoinRates.density
    norm_num [Band.last, Band.mu, EarlyJoinRates.endpointDegree, EarlyJoinMath.mu, EarlyJoinRates.siteRatio]; ring

private theorem unit_nonneg (b : Band) {g : ℕ} (pg : 0 < g) :
    0 ≤ b.curveUnit g := by
  rw [unit_eq]
  have h : (1 : ℚ) ≤ g := by exact_mod_cast pg
  have l : 0 ≤ 1 + 2*b.lambda := by linarith [b.lambda_nonneg]
  unfold slope constant
  have m : 0 ≤ (2*(g:ℚ)-1)*(1+2*b.lambda) :=
    mul_nonneg (by linarith only [h]) l
  linarith only [m, b.mu_nonneg]

private theorem raw_difference (b : Band) (a : ℕ) (g k : ℚ) :
    raw b a g - raw b a k = (g-k)*(linear b a - quadratic b a*(g+k)) := by
  unfold raw linear quadratic
  ring

private theorem fold_bound {r : ℚ} (hr : 0 ≤ r) (l : List ℚ) (h : ∀ z∈l,z ≤ r) :
    l.foldr max 0 ≤ r := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    exact max_le (h _ (List.mem_cons_self ..)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- Three scalar inequalities at the discrete maximum bound all 80 rates. -/
theorem height_from_critical (b : Band) (a k h : ℕ)
    (pk : 0 < k) (_kl : k ≤ 80)
    (left : k=1 ∨ 0 ≤ linear b a - quadratic b a*(2*(k:ℚ)-1))
    (right : k=80 ∨ linear b a - quadratic b a*(2*(k:ℚ)+1) ≤ 0)
    (top : max 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ)) * b.curveUnit k ≤ h) :
    heightBound b a ≤ h := by
  have qa : 0 ≤ quadratic b a := by
    unfold quadratic ratio slope
    have l := b.lambda_nonneg
    positivity
  have rawTop : raw b a k ≤ h := by
    have q := mul_le_mul_of_nonneg_right
      (le_max_right 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ))) (unit_nonneg b pk)
    rw [unit_eq] at q
    apply le_trans _ (q.trans (by simpa only [unit_eq] using top))
    unfold raw ratio
    rw [div_mul_eq_mul_div]
  have point (g : ℕ) (pg : 0 < g) (hg : g ≤ 80) : raw b a g ≤ raw b a k := by
    have nd : raw b a g - raw b a k ≤ 0 := by
      rw [raw_difference]
      rcases lt_trichotomy g k with gl | eq | gr
      · have glq : (g:ℚ) ≤ (k:ℚ)-1 := by
          have gnext : g+1 ≤ k := gl
          have gn : (g:ℚ)+1 ≤ k := by exact_mod_cast gnext
          linarith
        have before := left.resolve_left (by omega)
        refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
        have m := mul_le_mul_of_nonneg_left (show (g:ℚ)+k ≤ 2*(k:ℚ)-1 by linarith) qa
        linarith only [m, before]
      · rw [eq, sub_self, zero_mul]
      · have grq : (k:ℚ)+1 ≤ (g:ℚ) := by exact_mod_cast (show k+1 ≤ g from gr)
        have after := right.resolve_left (by omega)
        refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
        have m := mul_le_mul_of_nonneg_left (show 2*(k:ℚ)+1 ≤ (g:ℚ)+k by linarith) qa
        linarith only [m, after]
    linarith only [nd]
  unfold heightBound
  refine fold_bound (Nat.cast_nonneg _) _ ?_
  intro g mem
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  have ip : 0 < i+1 := Nat.succ_pos _
  have il : i+1 ≤ 80 := List.mem_range.mp hi
  have nonneg := unit_nonneg b ip
  change max 0 (1-(a:ℚ)*(i+1:ℕ)/((p+1:ℕ):ℚ)) * b.curveUnit (i+1) ≤ h
  rw [max_mul_of_nonneg _ _ nonneg, zero_mul]
  apply max_le (Nat.cast_nonneg _)
  have cmp := (point _ ip il).trans rawTop
  unfold raw ratio at cmp
  rw [div_mul_eq_mul_div] at cmp
  simpa only [unit_eq] using cmp


def CriticalHeight (b : Band) (a k h : ℕ) : Prop :=
  0 < k ∧ k ≤ 80 ∧
    (k = 1 ∨ 0 ≤ linear b a - quadratic b a * (2*(k:ℚ)-1)) ∧
    (k = 80 ∨ linear b a - quadratic b a * (2*(k:ℚ)+1) ≤ 0) ∧
    max 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ)) * b.curveUnit k ≤ h

instance (b : Band) (a k h : ℕ) : Decidable (CriticalHeight b a k h) := by
  unfold CriticalHeight
  infer_instance

def CriticalTable (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ) : Prop :=
  ∀ i : Fin s.count, CriticalHeight b (x.degreeRate i) (ks.getD i 0) (x.heightRate i)

instance (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ) :
    Decidable (CriticalTable b x s ks) := by
  unfold CriticalTable
  infer_instance

theorem height_from_table (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ)
    (h : CriticalTable b x s ks) (i : Fin s.count) :
    heightBound b (x.degreeRate i) ≤ (x.heightRate i : ℚ) := by
  obtain ⟨lo, hi, left, right, top⟩ := h i
  exact height_from_critical _ _ _ _ lo hi left right top

end
end Lower6960.EarlyJoinMain.Pricing
end Z6969Source0690

namespace Lower6960.EarlyJoinMain
noncomputable section
open K1 (p)
open P1_7_4 (dotQ)

/-- First two conjuncts of `Pricing.Valid.rates`, decided once for all stages
(the shared `seedLimit` is then evaluated a single time). -/
def RatesAB (x : Pricing) (s : Plan) : Prop :=
  ∀ i : Fin s.count, ((p+1 : ℕ) : ℚ)/81 ≤ (x.degreeRate i.val : ℚ) ∧
      min s.seedLimit (dotQ (s.cutWeight 0 i.val) (s.history i.val)) ≤ (x.degreeRate i.val : ℚ)

instance (x : Pricing) (s : Plan) : Decidable (RatesAB x s) := by unfold RatesAB; infer_instance

end

end Lower6960.EarlyJoinMain

end Merged_CP_EarlyJoinFast

-- merge9 module CP_EarlyJoinRanks
section Merged_CP_EarlyJoinRanks

set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinRanks
open Research6969.TransitionBanks
theorem rank1 (u : ℕ) : P3_7_1.BankOK (bank1 u) := by
  let q := bank1 u
  refine ⟨?_,?_,by change 144 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*32≤104; decide)
      (by change 104+32≤144+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (104-2*32) 32=6*35837181952 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 35837181952
    omega
  · change P1_7_1.groupedPoleMoment 144 32≤12729182
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank2 (u : ℕ) : P3_7_1.BankOK (bank2 u) := by
  let q := bank2 u
  refine ⟨?_,?_,by change 147 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*32≤106; decide)
      (by change 106+32≤147+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (106-2*32) 32=6*37385666560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 37385666560
    omega
  · change P1_7_1.groupedPoleMoment 147 32≤13594640
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank3 (u : ℕ) : P3_7_1.BankOK (bank3 u) := by
  let q := bank3 u
  refine ⟨?_,?_,by change 148 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*33≤107; decide)
      (by change 107+33≤148+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (107-2*33) 33=6*39047397376 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 39047397376
    omega
  · change P1_7_1.groupedPoleMoment 148 33≤14217978
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank4 (u : ℕ) : P3_7_1.BankOK (bank4 u) := by
  let q := bank4 u
  refine ⟨?_,?_,by change 150 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*33≤108; decide)
      (by change 108+33≤150+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (108-2*33) 33=6*39862927360 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 39862927360
    omega
  · change P1_7_1.groupedPoleMoment 150 33≤14840297
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank5 (u : ℕ) : P3_7_1.BankOK (bank5 u) := by
  let q := bank5 u
  refine ⟨?_,?_,by change 151 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*33≤109; decide)
      (by change 109+33≤151+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (109-2*33) 33=6*40687370240 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 40687370240
    omega
  · change P1_7_1.groupedPoleMoment 151 33≤15158299
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank6 (u : ℕ) : P3_7_1.BankOK (bank6 u) := by
  let q := bank6 u
  refine ⟨?_,?_,by change 154 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*34≤111; decide)
      (by change 111+34≤154+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (111-2*34) 34=6*43306188800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 43306188800
    omega
  · change P1_7_1.groupedPoleMoment 154 34≤16508386
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank8 (u : ℕ) : P3_7_1.BankOK (bank8 u) := by
  let q := bank8 u
  refine ⟨?_,?_,by change 158 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*35≤114; decide)
      (by change 114+35≤158+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (114-2*35) 35=6*46942126080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 46942126080
    omega
  · change P1_7_1.groupedPoleMoment 158 35≤18313194
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank9 (u : ℕ) : P3_7_1.BankOK (bank9 u) := by
  let q := bank9 u
  refine ⟨?_,?_,by change 162 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*36≤117; decide)
      (by change 117+36≤162+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (117-2*36) 36=6*50775982080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 50775982080
    omega
  · change P1_7_1.groupedPoleMoment 162 36≤20261980
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank10 (u : ℕ) : P3_7_1.BankOK (bank10 u) := by
  let q := bank10 u
  refine ⟨?_,?_,by change 165 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*36≤119; decide)
      (by change 119+36≤165+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (119-2*36) 36=6*52725547008 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 52725547008
    omega
  · change P1_7_1.groupedPoleMoment 165 36≤21484793
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank11 (u : ℕ) : P3_7_1.BankOK (bank11 u) := by
  let q := bank11 u
  refine ⟨?_,?_,by change 165 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*37≤119; decide)
      (by change 119+37≤165+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (119-2*37) 37=6*53801910272 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 53801910272
    omega
  · change P1_7_1.groupedPoleMoment 165 37≤21934618
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank12 (u : ℕ) : P3_7_1.BankOK (bank12 u) := by
  let q := bank12 u
  refine ⟨?_,?_,by change 166 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*37≤120; decide)
      (by change 120+37≤166+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (120-2*37) 37=6*54812999680 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 54812999680
    omega
  · change P1_7_1.groupedPoleMoment 166 37≤22362213
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank13 (u : ℕ) : P3_7_1.BankOK (bank13 u) := by
  let q := bank13 u
  refine ⟨?_,?_,by change 168 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*37≤121; decide)
      (by change 121+37≤168+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (121-2*37) 37=6*55834050560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 55834050560
    omega
  · change P1_7_1.groupedPoleMoment 168 37≤23234370
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank14 (u : ℕ) : P3_7_1.BankOK (bank14 u) := by
  let q := bank14 u
  refine ⟨?_,?_,by change 172 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*38≤124; decide)
      (by change 124+38≤172+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (124-2*38) 38=6*60131901440 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 60131901440
    omega
  · change P1_7_1.groupedPoleMoment 172 38≤25559185
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank16 (u : ℕ) : P3_7_1.BankOK (bank16 u) := by
  let q := bank16 u
  refine ⟨?_,?_,by change 175 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*39≤126; decide)
      (by change 126+39≤175+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (126-2*39) 39=6*63517491200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 63517491200
    omega
  · change P1_7_1.groupedPoleMoment 175 39≤27547813
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank17 (u : ℕ) : P3_7_1.BankOK (bank17 u) := by
  let q := bank17 u
  refine ⟨?_,?_,by change 176 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*39≤127; decide)
      (by change 127+39≤176+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (127-2*39) 39=6*64644710400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 64644710400
    omega
  · change P1_7_1.groupedPoleMoment 176 39≤28054113
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank18 (u : ℕ) : P3_7_1.BankOK (bank18 u) := by
  let q := bank18 u
  refine ⟨?_,?_,by change 180 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*40≤130; decide)
      (by change 130+40≤180+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (130-2*40) 40=6*69377720320 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 69377720320
    omega
  · change P1_7_1.groupedPoleMoment 180 40≤30727249
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank19 (u : ℕ) : P3_7_1.BankOK (bank19 u) := by
  let q := bank19 u
  refine ⟨?_,?_,by change 184 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*41≤133; decide)
      (by change 133+41≤184+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (133-2*41) 41=6*74336174080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 74336174080
    omega
  · change P1_7_1.groupedPoleMoment 184 41≤33586892
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank20 (u : ℕ) : P3_7_1.BankOK (bank20 u) := by
  let q := bank20 u
  refine ⟨?_,?_,by change 186 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*41≤134; decide)
      (by change 134+41≤186+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (134-2*41) 41=6*75585814528 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 75585814528
    omega
  · change P1_7_1.groupedPoleMoment 186 41≤34768135
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank21 (u : ℕ) : P3_7_1.BankOK (bank21 u) := by
  let q := bank21 u
  refine ⟨?_,?_,by change 187 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*41≤135; decide)
      (by change 135+41≤187+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (135-2*41) 41=6*76846465024 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 76846465024
    omega
  · change P1_7_1.groupedPoleMoment 187 41≤35369225
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank22 (u : ℕ) : P3_7_1.BankOK (bank22 u) := by
  let q := bank22 u
  refine ⟨?_,?_,by change 187 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*42≤135; decide)
      (by change 135+42≤187+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (135-2*42) 42=6*78229012480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 78229012480
    omega
  · change P1_7_1.groupedPoleMoment 187 42≤36021740
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank23 (u : ℕ) : P3_7_1.BankOK (bank23 u) := by
  let q := bank23 u
  refine ⟨?_,?_,by change 190 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*42≤137; decide)
      (by change 137+42≤190+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (137-2*42) 42=6*80832888832 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 80832888832
    omega
  · change P1_7_1.groupedPoleMoment 190 42≤37902732
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank24 (u : ℕ) : P3_7_1.BankOK (bank24 u) := by
  let q := bank24 u
  refine ⟨?_,?_,by change 194 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*43≤140; decide)
      (by change 140+43≤194+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (140-2*43) 43=6*86317203456 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 86317203456
    omega
  · change P1_7_1.groupedPoleMoment 194 43≤41244492
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank25 (u : ℕ) : P3_7_1.BankOK (bank25 u) := by
  let q := bank25 u
  refine ⟨?_,?_,by change 198 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*44≤143; decide)
      (by change 143+44≤198+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (143-2*44) 44=6*92044001280 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 92044001280
    omega
  · change P1_7_1.groupedPoleMoment 198 44≤44802338
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank26 (u : ℕ) : P3_7_1.BankOK (bank26 u) := by
  let q := bank26 u
  refine ⟨?_,?_,by change 201 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*44≤145; decide)
      (by change 145+44≤201+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (145-2*44) 44=6*94934138880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 94934138880
    omega
  · change P1_7_1.groupedPoleMoment 201 44≤47009993
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank28 (u : ℕ) : P3_7_1.BankOK (bank28 u) := by
  let q := bank28 u
  refine ⟨?_,?_,by change 205 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*46≤148; decide)
      (by change 148+46≤205+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (148-2*46) 46=6*102693601280 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 102693601280
    omega
  · change P1_7_1.groupedPoleMoment 205 46≤51790020
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank29 (u : ℕ) : P3_7_1.BankOK (bank29 u) := by
  let q := bank29 u
  refine ⟨?_,?_,by change 208 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*46≤150; decide)
      (by change 150+46≤208+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (150-2*46) 46=6*105810755584 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 105810755584
    omega
  · change P1_7_1.groupedPoleMoment 208 46≤54254747
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank30 (u : ℕ) : P3_7_1.BankOK (bank30 u) := by
  let q := bank30 u
  refine ⟨?_,?_,by change 209 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*47≤151; decide)
      (by change 151+47≤209+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (151-2*47) 47=6*109114818560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 109114818560
    omega
  · change P1_7_1.groupedPoleMoment 209 47≤56002200
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank31 (u : ℕ) : P3_7_1.BankOK (bank31 u) := by
  let q := bank31 u
  refine ⟨?_,?_,by change 212 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*47≤153; decide)
      (by change 153+47≤212+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (153-2*47) 47=6*112361209856 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 112361209856
    omega
  · change P1_7_1.groupedPoleMoment 212 47≤58616088
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank32 (u : ℕ) : P3_7_1.BankOK (bank32 u) := by
  let q := bank32 u
  refine ⟨?_,?_,by change 215 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*47≤155; decide)
      (by change 155+47≤215+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (155-2*47) 47=6*115657932800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 115657932800
    omega
  · change P1_7_1.groupedPoleMoment 215 47≤61311840
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank33 (u : ℕ) : P3_7_1.BankOK (bank33 u) := by
  let q := bank33 u
  refine ⟨?_,?_,by change 216 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*48≤156; decide)
      (by change 156+48≤216+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (156-2*48) 48=6*119176429568 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 119176429568
    omega
  · change P1_7_1.groupedPoleMoment 216 48≤63235028
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank34 (u : ℕ) : P3_7_1.BankOK (bank34 u) := by
  let q := bank34 u
  refine ⟨?_,?_,by change 220 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*49≤159; decide)
      (by change 159+49≤220+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (159-2*49) 49=6*126261657600 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 126261657600
    omega
  · change P1_7_1.groupedPoleMoment 220 49≤68121522
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank35 (u : ℕ) : P3_7_1.BankOK (bank35 u) := by
  let q := bank35 u
  refine ⟨?_,?_,by change 226 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*50≤163; decide)
      (by change 163+50≤226+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (163-2*50) 50=6*135467106304 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 135467106304
    omega
  · change P1_7_1.groupedPoleMoment 226 50≤75401397
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank36 (u : ℕ) : P3_7_1.BankOK (bank36 u) := by
  let q := bank36 u
  refine ⟨?_,?_,by change 227 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*50≤164; decide)
      (by change 164+50≤227+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (164-2*50) 50=6*137325445120 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 137325445120
    omega
  · change P1_7_1.groupedPoleMoment 227 50≤76474675
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank37 (u : ℕ) : P3_7_1.BankOK (bank37 u) := by
  let q := bank37 u
  refine ⟨?_,?_,by change 227 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*51≤164; decide)
      (by change 164+51≤227+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (164-2*51) 51=6*139361517568 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 139361517568
    omega
  · change P1_7_1.groupedPoleMoment 227 51≤77637159
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank38 (u : ℕ) : P3_7_1.BankOK (bank38 u) := by
  let q := bank38 u
  refine ⟨?_,?_,by change 230 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*51≤166; decide)
      (by change 166+51≤230+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (166-2*51) 51=6*143178334208 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 143178334208
    omega
  · change P1_7_1.groupedPoleMoment 230 51≤80971087
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank39 (u : ℕ) : P3_7_1.BankOK (bank39 u) := by
  let q := bank39 u
  refine ⟨?_,?_,by change 233 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*52≤168; decide)
      (by change 168+52≤233+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (168-2*52) 52=6*149189820416 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 149189820416
    omega
  · change P1_7_1.groupedPoleMoment 233 52≤85660533
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank40 (u : ℕ) : P3_7_1.BankOK (bank40 u) := by
  let q := bank40 u
  refine ⟨?_,?_,by change 237 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*53≤171; decide)
      (by change 171+53≤237+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (171-2*53) 53=6*157407510528 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 157407510528
    omega
  · change P1_7_1.groupedPoleMoment 237 53≤91783289
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank41 (u : ℕ) : P3_7_1.BankOK (bank41 u) := by
  let q := bank41 u
  refine ⟨?_,?_,by change 241 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*53≤174; decide)
      (by change 174+53≤241+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (174-2*53) 53=6*163628974080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 163628974080
    omega
  · change P1_7_1.groupedPoleMoment 241 53≤96837455
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank42 (u : ℕ) : P3_7_1.BankOK (bank42 u) := by
  let q := bank42 u
  refine ⟨?_,?_,by change 241 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*54≤174; decide)
      (by change 174+54≤241+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (174-2*54) 54=6*165921423360 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 165921423360
    omega
  · change P1_7_1.groupedPoleMoment 241 54≤98228328
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank43 (u : ℕ) : P3_7_1.BankOK (bank43 u) := by
  let q := bank43 u
  refine ⟨?_,?_,by change 244 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*54≤176; decide)
      (by change 176+54≤244+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (176-2*54) 54=6*170203545600 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 170203545600
    omega
  · change P1_7_1.groupedPoleMoment 244 54≤102199273
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank44 (u : ℕ) : P3_7_1.BankOK (bank44 u) := by
  let q := bank44 u
  refine ⟨?_,?_,by change 247 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*55≤178; decide)
      (by change 178+55≤247+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (178-2*55) 55=6*176946151424 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 176946151424
    omega
  · change P1_7_1.groupedPoleMoment 247 55≤107778015
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank45 (u : ℕ) : P3_7_1.BankOK (bank45 u) := by
  let q := bank45 u
  refine ⟨?_,?_,by change 254 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*57≤183; decide)
      (by change 183+57≤254+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (183-2*57) 57=6*193292926976 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 193292926976
    omega
  · change P1_7_1.groupedPoleMoment 254 57≤121131076
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank46 (u : ℕ) : P3_7_1.BankOK (bank46 u) := by
  let q := bank46 u
  refine ⟨?_,?_,by change 262 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*58≤189; decide)
      (by change 189+58≤262+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (189-2*58) 58=6*210421678080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 210421678080
    omega
  · change P1_7_1.groupedPoleMoment 262 58≤135575420
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank47 (u : ℕ) : P3_7_1.BankOK (bank47 u) := by
  let q := bank47 u
  refine ⟨?_,?_,by change 263 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*59≤190; decide)
      (by change 190+59≤263+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (190-2*59) 59=6*215642275840 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 215642275840
    omega
  · change P1_7_1.groupedPoleMoment 263 59≤139044661
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank48 (u : ℕ) : P3_7_1.BankOK (bank48 u) := by
  let q := bank48 u
  refine ⟨?_,?_,by change 266 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*59≤192; decide)
      (by change 192+59≤266+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (192-2*59) 59=6*220738355200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 220738355200
    omega
  · change P1_7_1.groupedPoleMoment 266 59≤144192301
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank49 (u : ℕ) : P3_7_1.BankOK (bank49 u) := by
  let q := bank49 u
  refine ⟨?_,?_,by change 268 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*59≤193; decide)
      (by change 193+59≤268+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (193-2*59) 59=6*223309987840 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 223309987840
    omega
  · change P1_7_1.groupedPoleMoment 268 59≤147695211
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank50 (u : ℕ) : P3_7_1.BankOK (bank50 u) := by
  let q := bank50 u
  refine ⟨?_,?_,by change 268 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*60≤193; decide)
      (by change 193+60≤268+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (193-2*60) 60=6*226125676544 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 226125676544
    omega
  · change P1_7_1.groupedPoleMoment 268 60≤149605064
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank51 (u : ℕ) : P3_7_1.BankOK (bank51 u) := by
  let q := bank51 u
  refine ⟨?_,?_,by change 269 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*59≤194; decide)
      (by change 194+59≤269+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (194-2*59) 59=6*225897349120 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 225897349120
    omega
  · change P1_7_1.groupedPoleMoment 269 59≤149468191
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank52 (u : ℕ) : P3_7_1.BankOK (bank52 u) := by
  let q := bank52 u
  refine ⟨?_,?_,by change 283 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*63≤204; decide)
      (by change 204+63≤283+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (204-2*63) 63=6*265373614080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 265373614080
    omega
  · change P1_7_1.groupedPoleMoment 283 63≤184912224
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank53 (u : ℕ) : P3_7_1.BankOK (bank53 u) := by
  let q := bank53 u
  refine ⟨?_,?_,by change 284 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*64≤205; decide)
      (by change 205+64≤284+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (205-2*64) 64=6*271454044160 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 271454044160
    omega
  · change P1_7_1.groupedPoleMoment 284 64≤189280842
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank54 (u : ℕ) : P3_7_1.BankOK (bank54 u) := by
  let q := bank54 u
  refine ⟨?_,?_,by change 294 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*65≤212; decide)
      (by change 212+65≤294+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (212-2*65) 65=6*295979712512 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 295979712512
    omega
  · change P1_7_1.groupedPoleMoment 294 65≤214017359
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank55 (u : ℕ) : P3_7_1.BankOK (bank55 u) := by
  let q := bank55 u
  refine ⟨?_,?_,by change 298 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*67≤215; decide)
      (by change 215+67≤298+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (215-2*67) 67=6*312397004800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 312397004800
    omega
  · change P1_7_1.groupedPoleMoment 298 67≤228740750
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank56 (u : ℕ) : P3_7_1.BankOK (bank56 u) := by
  let q := bank56 u
  refine ⟨?_,?_,by change 308 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*69≤222; decide)
      (by change 222+69≤308+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (222-2*69) 69=6*343008870400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 343008870400
    omega
  · change P1_7_1.groupedPoleMoment 308 69≤260075583
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank57 (u : ℕ) : P3_7_1.BankOK (bank57 u) := by
  let q := bank57 u
  refine ⟨?_,?_,by change 311 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*70≤224; decide)
      (by change 224+70≤311+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (224-2*70) 70=6*353725317120 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 353725317120
    omega
  · change P1_7_1.groupedPoleMoment 311 70≤271261163
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank58 (u : ℕ) : P3_7_1.BankOK (bank58 u) := by
  let q := bank58 u
  refine ⟨?_,?_,by change 312 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*70≤225; decide)
      (by change 225+70≤312+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (225-2*70) 70=6*357261639680 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 357261639680
    omega
  · change P1_7_1.groupedPoleMoment 312 70≤274069426
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank59 (u : ℕ) : P3_7_1.BankOK (bank59 u) := by
  let q := bank59 u
  refine ⟨?_,?_,by change 314 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*68≤225; decide)
      (by change 225+68≤314+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (225-2*68) 68=6*349597597696 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 349597597696
    omega
  · change P1_7_1.groupedPoleMoment 314 68≤273591980
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank60 (u : ℕ) : P3_7_1.BankOK (bank60 u) := by
  let q := bank60 u
  refine ⟨?_,?_,by change 314 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*69≤225; decide)
      (by change 225+69≤314+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (225-2*69) 69=6*353440890880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 353440890880
    omega
  · change P1_7_1.groupedPoleMoment 314 69≤276676118
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank61 (u : ℕ) : P3_7_1.BankOK (bank61 u) := by
  let q := bank61 u
  refine ⟨?_,?_,by change 315 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*71≤227; decide)
      (by change 227+71≤315+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (227-2*71) 71=6*368270376960 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 368270376960
    omega
  · change P1_7_1.groupedPoleMoment 315 71≤285699863
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank62 (u : ℕ) : P3_7_1.BankOK (bank62 u) := by
  let q := bank62 u
  refine ⟨?_,?_,by change 328 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*74≤237; decide)
      (by change 237+74≤328+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (237-2*74) 74=6*418217984000 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 418217984000
    omega
  · change P1_7_1.groupedPoleMoment 328 74≤335760609
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank63 (u : ℕ) : P3_7_1.BankOK (bank63 u) := by
  let q := bank63 u
  refine ⟨?_,?_,by change 332 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*74≤239; decide)
      (by change 239+74≤332+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (239-2*74) 74=6*426141286400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 426141286400
    omega
  · change P1_7_1.groupedPoleMoment 332 74≤349077659
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank64 (u : ℕ) : P3_7_1.BankOK (bank64 u) := by
  let q := bank64 u
  refine ⟨?_,?_,by change 337 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*74≤243; decide)
      (by change 243+74≤337+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (243-2*74) 74=6*442223820800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 442223820800
    omega
  · change P1_7_1.groupedPoleMoment 337 74≤366224034
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank65 (u : ℕ) : P3_7_1.BankOK (bank65 u) := by
  let q := bank65 u
  refine ⟨?_,?_,by change 350 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*78≤252; decide)
      (by change 252+78≤350+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (252-2*78) 78=6*498909577216 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 498909577216
    omega
  · change P1_7_1.groupedPoleMoment 350 78≤430562752
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank66 (u : ℕ) : P3_7_1.BankOK (bank66 u) := by
  let q := bank66 u
  refine ⟨?_,?_,by change 355 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*79≤256; decide)
      (by change 256+79≤355+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (256-2*79) 79=6*521718988800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 521718988800
    omega
  · change P1_7_1.groupedPoleMoment 355 79≤455042366
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank67 (u : ℕ) : P3_7_1.BankOK (bank67 u) := by
  let q := bank67 u
  refine ⟨?_,?_,by change 355 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*80≤256; decide)
      (by change 256+80≤355+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (256-2*80) 80=6*526651490304 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 526651490304
    omega
  · change P1_7_1.groupedPoleMoment 355 80≤459454565
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank68 (u : ℕ) : P3_7_1.BankOK (bank68 u) := by
  let q := bank68 u
  refine ⟨?_,?_,by change 359 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*80≤259; decide)
      (by change 259+80≤359+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (259-2*80) 80=6*540538306560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 540538306560
    omega
  · change P1_7_1.groupedPoleMoment 359 80≤476279615
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank69 (u : ℕ) : P3_7_1.BankOK (bank69 u) := by
  let q := bank69 u
  refine ⟨?_,?_,by change 360 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*82≤260; decide)
      (by change 260+82≤360+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (260-2*82) 82=6*555371724800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 555371724800
    omega
  · change P1_7_1.groupedPoleMoment 360 82≤489737381
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank70 (u : ℕ) : P3_7_1.BankOK (bank70 u) := by
  let q := bank70 u
  refine ⟨?_,?_,by change 361 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*79≤260; decide)
      (by change 260+79≤361+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (260-2*79) 79=6*540090040320 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 540090040320
    omega
  · change P1_7_1.groupedPoleMoment 361 79≤480182166
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank71 (u : ℕ) : P3_7_1.BankOK (bank71 u) := by
  let q := bank71 u
  refine ⟨?_,?_,by change 363 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*82≤262; decide)
      (by change 262+82≤363+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (262-2*82) 82=6*564966981632 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 564966981632
    omega
  · change P1_7_1.groupedPoleMoment 363 82≤502963348
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank72 (u : ℕ) : P3_7_1.BankOK (bank72 u) := by
  let q := bank72 u
  refine ⟨?_,?_,by change 369 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*83≤266; decide)
      (by change 266+83≤369+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (266-2*83) 83=6*589745881088 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 589745881088
    omega
  · change P1_7_1.groupedPoleMoment 369 83≤535097333
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank73 (u : ℕ) : P3_7_1.BankOK (bank73 u) := by
  let q := bank73 u
  refine ⟨?_,?_,by change 373 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*83≤269; decide)
      (by change 269+83≤373+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (269-2*83) 83=6*604708536320 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 604708536320
    omega
  · change P1_7_1.groupedPoleMoment 373 83≤553942033
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank74 (u : ℕ) : P3_7_1.BankOK (bank74 u) := by
  let q := bank74 u
  refine ⟨?_,?_,by change 373 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*84≤269; decide)
      (by change 269+84≤373+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (269-2*84) 84=6*610154577920 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 610154577920
    omega
  · change P1_7_1.groupedPoleMoment 373 84≤559058208
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank75 (u : ℕ) : P3_7_1.BankOK (bank75 u) := by
  let q := bank75 u
  refine ⟨?_,?_,by change 377 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*84≤272; decide)
      (by change 272+84≤377+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (272-2*84) 84=6*625462476800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 625462476800
    omega
  · change P1_7_1.groupedPoleMoment 377 84≤578534598
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank76 (u : ℕ) : P3_7_1.BankOK (bank76 u) := by
  let q := bank76 u
  refine ⟨?_,?_,by change 377 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*85≤272; decide)
      (by change 272+85≤377+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (272-2*85) 85=6*631028580352 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 631028580352
    omega
  · change P1_7_1.groupedPoleMoment 377 85≤583814440
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank77 (u : ℕ) : P3_7_1.BankOK (bank77 u) := by
  let q := bank77 u
  refine ⟨?_,?_,by change 382 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*83≤275; decide)
      (by change 275+83≤382+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (275-2*83) 83=6*635228389376 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 635228389376
    omega
  · change P1_7_1.groupedPoleMoment 382 83≤597984703
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank78 (u : ℕ) : P3_7_1.BankOK (bank78 u) := by
  let q := bank78 u
  refine ⟨?_,?_,by change 383 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*83≤275; decide)
      (by change 275+83≤383+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (275-2*83) 83=6*635228389376 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 635228389376
    omega
  · change P1_7_1.groupedPoleMoment 383 83≤603020643
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank79 (u : ℕ) : P3_7_1.BankOK (bank79 u) := by
  let q := bank79 u
  refine ⟨?_,?_,by change 383 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*84≤275; decide)
      (by change 275+84≤383+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (275-2*84) 84=6*640970915840 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 640970915840
    omega
  · change P1_7_1.groupedPoleMoment 383 84≤608607683
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank80 (u : ℕ) : P3_7_1.BankOK (bank80 u) := by
  let q := bank80 u
  refine ⟨?_,?_,by change 383 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*87≤275; decide)
      (by change 275+87≤383+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (275-2*87) 87=6*658033868800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 658033868800
    omega
  · change P1_7_1.groupedPoleMoment 383 87≤625236061
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank81 (u : ℕ) : P3_7_1.BankOK (bank81 u) := by
  let q := bank81 u
  refine ⟨?_,?_,by change 383 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*83≤276; decide)
      (by change 276+83≤383+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (276-2*83) 83=6*640392101888 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 640392101888
    omega
  · change P1_7_1.groupedPoleMoment 383 83≤603020643
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank82 (u : ℕ) : P3_7_1.BankOK (bank82 u) := by
  let q := bank82 u
  refine ⟨?_,?_,by change 384 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*86≤277; decide)
      (by change 277+86≤384+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (277-2*86) 86=6*663023779840 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 663023779840
    omega
  · change P1_7_1.groupedPoleMoment 384 86≤624925184
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank83 (u : ℕ) : P3_7_1.BankOK (bank83 u) := by
  let q := bank83 u
  refine ⟨?_,?_,by change 390 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*87≤281; decide)
      (by change 281+87≤390+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (281-2*87) 87=6*690560696320 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 690560696320
    omega
  · change P1_7_1.groupedPoleMoment 390 87≤662678389
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank84 (u : ℕ) : P3_7_1.BankOK (bank84 u) := by
  let q := bank84 u
  refine ⟨?_,?_,by change 391 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*87≤282; decide)
      (by change 282+87≤391+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (282-2*87) 87=6*696062574592 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 696062574592
    omega
  · change P1_7_1.groupedPoleMoment 391 87≤668148909
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank85 (u : ℕ) : P3_7_1.BankOK (bank85 u) := by
  let q := bank85 u
  refine ⟨?_,?_,by change 395 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*89≤285; decide)
      (by change 285+89≤395+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (285-2*89) 89=6*724956610560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 724956610560
    omega
  · change P1_7_1.groupedPoleMoment 395 89≤702503867
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank86 (u : ℕ) : P3_7_1.BankOK (bank86 u) := by
  let q := bank86 u
  refine ⟨?_,?_,by change 398 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*89≤287; decide)
      (by change 287+89≤398+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (287-2*89) 89=6*736375603200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 736375603200
    omega
  · change P1_7_1.groupedPoleMoment 398 89≤719781707
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank87 (u : ℕ) : P3_7_1.BankOK (bank87 u) := by
  let q := bank87 u
  refine ⟨?_,?_,by change 398 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*90≤287; decide)
      (by change 287+90≤398+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (287-2*90) 90=6*742561677312 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 742561677312
    omega
  · change P1_7_1.groupedPoleMoment 398 90≤725984075
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank88 (u : ℕ) : P3_7_1.BankOK (bank88 u) := by
  let q := bank88 u
  refine ⟨?_,?_,by change 409 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*92≤295; decide)
      (by change 295+92≤409+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (295-2*92) 92=6*802732113920 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 802732113920
    omega
  · change P1_7_1.groupedPoleMoment 409 92≤805907535
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank89 (u : ℕ) : P3_7_1.BankOK (bank89 u) := by
  let q := bank89 u
  refine ⟨?_,?_,by change 411 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*92≤296; decide)
      (by change 296+92≤411+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (296-2*92) 92=6*808826961920 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 808826961920
    omega
  · change P1_7_1.groupedPoleMoment 411 92≤818632570
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank90 (u : ℕ) : P3_7_1.BankOK (bank90 u) := by
  let q := bank90 u
  refine ⟨?_,?_,by change 416 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*94≤300; decide)
      (by change 300+94≤416+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (300-2*94) 94=6*846999060480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 846999060480
    omega
  · change P1_7_1.groupedPoleMoment 416 94≤865230227
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank91 (u : ℕ) : P3_7_1.BankOK (bank91 u) := by
  let q := bank91 u
  refine ⟨?_,?_,by change 419 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*95≤302; decide)
      (by change 302+95≤419+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (302-2*95) 95=6*866513846272 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 866513846272
    omega
  · change P1_7_1.groupedPoleMoment 419 95≤892659430
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank92 (u : ℕ) : P3_7_1.BankOK (bank92 u) := by
  let q := bank92 u
  refine ⟨?_,?_,by change 430 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*95≤310; decide)
      (by change 310+95≤430+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (310-2*95) 95=6*918657433600 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 918657433600
    omega
  · change P1_7_1.groupedPoleMoment 430 95≤970134630
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank93 (u : ℕ) : P3_7_1.BankOK (bank93 u) := by
  let q := bank93 u
  refine ⟨?_,?_,by change 433 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*97≤313; decide)
      (by change 313+97≤433+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (313-2*97) 97=6*953437126656 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 953437126656
    omega
  · change P1_7_1.groupedPoleMoment 433 97≤1008070710
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank94 (u : ℕ) : P3_7_1.BankOK (bank94 u) := by
  let q := bank94 u
  refine ⟨?_,?_,by change 434 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*97≤313; decide)
      (by change 313+97≤434+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (313-2*97) 97=6*953437126656 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 953437126656
    omega
  · change P1_7_1.groupedPoleMoment 434 97≤1015567563
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank95 (u : ℕ) : P3_7_1.BankOK (bank95 u) := by
  let q := bank95 u
  refine ⟨?_,?_,by change 434 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*98≤313; decide)
      (by change 313+98≤434+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (313-2*98) 98=6*960795770880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 960795770880
    omega
  · change P1_7_1.groupedPoleMoment 434 98≤1023606650
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank96 (u : ℕ) : P3_7_1.BankOK (bank96 u) := by
  let q := bank96 u
  refine ⟨?_,?_,by change 435 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*98≤314; decide)
      (by change 314+98≤435+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (314-2*98) 98=6*967673118720 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 967673118720
    omega
  · change P1_7_1.groupedPoleMoment 435 98≤1031203184
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank97 (u : ℕ) : P3_7_1.BankOK (bank97 u) := by
  let q := bank97 u
  refine ⟨?_,?_,by change 438 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*99≤316; decide)
      (by change 316+99≤438+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (316-2*99) 99=6*989003776000 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 989003776000
    omega
  · change P1_7_1.groupedPoleMoment 438 99≤1062483026
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank98 (u : ℕ) : P3_7_1.BankOK (bank98 u) := by
  let q := bank98 u
  refine ⟨?_,?_,by change 442 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*100≤319; decide)
      (by change 319+100≤442+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (319-2*100) 100=6*1017758351360 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1017758351360
    omega
  · change P1_7_1.groupedPoleMoment 442 100≤1102455756
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank99 (u : ℕ) : P3_7_1.BankOK (bank99 u) := by
  let q := bank99 u
  refine ⟨?_,?_,by change 446 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*101≤322; decide)
      (by change 322+101≤446+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (322-2*101) 101=6*1047064739840 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1047064739840
    omega
  · change P1_7_1.groupedPoleMoment 446 101≤1143545315
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank100 (u : ℕ) : P3_7_1.BankOK (bank100 u) := by
  let q := bank100 u
  refine ⟨?_,?_,by change 453 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*98≤325; decide)
      (by change 325+98≤453+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (325-2*98) 98=6*1045036793856 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1045036793856
    omega
  · change P1_7_1.groupedPoleMoment 453 98≤1174588250
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank101 (u : ℕ) : P3_7_1.BankOK (bank101 u) := by
  let q := bank101 u
  refine ⟨?_,?_,by change 453 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*100≤325; decide)
      (by change 325+100≤453+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (325-2*100) 100=6*1061047500800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1061047500800
    omega
  · change P1_7_1.groupedPoleMoment 453 100≤1193036697
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank102 (u : ℕ) : P3_7_1.BankOK (bank102 u) := by
  let q := bank102 u
  refine ⟨?_,?_,by change 453 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*102≤325; decide)
      (by change 325+102≤453+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (325-2*102) 102=6*1076928184320 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1076928184320
    omega
  · change P1_7_1.groupedPoleMoment 453 102≤1211360939
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank103 (u : ℕ) : P3_7_1.BankOK (bank103 u) := by
  let q := bank103 u
  refine ⟨?_,?_,by change 458 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*103≤330; decide)
      (by change 330+103≤458+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (330-2*103) 103=6*1122512142336 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1122512142336
    omega
  · change P1_7_1.groupedPoleMoment 458 103≤1264296353
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank104 (u : ℕ) : P3_7_1.BankOK (bank104 u) := by
  let q := bank104 u
  refine ⟨?_,?_,by change 460 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*104≤332; decide)
      (by change 332+104≤460+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (332-2*104) 104=6*1146054246400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1146054246400
    omega
  · change P1_7_1.groupedPoleMoment 460 104≤1291682639
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank105 (u : ℕ) : P3_7_1.BankOK (bank105 u) := by
  let q := bank105 u
  refine ⟨?_,?_,by change 474 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*107≤342; decide)
      (by change 342+107≤474+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (342-2*107) 107=6*1251092201472 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1251092201472
    omega
  · change P1_7_1.groupedPoleMoment 474 107≤1453763546
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank106 (u : ℕ) : P3_7_1.BankOK (bank106 u) := by
  let q := bank106 u
  refine ⟨?_,?_,by change 477 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*107≤344; decide)
      (by change 344+107≤477+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (344-2*107) 107=6*1267512901632 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1267512901632
    omega
  · change P1_7_1.groupedPoleMoment 477 107≤1483537364
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank108 (u : ℕ) : P3_7_1.BankOK (bank108 u) := by
  let q := bank108 u
  refine ⟨?_,?_,by change 483 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*108≤348; decide)
      (by change 348+108≤483+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (348-2*108) 108=6*1309818224640 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1309818224640
    omega
  · change P1_7_1.groupedPoleMoment 483 108≤1555432583
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank109 (u : ℕ) : P3_7_1.BankOK (bank109 u) := by
  let q := bank109 u
  refine ⟨?_,?_,by change 484 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*109≤349; decide)
      (by change 349+109≤484+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (349-2*109) 109=6*1327400222720 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1327400222720
    omega
  · change P1_7_1.groupedPoleMoment 484 109≤1576951631
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank110 (u : ℕ) : P3_7_1.BankOK (bank110 u) := by
  let q := bank110 u
  refine ⟨?_,?_,by change 491 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*109≤354; decide)
      (by change 354+109≤491+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (354-2*109) 109=6*1370293534720 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1370293534720
    omega
  · change P1_7_1.groupedPoleMoment 491 109≤1651411016
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank111 (u : ℕ) : P3_7_1.BankOK (bank111 u) := by
  let q := bank111 u
  refine ⟨?_,?_,by change 495 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*111≤357; decide)
      (by change 357+111≤495+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (357-2*111) 111=6*1415598571520 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1415598571520
    omega
  · change P1_7_1.groupedPoleMoment 495 111≤1718934918
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank112 (u : ℕ) : P3_7_1.BankOK (bank112 u) := by
  let q := bank112 u
  refine ⟨?_,?_,by change 506 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*113≤365; decide)
      (by change 365+113≤506+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (365-2*113) 113=6*1507599056896 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1507599056896
    omega
  · change P1_7_1.groupedPoleMoment 506 113≤1870272531
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank113 (u : ℕ) : P3_7_1.BankOK (bank113 u) := by
  let q := bank113 u
  refine ⟨?_,?_,by change 506 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*114≤365; decide)
      (by change 365+114≤506+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (365-2*114) 114=6*1517607976960 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1517607976960
    omega
  · change P1_7_1.groupedPoleMoment 506 114≤1883005203
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank114 (u : ℕ) : P3_7_1.BankOK (bank114 u) := by
  let q := bank114 u
  refine ⟨?_,?_,by change 509 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*114≤367; decide)
      (by change 367+114≤509+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (367-2*114) 114=6*1536268697600 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1536268697600
    omega
  · change P1_7_1.groupedPoleMoment 509 114≤1919120263
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank115 (u : ℕ) : P3_7_1.BankOK (bank115 u) := by
  let q := bank115 u
  refine ⟨?_,?_,by change 510 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*115≤368; decide)
      (by change 368+115≤510+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (368-2*115) 115=6*1555815727104 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1555815727104
    omega
  · change P1_7_1.groupedPoleMoment 510 115≤1944295055
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank116 (u : ℕ) : P3_7_1.BankOK (bank116 u) := by
  let q := bank116 u
  refine ⟨?_,?_,by change 524 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*118≤378; decide)
      (by change 378+118≤524+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (378-2*118) 118=6*1684225392640 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1684225392640
    omega
  · change P1_7_1.groupedPoleMoment 524 118≤2163592004
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank118 (u : ℕ) : P3_7_1.BankOK (bank118 u) := by
  let q := bank118 u
  refine ⟨?_,?_,by change 527 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*118≤380; decide)
      (by change 380+118≤527+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (380-2*118) 118=6*1704221474816 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1704221474816
    omega
  · change P1_7_1.groupedPoleMoment 527 118≤2203657519
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank119 (u : ℕ) : P3_7_1.BankOK (bank119 u) := by
  let q := bank119 u
  refine ⟨?_,?_,by change 529 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*120≤382; decide)
      (by change 382+120≤529+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (382-2*120) 120=6*1746249449472 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1746249449472
    omega
  · change P1_7_1.groupedPoleMoment 529 120≤2259708309
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank120 (u : ℕ) : P3_7_1.BankOK (bank120 u) := by
  let q := bank120 u
  refine ⟨?_,?_,by change 532 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*120≤384; decide)
      (by change 384+120≤532+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (384-2*120) 120=6*1766771916800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1766771916800
    omega
  · change P1_7_1.groupedPoleMoment 532 120≤2301165208
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank121 (u : ℕ) : P3_7_1.BankOK (bank121 u) := by
  let q := bank121 u
  refine ⟨?_,?_,by change 535 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*121≤386; decide)
      (by change 386+121≤535+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (386-2*121) 121=6*1798595411968 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1798595411968
    omega
  · change P1_7_1.groupedPoleMoment 535 121≤2358160566
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank122 (u : ℕ) : P3_7_1.BankOK (bank122 u) := by
  let q := bank122 u
  refine ⟨?_,?_,by change 535 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*123≤387; decide)
      (by change 387+123≤535+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (387-2*123) 123=6*1831412432896 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1831412432896
    omega
  · change P1_7_1.groupedPoleMoment 535 123≤2388083183
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank123 (u : ℕ) : P3_7_1.BankOK (bank123 u) := by
  let q := bank123 u
  refine ⟨?_,?_,by change 536 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*120≤387; decide)
      (by change 387+120≤536+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (387-2*120) 120=6*1797793513472 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1797793513472
    omega
  · change P1_7_1.groupedPoleMoment 536 120≤2357242900
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank124 (u : ℕ) : P3_7_1.BankOK (bank124 u) := by
  let q := bank124 u
  refine ⟨?_,?_,by change 537 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*123≤387; decide)
      (by change 387+123≤537+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (387-2*123) 123=6*1831412432896 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1831412432896
    omega
  · change P1_7_1.groupedPoleMoment 537 123≤2416913989
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank125 (u : ℕ) : P3_7_1.BankOK (bank125 u) := by
  let q := bank125 u
  refine ⟨?_,?_,by change 538 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*122≤388; decide)
      (by change 388+122≤538+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (388-2*122) 122=6*1830787219456 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1830787219456
    omega
  · change P1_7_1.groupedPoleMoment 538 122≤2416196542
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank126 (u : ℕ) : P3_7_1.BankOK (bank126 u) := by
  let q := bank126 u
  refine ⟨?_,?_,by change 541 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*122≤390; decide)
      (by change 390+122≤541+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (390-2*122) 122=6*1851971338240 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1851971338240
    omega
  · change P1_7_1.groupedPoleMoment 541 122≤2459779870
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank127 (u : ℕ) : P3_7_1.BankOK (bank127 u) := by
  let q := bank127 u
  refine ⟨?_,?_,by change 542 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*122≤391; decide)
      (by change 391+122≤542+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (391-2*122) 122=6*1862611763200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1862611763200
    omega
  · change P1_7_1.groupedPoleMoment 542 122≤2474425808
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank128 (u : ℕ) : P3_7_1.BankOK (bank128 u) := by
  let q := bank128 u
  refine ⟨?_,?_,by change 542 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*123≤391; decide)
      (by change 391+123≤542+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (391-2*123) 123=6*1874060115968 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1874060115968
    omega
  · change P1_7_1.groupedPoleMoment 542 123≤2490027179
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank129 (u : ℕ) : P3_7_1.BankOK (bank129 u) := by
  let q := bank129 u
  refine ⟨?_,?_,by change 544 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*123≤392; decide)
      (by change 392+123≤544+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (392-2*123) 123=6*1884803301376 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1884803301376
    omega
  · change P1_7_1.groupedPoleMoment 544 123≤2519689529
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank130 (u : ℕ) : P3_7_1.BankOK (bank130 u) := by
  let q := bank130 u
  refine ⟨?_,?_,by change 547 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*124≤395; decide)
      (by change 395+124≤547+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (395-2*124) 124=6*1928921088000 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1928921088000
    omega
  · change P1_7_1.groupedPoleMoment 547 124≤2580674858
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank131 (u : ℕ) : P3_7_1.BankOK (bank131 u) := by
  let q := bank131 u
  refine ⟨?_,?_,by change 550 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*124≤397; decide)
      (by change 397+124≤550+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (397-2*124) 124=6*1950842880000 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1950842880000
    omega
  · change P1_7_1.groupedPoleMoment 550 124≤2626456108
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank133 (u : ℕ) : P3_7_1.BankOK (bank133 u) := by
  let q := bank133 u
  refine ⟨?_,?_,by change 558 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*120≤400; decide)
      (by change 400+120≤558+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (400-2*120) 120=6*1935519252480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1935519252480
    omega
  · change P1_7_1.groupedPoleMoment 558 120≤2682384904
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank134 (u : ℕ) : P3_7_1.BankOK (bank134 u) := by
  let q := bank134 u
  refine ⟨?_,?_,by change 558 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*123≤400; decide)
      (by change 400+123≤558+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (400-2*123) 123=6*1971918995456 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1971918995456
    omega
  · change P1_7_1.groupedPoleMoment 558 123≤2734096379
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank135 (u : ℕ) : P3_7_1.BankOK (bank135 u) := by
  let q := bank135 u
  refine ⟨?_,?_,by change 558 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*126≤400; decide)
      (by change 400+126≤558+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (400-2*126) 126=6*2007957766144 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 2007957766144
    omega
  · change P1_7_1.groupedPoleMoment 558 126≤2785382344
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank136 (u : ℕ) : P3_7_1.BankOK (bank136 u) := by
  let q := bank136 u
  refine ⟨?_,?_,by change 566 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*127≤409; decide)
      (by change 409+127≤566+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (409-2*127) 127=6*2123022467072 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 2123022467072
    omega
  · change P1_7_1.groupedPoleMoment 566 127≤2933627832
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank137 (u : ℕ) : P3_7_1.BankOK (bank137 u) := by
  let q := bank137 u
  refine ⟨?_,?_,by change 570 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*128≤411; decide)
      (by change 411+128≤570+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (411-2*128) 128=6*2159008022528 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 2159008022528
    omega
  · change P1_7_1.groupedPoleMoment 570 128≤3018995326
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank138 (u : ℕ) : P3_7_1.BankOK (bank138 u) := by
  let q := bank138 u
  refine ⟨?_,?_,by change 577 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*130≤416; decide)
      (by change 416+130≤577+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (416-2*130) 130=6*2244209803264 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 2244209803264
    omega
  · change P1_7_1.groupedPoleMoment 577 130≤3177562648
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank139 (u : ℕ) : P3_7_1.BankOK (bank139 u) := by
  let q := bank139 u
  refine ⟨?_,?_,by change 630 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*142≤455; decide)
      (by change 455+142≤630+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (455-2*142) 142=6*2930701762560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 2930701762560
    omega
  · change P1_7_1.groupedPoleMoment 630 142≤4512018338
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank140 (u : ℕ) : P3_7_1.BankOK (bank140 u) := by
  let q := bank140 u
  refine ⟨?_,?_,by change 631 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*142≤455; decide)
      (by change 455+142≤631+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (455-2*142) 142=6*2930701762560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 2930701762560
    omega
  · change P1_7_1.groupedPoleMoment 631 142≤4535089958
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank141 (u : ℕ) : P3_7_1.BankOK (bank141 u) := by
  let q := bank141 u
  refine ⟨?_,?_,by change 655 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*141≤470; decide)
      (by change 470+141≤655+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (470-2*141) 141=6*3134317133824 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3134317133824
    omega
  · change P1_7_1.groupedPoleMoment 655 141≤5085275599
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank142 (u : ℕ) : P3_7_1.BankOK (bank142 u) := by
  let q := bank142 u
  refine ⟨?_,?_,by change 655 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*144≤470; decide)
      (by change 470+144≤655+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (470-2*144) 144=6*3184589537280 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3184589537280
    omega
  · change P1_7_1.groupedPoleMoment 655 144≤5168862572
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank143 (u : ℕ) : P3_7_1.BankOK (bank143 u) := by
  let q := bank143 u
  refine ⟨?_,?_,by change 655 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*148≤470; decide)
      (by change 470+148≤655+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (470-2*148) 148=6*3250957582336 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3250957582336
    omega
  · change P1_7_1.groupedPoleMoment 655 148≤5279398867
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank144 (u : ℕ) : P3_7_1.BankOK (bank144 u) := by
  let q := bank144 u
  refine ⟨?_,?_,by change 665 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*149≤480; decide)
      (by change 480+149≤665+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (480-2*149) 149=6*3425114521600 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3425114521600
    omega
  · change P1_7_1.groupedPoleMoment 665 149≤5571898574
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank145 (u : ℕ) : P3_7_1.BankOK (bank145 u) := by
  let q := bank145 u
  refine ⟨?_,?_,by change 670 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*149≤483; decide)
      (by change 483+149≤670+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (483-2*149) 149=6*3473185177600 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3473185177600
    omega
  · change P1_7_1.groupedPoleMoment 670 149≤5707728199
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank147 (u : ℕ) : P3_7_1.BankOK (bank147 u) := by
  let q := bank147 u
  refine ⟨?_,?_,by change 740 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*166≤534; decide)
      (by change 534+166≤740+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (534-2*166) 166=6*4716471779328 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 4716471779328
    omega
  · change P1_7_1.groupedPoleMoment 740 166≤8540674317
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank148 (u : ℕ) : P3_7_1.BankOK (bank148 u) := by
  let q := bank148 u
  refine ⟨?_,?_,by change 741 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*166≤534; decide)
      (by change 534+166≤741+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (534-2*166) 166=6*4716471779328 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 4716471779328
    omega
  · change P1_7_1.groupedPoleMoment 741 166≤8577852024
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank149 (u : ℕ) : P3_7_1.BankOK (bank149 u) := by
  let q := bank149 u
  refine ⟨?_,?_,by change 751 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*169≤542; decide)
      (by change 542+169≤751+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (542-2*169) 169=6*4942312243200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 4942312243200
    omega
  · change P1_7_1.groupedPoleMoment 751 169≤9080555850
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank150 (u : ℕ) : P3_7_1.BankOK (bank150 u) := by
  let q := bank150 u
  refine ⟨?_,?_,by change 755 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*169≤544; decide)
      (by change 544+169≤755+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (544-2*169) 169=6*4983222435840 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 4983222435840
    omega
  · change P1_7_1.groupedPoleMoment 755 169≤9237048500
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank151 (u : ℕ) : P3_7_1.BankOK (bank151 u) := by
  let q := bank151 u
  refine ⟨?_,?_,by change 765 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*172≤552; decide)
      (by change 552+172≤765+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (552-2*172) 172=6*5217441021952 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5217441021952
    omega
  · change P1_7_1.groupedPoleMoment 765 172≤9768274947
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank152 (u : ℕ) : P3_7_1.BankOK (bank152 u) := by
  let q := bank152 u
  refine ⟨?_,?_,by change 769 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*173≤555; decide)
      (by change 555+173≤769+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (555-2*173) 173=6*5304235851776 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5304235851776
    omega
  · change P1_7_1.groupedPoleMoment 769 173≤9978111377
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank153 (u : ℕ) : P3_7_1.BankOK (bank153 u) := by
  let q := bank153 u
  refine ⟨?_,?_,by change 769 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*174≤555; decide)
      (by change 555+174≤769+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (555-2*174) 174=6*5327303475200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5327303475200
    omega
  · change P1_7_1.groupedPoleMoment 769 174≤10022613078
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank154 (u : ℕ) : P3_7_1.BankOK (bank154 u) := by
  let q := bank154 u
  refine ⟨?_,?_,by change 772 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*170≤556; decide)
      (by change 556+170≤772+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (556-2*170) 170=6*5255817068544 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5255817068544
    omega
  · change P1_7_1.groupedPoleMoment 772 170≤9968090926
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank155 (u : ℕ) : P3_7_1.BankOK (bank155 u) := by
  let q := bank155 u
  refine ⟨?_,?_,by change 781 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*169≤560; decide)
      (by change 560+169≤781+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (560-2*169) 169=6*5316921262080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5316921262080
    omega
  · change P1_7_1.groupedPoleMoment 781 169≤10299257375
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank156 (u : ℕ) : P3_7_1.BankOK (bank156 u) := by
  let q := bank156 u
  refine ⟨?_,?_,by change 781 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*172≤560; decide)
      (by change 560+172≤781+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (560-2*172) 172=6*5388141854720 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5388141854720
    omega
  · change P1_7_1.groupedPoleMoment 781 172≤10440670587
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank157 (u : ℕ) : P3_7_1.BankOK (bank157 u) := by
  let q := bank157 u
  refine ⟨?_,?_,by change 781 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*176≤560; decide)
      (by change 560+176≤781+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (560-2*176) 176=6*5482316038144 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5482316038144
    omega
  · change P1_7_1.groupedPoleMoment 781 176≤10627925923
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank158 (u : ℕ) : P3_7_1.BankOK (bank158 u) := by
  let q := bank158 u
  refine ⟨?_,?_,by change 780 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*179≤563; decide)
      (by change 563+179≤780+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (563-2*179) 179=6*5619261112320 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5619261112320
    omega
  · change P1_7_1.groupedPoleMoment 780 179≤10723114255
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank159 (u : ℕ) : P3_7_1.BankOK (bank159 u) := by
  let q := bank159 u
  refine ⟨?_,?_,by change 781 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*175≤563; decide)
      (by change 563+175≤781+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (563-2*175) 175=6*5524531707904 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5524531707904
    omega
  · change P1_7_1.groupedPoleMoment 781 175≤10581248240
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank160 (u : ℕ) : P3_7_1.BankOK (bank160 u) := by
  let q := bank160 u
  refine ⟨?_,?_,by change 786 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*178≤568; decide)
      (by change 568+178≤786+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (568-2*178) 178=6*5707573493760 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5707573493760
    omega
  · change P1_7_1.groupedPoleMoment 786 178≤10943454095
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank161 (u : ℕ) : P3_7_1.BankOK (bank161 u) := by
  let q := bank161 u
  refine ⟨?_,?_,by change 787 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*177≤568; decide)
      (by change 568+177≤787+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (568-2*177) 177=6*5683410108416 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5683410108416
    omega
  · change P1_7_1.groupedPoleMoment 787 177≤10940615189
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank162 (u : ℕ) : P3_7_1.BankOK (bank162 u) := by
  let q := bank162 u
  refine ⟨?_,?_,by change 789 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*179≤570; decide)
      (by change 570+179≤789+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (570-2*179) 179=6*5776980049920 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5776980049920
    omega
  · change P1_7_1.groupedPoleMoment 789 179≤11126431075
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank164 (u : ℕ) : P3_7_1.BankOK (bank164 u) := by
  let q := bank164 u
  refine ⟨?_,?_,by change 804 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*181≤580; decide)
      (by change 580+181≤804+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (580-2*181) 181=6*6056834760704 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 6056834760704
    omega
  · change P1_7_1.groupedPoleMoment 804 181≤11923349975
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank165 (u : ℕ) : P3_7_1.BankOK (bank165 u) := by
  let q := bank165 u
  refine ⟨?_,?_,by change 804 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*182≤580; decide)
      (by change 580+182≤804+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (580-2*182) 182=6*6082014740480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 6082014740480
    omega
  · change P1_7_1.groupedPoleMoment 804 182≤11974188965
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank166 (u : ℕ) : P3_7_1.BankOK (bank166 u) := by
  let q := bank166 u
  refine ⟨?_,?_,by change 818 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*185≤590; decide)
      (by change 590+185≤818+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (590-2*185) 185=6*6397599416320 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 6397599416320
    omega
  · change P1_7_1.groupedPoleMoment 818 185≤12818954657
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank167 (u : ℕ) : P3_7_1.BankOK (bank167 u) := by
  let q := bank167 u
  refine ⟨?_,?_,by change 823 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*185≤594; decide)
      (by change 594+185≤823+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (594-2*185) 185=6*6495116984320 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 6495116984320
    omega
  · change P1_7_1.groupedPoleMoment 823 185≤13072778317
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank168 (u : ℕ) : P3_7_1.BankOK (bank168 u) := by
  let q := bank168 u
  refine ⟨?_,?_,by change 824 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*185≤594; decide)
      (by change 594+185≤824+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (594-2*185) 185=6*6495116984320 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 6495116984320
    omega
  · change P1_7_1.groupedPoleMoment 824 185≤13123950482
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank169 (u : ℕ) : P3_7_1.BankOK (bank169 u) := by
  let q := bank169 u
  refine ⟨?_,?_,by change 867 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*191≤626; decide)
      (by change 626+191≤867+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (626-2*191) 191=6*7482311180288 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 7482311180288
    omega
  · change P1_7_1.groupedPoleMoment 867 191≤15843358730
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank170 (u : ℕ) : P3_7_1.BankOK (bank170 u) := by
  let q := bank170 u
  refine ⟨?_,?_,by change 870 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*191≤626; decide)
      (by change 626+191≤870+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (626-2*191) 191=6*7482311180288 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 7482311180288
    omega
  · change P1_7_1.groupedPoleMoment 870 191≤16020316298
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank171 (u : ℕ) : P3_7_1.BankOK (bank171 u) := by
  let q := bank171 u
  refine ⟨?_,?_,by change 869 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*188≤627; decide)
      (by change 627+188≤869+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (627-2*188) 188=6*7419528216576 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 7419528216576
    omega
  · change P1_7_1.groupedPoleMoment 869 188≤15766391116
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank172 (u : ℕ) : P3_7_1.BankOK (bank172 u) := by
  let q := bank172 u
  refine ⟨?_,?_,by change 869 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*199≤627; decide)
      (by change 627+199≤869+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (627-2*199) 199=6*7745044480000 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 7745044480000
    omega
  · change P1_7_1.groupedPoleMoment 869 199≤16475620761
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank173 (u : ℕ) : P3_7_1.BankOK (bank173 u) := by
  let q := bank173 u
  refine ⟨?_,?_,by change 872 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*192≤630; decide)
      (by change 630+192≤872+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (630-2*192) 192=6*7619678044160 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 7619678044160
    omega
  · change P1_7_1.groupedPoleMoment 872 192≤16204478458
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank174 (u : ℕ) : P3_7_1.BankOK (bank174 u) := by
  let q := bank174 u
  refine ⟨?_,?_,by change 876 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*192≤630; decide)
      (by change 630+192≤876+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (630-2*192) 192=6*7619678044160 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 7619678044160
    omega
  · change P1_7_1.groupedPoleMoment 876 192≤16444710190
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank175 (u : ℕ) : P3_7_1.BankOK (bank175 u) := by
  let q := bank175 u
  refine ⟨?_,?_,by change 878 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*193≤634; decide)
      (by change 634+193≤878+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (634-2*193) 193=6*7758708736000 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 7758708736000
    omega
  · change P1_7_1.groupedPoleMoment 878 193≤16632572003
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank176 (u : ℕ) : P3_7_1.BankOK (bank176 u) := by
  let q := bank176 u
  refine ⟨?_,?_,by change 882 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*194≤636; decide)
      (by change 636+194≤882+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (636-2*194) 194=6*7844154572800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 7844154572800
    omega
  · change P1_7_1.groupedPoleMoment 882 194≤16945191716
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank177 (u : ℕ) : P3_7_1.BankOK (bank177 u) := by
  let q := bank177 u
  refine ⟨?_,?_,by change 885 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*194≤638; decide)
      (by change 638+194≤885+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (638-2*194) 194=6*7899413217280 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 7899413217280
    omega
  · change P1_7_1.groupedPoleMoment 885 194≤17131221716
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank178 (u : ℕ) : P3_7_1.BankOK (bank178 u) := by
  let q := bank178 u
  refine ⟨?_,?_,by change 888 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*195≤640; decide)
      (by change 640+195≤888+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (640-2*195) 195=6*7985899765760 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 7985899765760
    omega
  · change P1_7_1.groupedPoleMoment 888 195≤17387809020
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank179 (u : ℕ) : P3_7_1.BankOK (bank179 u) := by
  let q := bank179 u
  refine ⟨?_,?_,by change 891 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*195≤642; decide)
      (by change 642+195≤891+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (642-2*195) 195=6*8041801449472 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8041801449472
    omega
  · change P1_7_1.groupedPoleMoment 891 195≤17577396586
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank180 (u : ℕ) : P3_7_1.BankOK (bank180 u) := by
  let q := bank180 u
  refine ⟨?_,?_,by change 896 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*197≤646; decide)
      (by change 646+197≤896+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (646-2*197) 197=6*8217479086080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8217479086080
    omega
  · change P1_7_1.groupedPoleMoment 896 197≤18038668599
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank181 (u : ℕ) : P3_7_1.BankOK (bank181 u) := by
  let q := bank181 u
  refine ⟨?_,?_,by change 897 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*197≤646; decide)
      (by change 646+197≤897+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (646-2*197) 197=6*8217479086080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8217479086080
    omega
  · change P1_7_1.groupedPoleMoment 897 197≤18103487397
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank182 (u : ℕ) : P3_7_1.BankOK (bank182 u) := by
  let q := bank182 u
  refine ⟨?_,?_,by change 900 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*198≤650; decide)
      (by change 650+198≤900+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (650-2*198) 198=6*8363671289856 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8363671289856
    omega
  · change P1_7_1.groupedPoleMoment 900 198≤18370859424
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank183 (u : ℕ) : P3_7_1.BankOK (bank183 u) := by
  let q := bank183 u
  refine ⟨?_,?_,by change 903 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*198≤650; decide)
      (by change 650+198≤903+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (650-2*198) 198=6*8363671289856 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8363671289856
    omega
  · change P1_7_1.groupedPoleMoment 903 198≤18568500055
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank184 (u : ℕ) : P3_7_1.BankOK (bank184 u) := by
  let q := bank184 u
  refine ⟨?_,?_,by change 906 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*199≤654; decide)
      (by change 654+199≤906+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (654-2*199) 199=6*8511579750400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8511579750400
    omega
  · change P1_7_1.groupedPoleMoment 906 199≤18841034461
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank185 (u : ℕ) : P3_7_1.BankOK (bank185 u) := by
  let q := bank185 u
  refine ⟨?_,?_,by change 908 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*200≤656; decide)
      (by change 656+200≤908+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (656-2*200) 200=6*8602464026624 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8602464026624
    omega
  · change P1_7_1.groupedPoleMoment 908 200≤19048970063
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank186 (u : ℕ) : P3_7_1.BankOK (bank186 u) := by
  let q := bank186 u
  refine ⟨?_,?_,by change 910 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*200≤656; decide)
      (by change 656+200≤910+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (656-2*200) 200=6*8602464026624 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8602464026624
    omega
  · change P1_7_1.groupedPoleMoment 910 200≤19184229663
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank187 (u : ℕ) : P3_7_1.BankOK (bank187 u) := by
  let q := bank187 u
  refine ⟨?_,?_,by change 918 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*206≤662; decide)
      (by change 662+206≤918+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (662-2*206) 206=6*8977766154240 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8977766154240
    omega
  · change P1_7_1.groupedPoleMoment 918 206≤20188806092
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank188 (u : ℕ) : P3_7_1.BankOK (bank188 u) := by
  let q := bank188 u
  refine ⟨?_,?_,by change 920 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*202≤664; decide)
      (by change 664+202≤920+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (664-2*202) 202=6*8905622290432 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8905622290432
    omega
  · change P1_7_1.groupedPoleMoment 920 202≤20024299600
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank189 (u : ℕ) : P3_7_1.BankOK (bank189 u) := by
  let q := bank189 u
  refine ⟨?_,?_,by change 924 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*203≤666; decide)
      (by change 666+203≤924+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (666-2*203) 203=6*8999288700928 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 8999288700928
    omega
  · change P1_7_1.groupedPoleMoment 924 203≤20383503144
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank190 (u : ℕ) : P3_7_1.BankOK (bank190 u) := by
  let q := bank190 u
  refine ⟨?_,?_,by change 927 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*203≤668; decide)
      (by change 668+203≤927+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (668-2*203) 203=6*9059825090560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9059825090560
    omega
  · change P1_7_1.groupedPoleMoment 927 203≤20597080434
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank191 (u : ℕ) : P3_7_1.BankOK (bank191 u) := by
  let q := bank191 u
  refine ⟨?_,?_,by change 930 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*204≤670; decide)
      (by change 670+204≤930+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (670-2*204) 204=6*9154580971520 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9154580971520
    omega
  · change P1_7_1.groupedPoleMoment 930 204≤20891646965
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank192 (u : ℕ) : P3_7_1.BankOK (bank192 u) := by
  let q := bank192 u
  refine ⟨?_,?_,by change 962 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*208≤690; decide)
      (by change 690+208≤962+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (690-2*208) 208=6*9921631092736 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9921631092736
    omega
  · change P1_7_1.groupedPoleMoment 962 208≤23645774460
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank193 (u : ℕ) : P3_7_1.BankOK (bank193 u) := by
  let q := bank193 u
  refine ⟨?_,?_,by change 962 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*212≤690; decide)
      (by change 690+212≤962+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (690-2*212) 212=6*10065769922560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 10065769922560
    omega
  · change P1_7_1.groupedPoleMoment 962 212≤23997864317
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank194 (u : ℕ) : P3_7_1.BankOK (bank194 u) := by
  let q := bank194 u
  refine ⟨?_,?_,by change 962 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*217≤690; decide)
      (by change 690+217≤962+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (690-2*217) 217=6*10244384358400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 10244384358400
    omega
  · change P1_7_1.groupedPoleMoment 962 217≤24434817260
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank195 (u : ℕ) : P3_7_1.BankOK (bank195 u) := by
  let q := bank195 u
  refine ⟨?_,?_,by change 963 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*208≤690; decide)
      (by change 690+208≤963+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (690-2*208) 208=6*9921631092736 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9921631092736
    omega
  · change P1_7_1.groupedPoleMoment 963 208≤23724874690
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank196 (u : ℕ) : P3_7_1.BankOK (bank196 u) := by
  let q := bank196 u
  refine ⟨?_,?_,by change 963 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*212≤690; decide)
      (by change 690+212≤963+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (690-2*212) 212=6*10065769922560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 10065769922560
    omega
  · change P1_7_1.groupedPoleMoment 963 212≤24078187611
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank197 (u : ℕ) : P3_7_1.BankOK (bank197 u) := by
  let q := bank197 u
  refine ⟨?_,?_,by change 963 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*217≤690; decide)
      (by change 690+217≤963+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (690-2*217) 217=6*10244384358400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 10244384358400
    omega
  · change P1_7_1.groupedPoleMoment 963 217≤24516657294
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank198 (u : ℕ) : P3_7_1.BankOK (bank198 u) := by
  let q := bank198 u
  refine ⟨?_,?_,by change 1079 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*242≤777; decide)
      (by change 777+242≤1079+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (777-2*242) 242=6*14510937341952 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 14510937341952
    omega
  · change P1_7_1.groupedPoleMoment 1079 242≤38464827595
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank199 (u : ℕ) : P3_7_1.BankOK (bank199 u) := by
  let q := bank199 u
  refine ⟨?_,?_,by change 1139 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*255≤820; decide)
      (by change 820+255≤1139+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (820-2*255) 255=6*17030719733760 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17030719733760
    omega
  · change P1_7_1.groupedPoleMoment 1139 255≤47675541672
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank200 (u : ℕ) : P3_7_1.BankOK (bank200 u) := by
  let q := bank200 u
  refine ⟨?_,?_,by change 1150 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*248≤825; decide)
      (by change 825+248≤1150+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (825-2*248) 248=6*16903818182656 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 16903818182656
    omega
  · change P1_7_1.groupedPoleMoment 1150 248≤48121815022
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank201 (u : ℕ) : P3_7_1.BankOK (bank201 u) := by
  let q := bank201 u
  refine ⟨?_,?_,by change 1150 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*253≤825; decide)
      (by change 825+253≤1150+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (825-2*253) 253=6*17161575202816 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17161575202816
    omega
  · change P1_7_1.groupedPoleMoment 1150 253≤48873782027
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank202 (u : ℕ) : P3_7_1.BankOK (bank202 u) := by
  let q := bank202 u
  refine ⟨?_,?_,by change 1150 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*260≤825; decide)
      (by change 825+260≤1150+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (825-2*260) 260=6*17518948515840 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17518948515840
    omega
  · change P1_7_1.groupedPoleMoment 1150 260≤49918096074
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank203 (u : ℕ) : P3_7_1.BankOK (bank203 u) := by
  let q := bank203 u
  refine ⟨?_,?_,by change 1151 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*248≤825; decide)
      (by change 825+248≤1151+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (825-2*248) 248=6*16903818182656 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 16903818182656
    omega
  · change P1_7_1.groupedPoleMoment 1151 248≤48256472894
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank204 (u : ℕ) : P3_7_1.BankOK (bank204 u) := by
  let q := bank204 u
  refine ⟨?_,?_,by change 1151 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*253≤825; decide)
      (by change 825+253≤1151+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (825-2*253) 253=6*17161575202816 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17161575202816
    omega
  · change P1_7_1.groupedPoleMoment 1151 253≤49010625289
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank205 (u : ℕ) : P3_7_1.BankOK (bank205 u) := by
  let q := bank205 u
  refine ⟨?_,?_,by change 1151 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*260≤825; decide)
      (by change 825+260≤1151+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (825-2*260) 260=6*17518948515840 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17518948515840
    omega
  · change P1_7_1.groupedPoleMoment 1151 260≤50057971890
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank206 (u : ℕ) : P3_7_1.BankOK (bank206 u) := by
  let q := bank206 u
  refine ⟨?_,?_,by change 1201 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*269≤865; decide)
      (by change 865+269≤1201+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (865-2*269) 269=6*19985667194880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 19985667194880
    omega
  · change P1_7_1.groupedPoleMoment 1201 269≤58933082332
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank208 (u : ℕ) : P3_7_1.BankOK (bank208 u) := by
  let q := bank208 u
  refine ⟨?_,?_,by change 1229 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*274≤886; decide)
      (by change 886+274≤1229+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (886-2*274) 274=6*21383938048000 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 21383938048000
    omega
  · change P1_7_1.groupedPoleMoment 1229 274≤64382650838
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank209 (u : ℕ) : P3_7_1.BankOK (bank209 u) := by
  let q := bank209 u
  refine ⟨?_,?_,by change 1229 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*276≤886; decide)
      (by change 886+276≤1229+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (886-2*276) 276=6*21501770989568 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 21501770989568
    omega
  · change P1_7_1.groupedPoleMoment 1229 276≤64746366769
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank210 (u : ℕ) : P3_7_1.BankOK (bank210 u) := by
  let q := bank210 u
  refine ⟨?_,?_,by change 1250 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*280≤901; decide)
      (by change 901+280≤1250+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (901-2*280) 280=6*22569516007424 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 22569516007424
    omega
  · change P1_7_1.groupedPoleMoment 1250 280≤69141668633
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank211 (u : ℕ) : P3_7_1.BankOK (bank211 u) := by
  let q := bank211 u
  refine ⟨?_,?_,by change 1267 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*284≤912; decide)
      (by change 912+284≤1267+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (912-2*284) 284=6*23441086873600 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 23441086873600
    omega
  · change P1_7_1.groupedPoleMoment 1267 284≤73012155113
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank212 (u : ℕ) : P3_7_1.BankOK (bank212 u) := by
  let q := bank212 u
  refine ⟨?_,?_,by change 1275 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*287≤919; decide)
      (by change 919+287≤1275+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (919-2*287) 287=6*24035953999872 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 24035953999872
    omega
  · change P1_7_1.groupedPoleMoment 1275 287≤75115353358
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank213 (u : ℕ) : P3_7_1.BankOK (bank213 u) := by
  let q := bank213 u
  refine ⟨?_,?_,by change 1288 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*286≤928; decide)
      (by change 928+286≤1288+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (928-2*286) 286=6*24501513093120 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 24501513093120
    omega
  · change P1_7_1.groupedPoleMoment 1288 286≤77398939333
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank214 (u : ℕ) : P3_7_1.BankOK (bank214 u) := by
  let q := bank214 u
  refine ⟨?_,?_,by change 1317 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*296≤949; decide)
      (by change 949+296≤1317+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (949-2*296) 296=6*26438419611648 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 26438419611648
    omega
  · change P1_7_1.groupedPoleMoment 1317 296≤85393696802
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank215 (u : ℕ) : P3_7_1.BankOK (bank215 u) := by
  let q := bank215 u
  refine ⟨?_,?_,by change 1337 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*299≤962; decide)
      (by change 962+299≤1337+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (962-2*299) 299=6*27464892416000 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 27464892416000
    omega
  · change P1_7_1.groupedPoleMoment 1337 299≤90341964896
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank216 (u : ℕ) : P3_7_1.BankOK (bank216 u) := by
  let q := bank216 u
  refine ⟨?_,?_,by change 1342 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*302≤967; decide)
      (by change 967+302≤1342+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (967-2*302) 302=6*27995979907072 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 27995979907072
    omega
  · change P1_7_1.groupedPoleMoment 1342 302≤92143933560
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank217 (u : ℕ) : P3_7_1.BankOK (bank217 u) := by
  let q := bank217 u
  refine ⟨?_,?_,by change 1393 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*307≤1000; decide)
      (by change 1000+307≤1393+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1000-2*307) 307=6*30557599170560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 30557599170560
    omega
  · change P1_7_1.groupedPoleMoment 1393 307≤105228376929
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank218 (u : ℕ) : P3_7_1.BankOK (bank218 u) := by
  let q := bank218 u
  refine ⟨?_,?_,by change 1394 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*307≤1000; decide)
      (by change 1000+307≤1394+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1000-2*307) 307=6*30557599170560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 30557599170560
    omega
  · change P1_7_1.groupedPoleMoment 1394 307≤105471636407
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank219 (u : ℕ) : P3_7_1.BankOK (bank219 u) := by
  let q := bank219 u
  refine ⟨?_,?_,by change 1394 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*315≤1000; decide)
      (by change 1000+315≤1394+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1000-2*315) 315=6*31157463285760 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 31157463285760
    omega
  · change P1_7_1.groupedPoleMoment 1394 315≤107596110457
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank220 (u : ℕ) : P3_7_1.BankOK (bank220 u) := by
  let q := bank220 u
  refine ⟨?_,?_,by change 1395 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*296≤1000; decide)
      (by change 1000+296≤1395+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1000-2*296) 296=6*29722184515584 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 29722184515584
    omega
  · change P1_7_1.groupedPoleMoment 1395 296≤102755930405
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank221 (u : ℕ) : P3_7_1.BankOK (bank221 u) := by
  let q := bank221 u
  refine ⟨?_,?_,by change 1395 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*301≤1000; decide)
      (by change 1000+301≤1395+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1000-2*301) 301=6*30103476895744 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 30103476895744
    omega
  · change P1_7_1.groupedPoleMoment 1395 301≤104105680031
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank222 (u : ℕ) : P3_7_1.BankOK (bank222 u) := by
  let q := bank222 u
  refine ⟨?_,?_,by change 1395 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*307≤1000; decide)
      (by change 1000+307≤1395+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1000-2*307) 307=6*30557599170560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 30557599170560
    omega
  · change P1_7_1.groupedPoleMoment 1395 307≤105715278267
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank223 (u : ℕ) : P3_7_1.BankOK (bank223 u) := by
  let q := bank223 u
  refine ⟨?_,?_,by change 1395 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*315≤1000; decide)
      (by change 1000+315≤1395+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1000-2*315) 315=6*31157463285760 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 31157463285760
    omega
  · change P1_7_1.groupedPoleMoment 1395 315≤107844841957
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank224 (u : ℕ) : P3_7_1.BankOK (bank224 u) := by
  let q := bank224 u
  refine ⟨?_,?_,by change 1673 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*368≤1200; decide)
      (by change 1200+368≤1673+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1200-2*368) 368=6*52718727069696 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 52718727069696
    omega
  · change P1_7_1.groupedPoleMoment 1673 368≤218387554859
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank225 (u : ℕ) : P3_7_1.BankOK (bank225 u) := by
  let q := bank225 u
  refine ⟨?_,?_,by change 1673 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*378≤1200; decide)
      (by change 1200+378≤1673+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1200-2*378) 378=6*53798525730816 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 53798525730816
    omega
  · change P1_7_1.groupedPoleMoment 1673 378≤222977190790
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank226 (u : ℕ) : P3_7_1.BankOK (bank226 u) := by
  let q := bank226 u
  refine ⟨?_,?_,by change 1674 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*355≤1200; decide)
      (by change 1200+355≤1674+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1200-2*355) 355=6*51296765214720 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 51296765214720
    omega
  · change P1_7_1.groupedPoleMoment 1674 355≤212765123946
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank227 (u : ℕ) : P3_7_1.BankOK (bank227 u) := by
  let q := bank227 u
  refine ⟨?_,?_,by change 1674 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*361≤1200; decide)
      (by change 1200+361≤1674+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1200-2*361) 361=6*51955677528064 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 51955677528064
    omega
  · change P1_7_1.groupedPoleMoment 1674 361≤215563369662
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank228 (u : ℕ) : P3_7_1.BankOK (bank228 u) := by
  let q := bank228 u
  refine ⟨?_,?_,by change 1674 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*368≤1200; decide)
      (by change 1200+368≤1674+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1200-2*368) 368=6*52718727069696 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 52718727069696
    omega
  · change P1_7_1.groupedPoleMoment 1674 368≤218807905514
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank229 (u : ℕ) : P3_7_1.BankOK (bank229 u) := by
  let q := bank229 u
  refine ⟨?_,?_,by change 1674 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*378≤1200; decide)
      (by change 1200+378≤1674+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1200-2*378) 378=6*53798525730816 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 53798525730816
    omega
  · change P1_7_1.groupedPoleMoment 1674 378≤223406703910
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank230 (u : ℕ) : P3_7_1.BankOK (bank230 u) := by
  let q := bank230 u
  refine ⟨?_,?_,by change 1749 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*391≤1258; decide)
      (by change 1258+391≤1749+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1258-2*391) 391=6*61347730554880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 61347730554880
    omega
  · change P1_7_1.groupedPoleMoment 1749 391≤264101254943
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank231 (u : ℕ) : P3_7_1.BankOK (bank231 u) := by
  let q := bank231 u
  refine ⟨?_,?_,by change 2021 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*445≤1450; decide)
      (by change 1450+445≤2021+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1450-2*445) 445=6*92998964346880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 92998964346880
    omega
  · change P1_7_1.groupedPoleMoment 2021 445≤465028319332
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank232 (u : ℕ) : P3_7_1.BankOK (bank232 u) := by
  let q := bank232 u
  refine ⟨?_,?_,by change 2022 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*436≤1450; decide)
      (by change 1450+436≤2022+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1450-2*436) 436=6*91566841790464 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 91566841790464
    omega
  · change P1_7_1.groupedPoleMoment 2022 436≤458421718666
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank233 (u : ℕ) : P3_7_1.BankOK (bank233 u) := by
  let q := bank233 u
  refine ⟨?_,?_,by change 2022 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*445≤1450; decide)
      (by change 1450+445≤2022+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1450-2*445) 445=6*92998964346880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 92998964346880
    omega
  · change P1_7_1.groupedPoleMoment 2022 445≤465769321795
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank234 (u : ℕ) : P3_7_1.BankOK (bank234 u) := by
  let q := bank234 u
  refine ⟨?_,?_,by change 2022 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*457≤1450; decide)
      (by change 1450+457≤2022+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1450-2*457) 457=6*94890063298560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 94890063298560
    omega
  · change P1_7_1.groupedPoleMoment 2022 457≤475487789910
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank236 (u : ℕ) : P3_7_1.BankOK (bank236 u) := by
  let q := bank236 u
  refine ⟨?_,?_,by change 2023 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*436≤1450; decide)
      (by change 1450+436≤2023+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1450-2*436) 436=6*91566841790464 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 91566841790464
    omega
  · change P1_7_1.groupedPoleMoment 2023 436≤459151377566
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank237 (u : ℕ) : P3_7_1.BankOK (bank237 u) := by
  let q := bank237 u
  refine ⟨?_,?_,by change 2023 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*445≤1450; decide)
      (by change 1450+445≤2023+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1450-2*445) 445=6*92998964346880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 92998964346880
    omega
  · change P1_7_1.groupedPoleMoment 2023 445≤466511127281
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank238 (u : ℕ) : P3_7_1.BankOK (bank238 u) := by
  let q := bank238 u
  refine ⟨?_,?_,by change 2023 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*457≤1450; decide)
      (by change 1450+457≤2023+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1450-2*457) 457=6*94890063298560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 94890063298560
    omega
  · change P1_7_1.groupedPoleMoment 2023 457≤476245648464
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank239 (u : ℕ) : P3_7_1.BankOK (bank239 u) := by
  let q := bank239 u
  refine ⟨?_,?_,by change 2439 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*537≤1750; decide)
      (by change 1750+537≤2439+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1750-2*537) 537=6*163381988556800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 163381988556800
    omega
  · change P1_7_1.groupedPoleMoment 2439 537≤985665319192
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank240 (u : ℕ) : P3_7_1.BankOK (bank240 u) := by
  let q := bank240 u
  refine ⟨?_,?_,by change 2440 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*537≤1750; decide)
      (by change 1750+537≤2440+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1750-2*537) 537=6*163381988556800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 163381988556800
    omega
  · change P1_7_1.groupedPoleMoment 2440 537≤986966790957
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank241 (u : ℕ) : P3_7_1.BankOK (bank241 u) := by
  let q := bank241 u
  refine ⟨?_,?_,by change 2441 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*527≤1750; decide)
      (by change 1750+527≤2441+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1750-2*527) 527=6*161065121873920 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 161065121873920
    omega
  · change P1_7_1.groupedPoleMoment 2441 527≤973912060302
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank242 (u : ℕ) : P3_7_1.BankOK (bank242 u) := by
  let q := bank242 u
  refine ⟨?_,?_,by change 2441 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*537≤1750; decide)
      (by change 1750+537≤2441+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1750-2*537) 537=6*163381988556800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 163381988556800
    omega
  · change P1_7_1.groupedPoleMoment 2441 537≤988269431527
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank243 (u : ℕ) : P3_7_1.BankOK (bank243 u) := by
  let q := bank243 u
  refine ⟨?_,?_,by change 2441 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*551≤1750; decide)
      (by change 1750+551≤2441+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1750-2*551) 551=6*166595992223744 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 166595992223744
    omega
  · change P1_7_1.groupedPoleMoment 2441 551≤1008217465165
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank244 (u : ℕ) : P3_7_1.BankOK (bank244 u) := by
  let q := bank244 u
  refine ⟨?_,?_,by change 2442 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*518≤1750; decide)
      (by change 1750+518≤2442+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1750-2*518) 518=6*158964379549696 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 158964379549696
    omega
  · change P1_7_1.groupedPoleMoment 2442 518≤962176592398
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank245 (u : ℕ) : P3_7_1.BankOK (bank245 u) := by
  let q := bank245 u
  refine ⟨?_,?_,by change 2442 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*527≤1750; decide)
      (by change 1750+527≤2442+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1750-2*527) 527=6*161065121873920 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 161065121873920
    omega
  · change P1_7_1.groupedPoleMoment 2442 527≤975196209190
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank246 (u : ℕ) : P3_7_1.BankOK (bank246 u) := by
  let q := bank246 u
  refine ⟨?_,?_,by change 2442 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*537≤1750; decide)
      (by change 1750+537≤2442+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (1750-2*537) 537=6*163381988556800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 163381988556800
    omega
  · change P1_7_1.groupedPoleMoment 2442 537≤989573241440
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank247 (u : ℕ) : P3_7_1.BankOK (bank247 u) := by
  let q := bank247 u
  refine ⟨?_,?_,by change 2928 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*645≤2100; decide)
      (by change 2100+645≤2928+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2100-2*645) 645=6*282396798484480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 282396798484480
    omega
  · change P1_7_1.groupedPoleMoment 2928 645≤2046887686018
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank248 (u : ℕ) : P3_7_1.BankOK (bank248 u) := by
  let q := bank248 u
  refine ⟨?_,?_,by change 2928 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*662≤2100; decide)
      (by change 2100+662≤2928+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2100-2*662) 662=6*288013660979200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 288013660979200
    omega
  · change P1_7_1.groupedPoleMoment 2928 662≤2088662039796
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank249 (u : ℕ) : P3_7_1.BankOK (bank249 u) := by
  let q := bank249 u
  refine ⟨?_,?_,by change 2929 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*645≤2100; decide)
      (by change 2100+645≤2929+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2100-2*645) 645=6*282396798484480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 282396798484480
    omega
  · change P1_7_1.groupedPoleMoment 2929 645≤2049139102608
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank250 (u : ℕ) : P3_7_1.BankOK (bank250 u) := by
  let q := bank250 u
  refine ⟨?_,?_,by change 2929 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*662≤2100; decide)
      (by change 2100+662≤2929+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2100-2*662) 662=6*288013660979200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 288013660979200
    omega
  · change P1_7_1.groupedPoleMoment 2929 662≤2090961110089
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank251 (u : ℕ) : P3_7_1.BankOK (bank251 u) := by
  let q := bank251 u
  refine ⟨?_,?_,by change 2930 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*622≤2100; decide)
      (by change 2100+622≤2930+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2100-2*622) 622=6*274699477319680 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 274699477319680
    omega
  · change P1_7_1.groupedPoleMoment 2930 622≤1994139134137
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank252 (u : ℕ) : P3_7_1.BankOK (bank252 u) := by
  let q := bank252 u
  refine ⟨?_,?_,by change 2930 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*632≤2100; decide)
      (by change 2100+632≤2930+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2100-2*632) 632=6*278060332482560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 278060332482560
    omega
  · change P1_7_1.groupedPoleMoment 2930 632≤2019119590628
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank253 (u : ℕ) : P3_7_1.BankOK (bank253 u) := by
  let q := bank253 u
  refine ⟨?_,?_,by change 2930 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*645≤2100; decide)
      (by change 2100+645≤2930+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2100-2*645) 645=6*282396798484480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 282396798484480
    omega
  · change P1_7_1.groupedPoleMoment 2930 645≤2051392203643
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank254 (u : ℕ) : P3_7_1.BankOK (bank254 u) := by
  let q := bank254 u
  refine ⟨?_,?_,by change 2930 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*662≤2100; decide)
      (by change 2100+662≤2930+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2100-2*662) 662=6*288013660979200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 288013660979200
    omega
  · change P1_7_1.groupedPoleMoment 2930 662≤2093261903519
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank255 (u : ℕ) : P3_7_1.BankOK (bank255 u) := by
  let q := bank255 u
  refine ⟨?_,?_,by change 2931 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*632≤2100; decide)
      (by change 2100+632≤2931+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2100-2*632) 632=6*278060332482560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 278060332482560
    omega
  · change P1_7_1.groupedPoleMoment 2931 632≤2021337557218
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank258 (u : ℕ) : P3_7_1.BankOK (bank258 u) := by
  let q := bank258 u
  refine ⟨?_,?_,by change 3623 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3623+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 535425056505856
    omega
  · change P1_7_1.groupedPoleMoment 3623 798≤4795161706555
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank259 (u : ℕ) : P3_7_1.BankOK (bank259 u) := by
  let q := bank259 u
  refine ⟨?_,?_,by change 3623 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*819≤2600; decide)
      (by change 2600+819≤3623+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*819) 819=6*546063062138880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 546063062138880
    omega
  · change P1_7_1.groupedPoleMoment 3623 819≤4892906717079
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank260 (u : ℕ) : P3_7_1.BankOK (bank260 u) := by
  let q := bank260 u
  refine ⟨?_,?_,by change 3624 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3624+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 535425056505856
    omega
  · change P1_7_1.groupedPoleMoment 3624 798≤4799424311630
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank261 (u : ℕ) : P3_7_1.BankOK (bank261 u) := by
  let q := bank261 u
  refine ⟨?_,?_,by change 3625 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*783≤2600; decide)
      (by change 2600+783≤3625+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*783) 783=6*527755772952576 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 527755772952576
    omega
  · change P1_7_1.groupedPoleMoment 3625 783≤4733203574232
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank262 (u : ℕ) : P3_7_1.BankOK (bank262 u) := by
  let q := bank262 u
  refine ⟨?_,?_,by change 3625 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3625+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 535425056505856
    omega
  · change P1_7_1.groupedPoleMoment 3625 798≤4803689494279
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank263 (u : ℕ) : P3_7_1.BankOK (bank263 u) := by
  let q := bank263 u
  refine ⟨?_,?_,by change 3625 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*819≤2600; decide)
      (by change 2600+819≤3625+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*819) 819=6*546063062138880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 546063062138880
    omega
  · change P1_7_1.groupedPoleMoment 3625 819≤4901614794409
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank264 (u : ℕ) : P3_7_1.BankOK (bank264 u) := by
  let q := bank264 u
  refine ⟨?_,?_,by change 3626 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3626+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 535425056505856
    omega
  · change P1_7_1.groupedPoleMoment 3626 798≤4807957255301
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank265 (u : ℕ) : P3_7_1.BankOK (bank265 u) := by
  let q := bank265 u
  refine ⟨?_,?_,by change 3626 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*819≤2600; decide)
      (by change 2600+819≤3626+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*819) 819=6*546063062138880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 546063062138880
    omega
  · change P1_7_1.groupedPoleMoment 3626 819≤4905972788959
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank266 (u : ℕ) : P3_7_1.BankOK (bank266 u) := by
  let q := bank266 u
  refine ⟨?_,?_,by change 3627 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*783≤2600; decide)
      (by change 2600+783≤3627+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*783) 783=6*527755772952576 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 527755772952576
    omega
  · change P1_7_1.groupedPoleMoment 3627 783≤4741611634368
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank267 (u : ℕ) : P3_7_1.BankOK (bank267 u) := by
  let q := bank267 u
  refine ⟨?_,?_,by change 3627 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3627+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 535425056505856
    omega
  · change P1_7_1.groupedPoleMoment 3627 798≤4812227595495
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank268 (u : ℕ) : P3_7_1.BankOK (bank268 u) := by
  let q := bank268 u
  refine ⟨?_,?_,by change 3627 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*819≤2600; decide)
      (by change 2600+819≤3627+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*819) 819=6*546063062138880 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 546063062138880
    omega
  · change P1_7_1.groupedPoleMoment 3627 819≤4910333421859
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank269 (u : ℕ) : P3_7_1.BankOK (bank269 u) := by
  let q := bank269 u
  refine ⟨?_,?_,by change 3628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*770≤2600; decide)
      (by change 2600+770≤3628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*770) 770=6*521059839508480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 521059839508480
    omega
  · change P1_7_1.groupedPoleMoment 3628 770≤4684185417862
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank270 (u : ℕ) : P3_7_1.BankOK (bank270 u) := by
  let q := bank270 u
  refine ⟨?_,?_,by change 3628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*783≤2600; decide)
      (by change 2600+783≤3628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*783) 783=6*527755772952576 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 527755772952576
    omega
  · change P1_7_1.groupedPoleMoment 3628 783≤4745819470168
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank271 (u : ℕ) : P3_7_1.BankOK (bank271 u) := by
  let q := bank271 u
  refine ⟨?_,?_,by change 3628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*798≤2600; decide)
      (by change 2600+798≤3628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (2600-2*798) 798=6*535425056505856 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 535425056505856
    omega
  · change P1_7_1.groupedPoleMoment 3628 798≤4816500515660
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank294 (u : ℕ) : P3_7_1.BankOK (bank294 u) := by
  let q := bank294 u
  refine ⟨?_,?_,by change 4459 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1008≤3200; decide)
      (by change 3200+1008≤4459+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*1008) 1008=6*1017717693874176 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1017717693874176
    omega
  · change P1_7_1.groupedPoleMoment 4459 1008≤11221829825062
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank295 (u : ℕ) : P3_7_1.BankOK (bank295 u) := by
  let q := bank295 u
  refine ⟨?_,?_,by change 4461 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*982≤3200; decide)
      (by change 3200+982≤4461+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*982) 982=6*997767489781760 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 997767489781760
    omega
  · change P1_7_1.groupedPoleMoment 4461 982≤11012145571636
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank296 (u : ℕ) : P3_7_1.BankOK (bank296 u) := by
  let q := bank296 u
  refine ⟨?_,?_,by change 4462 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*982≤3200; decide)
      (by change 3200+982≤4462+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*982) 982=6*997767489781760 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 997767489781760
    omega
  · change P1_7_1.groupedPoleMoment 4462 982≤11020095796464
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank297 (u : ℕ) : P3_7_1.BankOK (bank297 u) := by
  let q := bank297 u
  refine ⟨?_,?_,by change 4463 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*982≤3200; decide)
      (by change 3200+982≤4463+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*982) 982=6*997767489781760 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 997767489781760
    omega
  · change P1_7_1.groupedPoleMoment 4463 982≤11028049925768
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank298 (u : ℕ) : P3_7_1.BankOK (bank298 u) := by
  let q := bank298 u
  refine ⟨?_,?_,by change 4463 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1008≤3200; decide)
      (by change 3200+1008≤4463+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*1008) 1008=6*1017717693874176 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1017717693874176
    omega
  · change P1_7_1.groupedPoleMoment 4463 1008≤11254299374432
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank299 (u : ℕ) : P3_7_1.BankOK (bank299 u) := by
  let q := bank299 u
  refine ⟨?_,?_,by change 4464 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*963≤3200; decide)
      (by change 3200+963≤4464+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*963) 963=6*983050615259136 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 983050615259136
    omega
  · change P1_7_1.groupedPoleMoment 4464 963≤10869251283552
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank300 (u : ℕ) : P3_7_1.BankOK (bank300 u) := by
  let q := bank300 u
  refine ⟨?_,?_,by change 4464 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*982≤3200; decide)
      (by change 3200+982≤4464+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*982) 982=6*997767489781760 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 997767489781760
    omega
  · change P1_7_1.groupedPoleMoment 4464 982≤11036007960531
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank301 (u : ℕ) : P3_7_1.BankOK (bank301 u) := by
  let q := bank301 u
  refine ⟨?_,?_,by change 4464 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1008≤3200; decide)
      (by change 3200+1008≤4464+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*1008) 1008=6*1017717693874176 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1017717693874176
    omega
  · change P1_7_1.groupedPoleMoment 4464 1008≤11262426748352
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank302 (u : ℕ) : P3_7_1.BankOK (bank302 u) := by
  let q := bank302 u
  refine ⟨?_,?_,by change 4465 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*947≤3200; decide)
      (by change 3200+947≤4465+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*947) 947=6*970564165959680 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 970564165959680
    omega
  · change P1_7_1.groupedPoleMoment 4465 947≤10735676910569
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank303 (u : ℕ) : P3_7_1.BankOK (bank303 u) := by
  let q := bank303 u
  refine ⟨?_,?_,by change 4465 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*963≤3200; decide)
      (by change 3200+963≤4465+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*963) 963=6*983050615259136 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 983050615259136
    omega
  · change P1_7_1.groupedPoleMoment 4465 963≤10877088344236
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank304 (u : ℕ) : P3_7_1.BankOK (bank304 u) := by
  let q := bank304 u
  refine ⟨?_,?_,by change 4465 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*982≤3200; decide)
      (by change 3200+982≤4465+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3200-2*982) 982=6*997767489781760 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 997767489781760
    omega
  · change P1_7_1.groupedPoleMoment 4465 982≤11043969901736
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank305 (u : ℕ) : P3_7_1.BankOK (bank305 u) := by
  let q := bank305 u
  refine ⟨?_,?_,by change 5504 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1244≤3950; decide)
      (by change 3950+1244≤5504+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1244) 1244=6*1913299978158080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1913299978158080
    omega
  · change P1_7_1.groupedPoleMoment 5504 1244≤26038250013848
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank306 (u : ℕ) : P3_7_1.BankOK (bank306 u) := by
  let q := bank306 u
  refine ⟨?_,?_,by change 5507 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1213≤3950; decide)
      (by change 3950+1213≤5507+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1877062482395136
    omega
  · change P1_7_1.groupedPoleMoment 5507 1213≤25577387039299
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank307 (u : ℕ) : P3_7_1.BankOK (bank307 u) := by
  let q := bank307 u
  refine ⟨?_,?_,by change 5507 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1244≤3950; decide)
      (by change 3950+1244≤5507+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1244) 1244=6*1913299978158080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1913299978158080
    omega
  · change P1_7_1.groupedPoleMoment 5507 1244≤26084011577468
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank308 (u : ℕ) : P3_7_1.BankOK (bank308 u) := by
  let q := bank308 u
  refine ⟨?_,?_,by change 5509 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1213≤3950; decide)
      (by change 3950+1213≤5509+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1877062482395136
    omega
  · change P1_7_1.groupedPoleMoment 5509 1213≤25607310424524
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank309 (u : ℕ) : P3_7_1.BankOK (bank309 u) := by
  let q := bank309 u
  refine ⟨?_,?_,by change 5510 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1189≤3950; decide)
      (by change 3950+1189≤5510+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189=6*1848744952463360 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1848744952463360
    omega
  · change P1_7_1.groupedPoleMoment 5510 1189≤25226292539926
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank310 (u : ℕ) : P3_7_1.BankOK (bank310 u) := by
  let q := bank310 u
  refine ⟨?_,?_,by change 5510 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1213≤3950; decide)
      (by change 3950+1213≤5510+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1877062482395136
    omega
  · change P1_7_1.groupedPoleMoment 5510 1213≤25622281045803
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank311 (u : ℕ) : P3_7_1.BankOK (bank311 u) := by
  let q := bank311 u
  refine ⟨?_,?_,by change 5510 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1244≤3950; decide)
      (by change 3950+1244≤5510+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1244) 1244=6*1913299978158080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1913299978158080
    omega
  · change P1_7_1.groupedPoleMoment 5510 1244≤26129827888718
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank312 (u : ℕ) : P3_7_1.BankOK (bank312 u) := by
  let q := bank312 u
  refine ⟨?_,?_,by change 5511 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1189≤3950; decide)
      (by change 3950+1189≤5511+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189=6*1848744952463360 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1848744952463360
    omega
  · change P1_7_1.groupedPoleMoment 5511 1189≤25241028863276
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank313 (u : ℕ) : P3_7_1.BankOK (bank313 u) := by
  let q := bank313 u
  refine ⟨?_,?_,by change 5511 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1213≤3950; decide)
      (by change 3950+1213≤5511+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1877062482395136
    omega
  · change P1_7_1.groupedPoleMoment 5511 1213≤25637257621145
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank314 (u : ℕ) : P3_7_1.BankOK (bank314 u) := by
  let q := bank314 u
  refine ⟨?_,?_,by change 5512 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1169≤3950; decide)
      (by change 3950+1169≤5512+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1169) 1169=6*1824966114017280 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1824966114017280
    omega
  · change P1_7_1.groupedPoleMoment 5512 1169≤24923274283249
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank315 (u : ℕ) : P3_7_1.BankOK (bank315 u) := by
  let q := bank315 u
  refine ⟨?_,?_,by change 5512 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1189≤3950; decide)
      (by change 3950+1189≤5512+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1189) 1189=6*1848744952463360 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1848744952463360
    omega
  · change P1_7_1.groupedPoleMoment 5512 1189≤25255771038451
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank316 (u : ℕ) : P3_7_1.BankOK (bank316 u) := by
  let q := bank316 u
  refine ⟨?_,?_,by change 5512 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1213≤3950; decide)
      (by change 3950+1213≤5512+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (3950-2*1213) 1213=6*1877062482395136 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 1877062482395136
    omega
  · change P1_7_1.groupedPoleMoment 5512 1213≤25652240151764
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank317 (u : ℕ) : P3_7_1.BankOK (bank317 u) := by
  let q := bank317 u
  refine ⟨?_,?_,by change 6690 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6690+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3367547627110400
    omega
  · change P1_7_1.groupedPoleMoment 6690 1474≤55703383755931
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank318 (u : ℕ) : P3_7_1.BankOK (bank318 u) := by
  let q := bank318 u
  refine ⟨?_,?_,by change 6690 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6690+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3433136573644800
    omega
  · change P1_7_1.groupedPoleMoment 6690 1512≤56816483122989
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank319 (u : ℕ) : P3_7_1.BankOK (bank319 u) := by
  let q := bank319 u
  refine ⟨?_,?_,by change 6692 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6692+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3367547627110400
    omega
  · change P1_7_1.groupedPoleMoment 6692 1474≤55757027345056
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank320 (u : ℕ) : P3_7_1.BankOK (bank320 u) := by
  let q := bank320 u
  refine ⟨?_,?_,by change 6692 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6692+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3433136573644800
    omega
  · change P1_7_1.groupedPoleMoment 6692 1512≤56871238465897
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank321 (u : ℕ) : P3_7_1.BankOK (bank321 u) := by
  let q := bank321 u
  refine ⟨?_,?_,by change 6694 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1445≤4800; decide)
      (by change 4800+1445≤6694+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1445) 1445=6*3317023033262080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3317023033262080
    omega
  · change P1_7_1.groupedPoleMoment 6694 1445≤54952917346103
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank322 (u : ℕ) : P3_7_1.BankOK (bank322 u) := by
  let q := bank322 u
  refine ⟨?_,?_,by change 6694 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6694+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3367547627110400
    omega
  · change P1_7_1.groupedPoleMoment 6694 1474≤55810706074581
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank323 (u : ℕ) : P3_7_1.BankOK (bank323 u) := by
  let q := bank323 u
  refine ⟨?_,?_,by change 6694 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6694+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3433136573644800
    omega
  · change P1_7_1.groupedPoleMoment 6694 1512≤56926029739529
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank324 (u : ℕ) : P3_7_1.BankOK (bank324 u) := by
  let q := bank324 u
  refine ⟨?_,?_,by change 6695 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6695+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3367547627110400
    omega
  · change P1_7_1.groupedPoleMoment 6695 1474≤55837558620681
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank325 (u : ℕ) : P3_7_1.BankOK (bank325 u) := by
  let q := bank325 u
  refine ⟨?_,?_,by change 6695 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6695+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3433136573644800
    omega
  · change P1_7_1.groupedPoleMoment 6695 1512≤56953438854149
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank326 (u : ℕ) : P3_7_1.BankOK (bank326 u) := by
  let q := bank326 u
  refine ⟨?_,?_,by change 6696 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6696+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3367547627110400
    omega
  · change P1_7_1.groupedPoleMoment 6696 1474≤55864419956306
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank327 (u : ℕ) : P3_7_1.BankOK (bank327 u) := by
  let q := bank327 u
  refine ⟨?_,?_,by change 6696 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6696+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3433136573644800
    omega
  · change P1_7_1.groupedPoleMoment 6696 1512≤56980856955989
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank328 (u : ℕ) : P3_7_1.BankOK (bank328 u) := by
  let q := bank328 u
  refine ⟨?_,?_,by change 6697 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1445≤4800; decide)
      (by change 4800+1445≤6697+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1445) 1445=6*3317023033262080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3317023033262080
    omega
  · change P1_7_1.groupedPoleMoment 6697 1445≤55032215749682
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank329 (u : ℕ) : P3_7_1.BankOK (bank329 u) := by
  let q := bank329 u
  refine ⟨?_,?_,by change 6697 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6697+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3367547627110400
    omega
  · change P1_7_1.groupedPoleMoment 6697 1474≤55891290082931
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank330 (u : ℕ) : P3_7_1.BankOK (bank330 u) := by
  let q := bank330 u
  refine ⟨?_,?_,by change 6697 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1512≤4800; decide)
      (by change 4800+1512≤6697+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1512) 1512=6*3433136573644800 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3433136573644800
    omega
  · change P1_7_1.groupedPoleMoment 6697 1512≤57008284046562
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank331 (u : ℕ) : P3_7_1.BankOK (bank331 u) := by
  let q := bank331 u
  refine ⟨?_,?_,by change 6698 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1421≤4800; decide)
      (by change 4800+1421≤6698+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1421) 1421=6*3274891856707584 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3274891856707584
    omega
  · change P1_7_1.groupedPoleMoment 6698 1421≤54342858960622
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank332 (u : ℕ) : P3_7_1.BankOK (bank332 u) := by
  let q := bank332 u
  refine ⟨?_,?_,by change 6698 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1445≤4800; decide)
      (by change 4800+1445≤6698+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1445) 1445=6*3317023033262080 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3317023033262080
    omega
  · change P1_7_1.groupedPoleMoment 6698 1445≤55058665830093
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank333 (u : ℕ) : P3_7_1.BankOK (bank333 u) := by
  let q := bank333 u
  refine ⟨?_,?_,by change 6698 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1474≤4800; decide)
      (by change 4800+1474≤6698+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (4800-2*1474) 1474=6*3367547627110400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 3367547627110400
    omega
  · change P1_7_1.groupedPoleMoment 6698 1474≤55918169002031
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank334 (u : ℕ) : P3_7_1.BankOK (bank334 u) := by
  let q := bank334 u
  refine ⟨?_,?_,by change 7835 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1720≤5620; decide)
      (by change 5620+1720≤7835+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5620-2*1720) 1720=6*5390441861611520 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5390441861611520
    omega
  · change P1_7_1.groupedPoleMoment 7835 1720≤104477286568219
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank335 (u : ℕ) : P3_7_1.BankOK (bank335 u) := by
  let q := bank335 u
  refine ⟨?_,?_,by change 7946 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1796≤5700; decide)
      (by change 5700+1796≤7946+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5749327563587584
    omega
  · change P1_7_1.groupedPoleMoment 7946 1796≤113058766636997
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank336 (u : ℕ) : P3_7_1.BankOK (bank336 u) := by
  let q := bank336 u
  refine ⟨?_,?_,by change 7948 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7948+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5637370734182400
    omega
  · change P1_7_1.groupedPoleMoment 7948 1750≤110890906752819
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank337 (u : ℕ) : P3_7_1.BankOK (bank337 u) := by
  let q := bank337 u
  refine ⟨?_,?_,by change 7948 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1796≤5700; decide)
      (by change 5700+1796≤7948+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5749327563587584
    omega
  · change P1_7_1.groupedPoleMoment 7948 1796≤113150499898987
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank338 (u : ℕ) : P3_7_1.BankOK (bank338 u) := by
  let q := bank338 u
  refine ⟨?_,?_,by change 7950 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7950+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5637370734182400
    omega
  · change P1_7_1.groupedPoleMoment 7950 1750≤110980791054694
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank339 (u : ℕ) : P3_7_1.BankOK (bank339 u) := by
  let q := bank339 u
  refine ⟨?_,?_,by change 7950 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1796≤5700; decide)
      (by change 5700+1796≤7950+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5749327563587584
    omega
  · change P1_7_1.groupedPoleMoment 7950 1796≤113242283843565
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank340 (u : ℕ) : P3_7_1.BankOK (bank340 u) := by
  let q := bank340 u
  refine ⟨?_,?_,by change 7951 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7951+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5637370734182400
    omega
  · change P1_7_1.groupedPoleMoment 7951 1750≤111025751789870
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank341 (u : ℕ) : P3_7_1.BankOK (bank341 u) := by
  let q := bank341 u
  refine ⟨?_,?_,by change 7951 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1796≤5700; decide)
      (by change 5700+1796≤7951+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5749327563587584
    omega
  · change P1_7_1.groupedPoleMoment 7951 1796≤113288194826317
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank342 (u : ℕ) : P3_7_1.BankOK (bank342 u) := by
  let q := bank342 u
  refine ⟨?_,?_,by change 7952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1716≤5700; decide)
      (by change 5700+1716≤7952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716=6*5553838907981824 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5553838907981824
    omega
  · change P1_7_1.groupedPoleMoment 7952 1716≤109384694947514
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank343 (u : ℕ) : P3_7_1.BankOK (bank343 u) := by
  let q := bank343 u
  refine ⟨?_,?_,by change 7952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5637370734182400
    omega
  · change P1_7_1.groupedPoleMoment 7952 1750≤111070724916873
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank344 (u : ℕ) : P3_7_1.BankOK (bank344 u) := by
  let q := bank344 u
  refine ⟨?_,?_,by change 7952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1796≤5700; decide)
      (by change 5700+1796≤7952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1796) 1796=6*5749327563587584 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5749327563587584
    omega
  · change P1_7_1.groupedPoleMoment 7952 1796≤113334118485107
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank345 (u : ℕ) : P3_7_1.BankOK (bank345 u) := by
  let q := bank345 u
  refine ⟨?_,?_,by change 7953 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1716≤5700; decide)
      (by change 5700+1716≤7953+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716=6*5553838907981824 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5553838907981824
    omega
  · change P1_7_1.groupedPoleMoment 7953 1716≤109428971647179
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank346 (u : ℕ) : P3_7_1.BankOK (bank346 u) := by
  let q := bank346 u
  refine ⟨?_,?_,by change 7953 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7953+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5637370734182400
    omega
  · change P1_7_1.groupedPoleMoment 7953 1750≤111115710437454
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank347 (u : ℕ) : P3_7_1.BankOK (bank347 u) := by
  let q := bank347 u
  refine ⟨?_,?_,by change 7954 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1716≤5700; decide)
      (by change 5700+1716≤7954+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1716) 1716=6*5553838907981824 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5553838907981824
    omega
  · change P1_7_1.groupedPoleMoment 7954 1716≤109473260530676
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank348 (u : ℕ) : P3_7_1.BankOK (bank348 u) := by
  let q := bank348 u
  refine ⟨?_,?_,by change 7954 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*1750≤5700; decide)
      (by change 5700+1750≤7954+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (5700-2*1750) 1750=6*5637370734182400 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 5637370734182400
    omega
  · change P1_7_1.groupedPoleMoment 7954 1750≤111160708353364
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank349 (u : ℕ) : P3_7_1.BankOK (bank349 u) := by
  let q := bank349 u
  refine ⟨?_,?_,by change 9621 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9621+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9997036108906496
    omega
  · change P1_7_1.groupedPoleMoment 9621 2118≤238016971510476
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank350 (u : ℕ) : P3_7_1.BankOK (bank350 u) := by
  let q := bank350 u
  refine ⟨?_,?_,by change 9621 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2174≤6900; decide)
      (by change 6900+2174≤9621+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174=6*10196763128627200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 10196763128627200
    omega
  · change P1_7_1.groupedPoleMoment 9621 2174≤242895948111878
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank351 (u : ℕ) : P3_7_1.BankOK (bank351 u) := by
  let q := bank351 u
  refine ⟨?_,?_,by change 9623 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9623+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9997036108906496
    omega
  · change P1_7_1.groupedPoleMoment 9623 2118≤238176347849000
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank352 (u : ℕ) : P3_7_1.BankOK (bank352 u) := by
  let q := bank352 u
  refine ⟨?_,?_,by change 9623 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2174≤6900; decide)
      (by change 6900+2174≤9623+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174=6*10196763128627200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 10196763128627200
    omega
  · change P1_7_1.groupedPoleMoment 9623 2174≤243058712908678
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank353 (u : ℕ) : P3_7_1.BankOK (bank353 u) := by
  let q := bank353 u
  refine ⟨?_,?_,by change 9625 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9625+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9997036108906496
    omega
  · change P1_7_1.groupedPoleMoment 9625 2118≤238335796784464
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank354 (u : ℕ) : P3_7_1.BankOK (bank354 u) := by
  let q := bank354 u
  refine ⟨?_,?_,by change 9625 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2174≤6900; decide)
      (by change 6900+2174≤9625+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2174) 2174=6*10196763128627200 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 10196763128627200
    omega
  · change P1_7_1.groupedPoleMoment 9625 2174≤243221551977378
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank355 (u : ℕ) : P3_7_1.BankOK (bank355 u) := by
  let q := bank355 u
  refine ⟨?_,?_,by change 9626 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2077≤6900; decide)
      (by change 6900+2077≤9626+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077=6*9849424459857920 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9849424459857920
    omega
  · change P1_7_1.groupedPoleMoment 9626 2077≤234809190715807
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank356 (u : ℕ) : P3_7_1.BankOK (bank356 u) := by
  let q := bank356 u
  refine ⟨?_,?_,by change 9626 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9626+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9997036108906496
    omega
  · change P1_7_1.groupedPoleMoment 9626 2118≤238415548481346
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank357 (u : ℕ) : P3_7_1.BankOK (bank357 u) := by
  let q := bank357 u
  refine ⟨?_,?_,by change 9627 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9627+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9997036108906496
    omega
  · change P1_7_1.groupedPoleMoment 9627 2118≤238495318333820
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank358 (u : ℕ) : P3_7_1.BankOK (bank358 u) := by
  let q := bank358 u
  refine ⟨?_,?_,by change 9628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2042≤6900; decide)
      (by change 6900+2042≤9628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2042) 2042=6*9722458861731840 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9722458861731840
    omega
  · change P1_7_1.groupedPoleMoment 9628 2042≤231866079487253
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank359 (u : ℕ) : P3_7_1.BankOK (bank359 u) := by
  let q := bank359 u
  refine ⟨?_,?_,by change 9628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2077≤6900; decide)
      (by change 6900+2077≤9628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077=6*9849424459857920 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9849424459857920
    omega
  · change P1_7_1.groupedPoleMoment 9628 2077≤234966243278304
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank360 (u : ℕ) : P3_7_1.BankOK (bank360 u) := by
  let q := bank360 u
  refine ⟨?_,?_,by change 9628 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2118≤6900; decide)
      (by change 6900+2118≤9628+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9997036108906496
    omega
  · change P1_7_1.groupedPoleMoment 9628 2118≤238575106344005
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank361 (u : ℕ) : P3_7_1.BankOK (bank361 u) := by
  let q := bank361 u
  refine ⟨?_,?_,by change 9629 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2077≤6900; decide)
      (by change 6900+2077≤9629+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077=6*9849424459857920 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 9849424459857920
    omega
  · change P1_7_1.groupedPoleMoment 9629 2077≤235044796335102
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank362 (u : ℕ) : P3_7_1.BankOK (bank362 u) := by
  let q := bank362 u
  refine ⟨?_,?_,by change 11575 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11575+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17399709518790656
    omega
  · change P1_7_1.groupedPoleMoment 11575 2548≤498569901356632
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank363 (u : ℕ) : P3_7_1.BankOK (bank363 u) := by
  let q := bank363 u
  refine ⟨?_,?_,by change 11575 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2615≤8300; decide)
      (by change 8300+2615≤11575+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17745461310914560
    omega
  · change P1_7_1.groupedPoleMoment 11575 2615≤508734991702659
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank364 (u : ℕ) : P3_7_1.BankOK (bank364 u) := by
  let q := bank364 u
  refine ⟨?_,?_,by change 11577 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2498≤8300; decide)
      (by change 8300+2498≤11577+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17139238515245056
    omega
  · change P1_7_1.groupedPoleMoment 11577 2498≤491197457313663
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank365 (u : ℕ) : P3_7_1.BankOK (bank365 u) := by
  let q := bank365 u
  refine ⟨?_,?_,by change 11577 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11577+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17399709518790656
    omega
  · change P1_7_1.groupedPoleMoment 11577 2548≤498847383098023
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank366 (u : ℕ) : P3_7_1.BankOK (bank366 u) := by
  let q := bank366 u
  refine ⟨?_,?_,by change 11577 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2615≤8300; decide)
      (by change 8300+2615≤11577+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17745461310914560
    omega
  · change P1_7_1.groupedPoleMoment 11577 2615≤509018341309343
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank367 (u : ℕ) : P3_7_1.BankOK (bank367 u) := by
  let q := bank367 u
  refine ⟨?_,?_,by change 11579 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2498≤8300; decide)
      (by change 8300+2498≤11579+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17139238515245056
    omega
  · change P1_7_1.groupedPoleMoment 11579 2498≤491470625461013
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank368 (u : ℕ) : P3_7_1.BankOK (bank368 u) := by
  let q := bank368 u
  refine ⟨?_,?_,by change 11579 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11579+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17399709518790656
    omega
  · change P1_7_1.groupedPoleMoment 11579 2548≤499124969898998
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank369 (u : ℕ) : P3_7_1.BankOK (bank369 u) := by
  let q := bank369 u
  refine ⟨?_,?_,by change 11579 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2615≤8300; decide)
      (by change 8300+2615≤11579+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17745461310914560
    omega
  · change P1_7_1.groupedPoleMoment 11579 2615≤509301798386539
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank370 (u : ℕ) : P3_7_1.BankOK (bank370 u) := by
  let q := bank370 u
  refine ⟨?_,?_,by change 11580 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11580+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17399709518790656
    omega
  · change P1_7_1.groupedPoleMoment 11580 2548≤499263802703202
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank371 (u : ℕ) : P3_7_1.BankOK (bank371 u) := by
  let q := bank371 u
  refine ⟨?_,?_,by change 11581 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2498≤8300; decide)
      (by change 8300+2498≤11581+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17139238515245056
    omega
  · change P1_7_1.groupedPoleMoment 11581 2498≤491743896877039
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank372 (u : ℕ) : P3_7_1.BankOK (bank372 u) := by
  let q := bank372 u
  refine ⟨?_,?_,by change 11581 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11581+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17399709518790656
    omega
  · change P1_7_1.groupedPoleMoment 11581 2548≤499402661779949
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank373 (u : ℕ) : P3_7_1.BankOK (bank373 u) := by
  let q := bank373 u
  refine ⟨?_,?_,by change 11582 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2498≤8300; decide)
      (by change 8300+2498≤11582+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17139238515245056
    omega
  · change P1_7_1.groupedPoleMoment 11582 2498≤491880571317053
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank374 (u : ℕ) : P3_7_1.BankOK (bank374 u) := by
  let q := bank374 u
  refine ⟨?_,?_,by change 11582 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*2548≤8300; decide)
      (by change 8300+2548≤11582+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 17399709518790656
    omega
  · change P1_7_1.groupedPoleMoment 11582 2548≤499541547131788
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank375 (u : ℕ) : P3_7_1.BankOK (bank375 u) := by
  let q := bank375 u
  refine ⟨?_,?_,by change 13948 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13948+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 30428373265940480
    omega
  · change P1_7_1.groupedPoleMoment 13948 3070≤1050983571587703
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank376 (u : ℕ) : P3_7_1.BankOK (bank376 u) := by
  let q := bank376 u
  refine ⟨?_,?_,by change 13948 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3150≤10000; decide)
      (by change 10000+3150≤13948+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 31027650042265600
    omega
  · change P1_7_1.groupedPoleMoment 13948 3150≤1072221490229155
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank377 (u : ℕ) : P3_7_1.BankOK (bank377 u) := by
  let q := bank377 u
  refine ⟨?_,?_,by change 13950 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13950+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 30428373265940480
    omega
  · change P1_7_1.groupedPoleMoment 13950 3070≤1051468979452278
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank378 (u : ℕ) : P3_7_1.BankOK (bank378 u) := by
  let q := bank378 u
  refine ⟨?_,?_,by change 13950 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3150≤10000; decide)
      (by change 10000+3150≤13950+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 31027650042265600
    omega
  · change P1_7_1.groupedPoleMoment 13950 3150≤1072717072025530
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank379 (u : ℕ) : P3_7_1.BankOK (bank379 u) := by
  let q := bank379 u
  refine ⟨?_,?_,by change 13952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3010≤10000; decide)
      (by change 10000+3010≤13952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 29974681586237440
    omega
  · change P1_7_1.groupedPoleMoment 13952 3010≤1035886358306578
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank380 (u : ℕ) : P3_7_1.BankOK (bank380 u) := by
  let q := bank380 u
  refine ⟨?_,?_,by change 13952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 30428373265940480
    omega
  · change P1_7_1.groupedPoleMoment 13952 3070≤1051954539834997
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank381 (u : ℕ) : P3_7_1.BankOK (bank381 u) := by
  let q := bank381 u
  refine ⟨?_,?_,by change 13952 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3150≤10000; decide)
      (by change 10000+3150≤13952+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 31027650042265600
    omega
  · change P1_7_1.groupedPoleMoment 13952 3150≤1073212809809009
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank382 (u : ℕ) : P3_7_1.BankOK (bank382 u) := by
  let q := bank382 u
  refine ⟨?_,?_,by change 13953 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3010≤10000; decide)
      (by change 10000+3010≤13953+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 29974681586237440
    omega
  · change P1_7_1.groupedPoleMoment 13953 3010≤1036125345444439
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank383 (u : ℕ) : P3_7_1.BankOK (bank383 u) := by
  let q := bank383 u
  refine ⟨?_,?_,by change 13953 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13953+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 30428373265940480
    omega
  · change P1_7_1.groupedPoleMoment 13953 3070≤1052197377228338
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank384 (u : ℕ) : P3_7_1.BankOK (bank384 u) := by
  let q := bank384 u
  refine ⟨?_,?_,by change 13954 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3010≤10000; decide)
      (by change 10000+3010≤13954+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 29974681586237440
    omega
  · change P1_7_1.groupedPoleMoment 13954 3010≤1036364370066239
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank385 (u : ℕ) : P3_7_1.BankOK (bank385 u) := by
  let q := bank385 u
  refine ⟨?_,?_,by change 13954 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13954+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 30428373265940480
    omega
  · change P1_7_1.groupedPoleMoment 13954 3070≤1052440252760428
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank386 (u : ℕ) : P3_7_1.BankOK (bank386 u) := by
  let q := bank386 u
  refine ⟨?_,?_,by change 13955 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3010≤10000; decide)
      (by change 10000+3010≤13955+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 29974681586237440
    omega
  · change P1_7_1.groupedPoleMoment 13955 3010≤1036603432174989
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

theorem rank387 (u : ℕ) : P3_7_1.BankOK (bank387 u) := by
  let q := bank387 u
  refine ⟨?_,?_,by change 13955 < K1.p; decide⟩
  · have rank := P1_7_1_2.six_nodeRows q.shape (by change 2*3070≤10000; decide)
      (by change 10000+3070≤13955+1; decide)
    have nodes : 262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480 := by decide +kernel
    rw [nodes] at rank
    change P1_7_1.nodeRows q.shape = 30428373265940480
    omega
  · change P1_7_1.groupedPoleMoment 13955 3070≤1052683166434338
    exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

end Checkpoint.EarlyJoinRanks
end Merged_CP_EarlyJoinRanks

-- merge9 module CP_Batch_EarlyJoinPhysical25_5673eb15710fc552
section Merged_CP_Batch_EarlyJoinPhysical25_5673eb15710fc552

/- Transported from Checkpoint.EarlyJoinPhysical25. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1125 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,2,3,1,385979,41⟩

theorem cover1125 : Cover (Triangular src1125) 2411 2334 [2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1126 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,3,3,1,385979,41⟩

theorem cover1126 : Cover (Triangular src1126) 2411 2334 [2346, 2388, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1127 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,4,3,1,385979,41⟩

theorem cover1127 : Cover (Triangular src1127) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1128 : Request := ⟨⟨⟨560,781,176,6858⟩,5482316038144,10627925923⟩,6,3,1,385979,41⟩

theorem cover1128 : Cover (Triangular src1128) 2411 2334 [2342, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1129 : Request := ⟨⟨⟨690,962,217,8679⟩,10244384358400,24434817260⟩,10,3,1,385979,41⟩

theorem cover1129 : Cover (Triangular src1129) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1130 : Request := ⟨⟨⟨1000,1395,307,9763⟩,30557599170560,105715278267⟩,16,3,1,385979,41⟩

theorem cover1130 : Cover (Triangular src1130) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1131 : Request := ⟨⟨⟨1450,2022,457,17590⟩,94890063298560,475487789910⟩,32,3,1,385979,41⟩

theorem cover1131 : Cover (Triangular src1131) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1134 : Request := ⟨⟨⟨2600,3626,798,31694⟩,535425056505856,4807957255301⟩,65,3,1,385979,41⟩

theorem cover1134 : Cover (Triangular src1134) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1135 : Request := ⟨⟨⟨6900,9623,2174,81311⟩,10196763128627200,243058712908678⟩,190,3,1,385979,41⟩

theorem cover1135 : Cover (Triangular src1135) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1164 : Request := ⟨⟨⟨556,772,170,4563⟩,5255817068544,9968090926⟩,10,3,2,421606,52⟩

theorem cover1164 : Cover (Triangular src1164) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1165 : Request := ⟨⟨⟨556,772,170,5104⟩,5255817068544,9968090926⟩,10,3,2,424744,42⟩

theorem cover1165 : Cover (Triangular src1165) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1166 : Request := ⟨⟨⟨556,772,170,5157⟩,5255817068544,9968090926⟩,10,3,2,432343,41⟩

theorem cover1166 : Cover (Triangular src1166) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1167 : Request := ⟨⟨⟨556,772,170,5222⟩,5255817068544,9968090926⟩,10,3,2,432577,40⟩

theorem cover1167 : Cover (Triangular src1167) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1168 : Request := ⟨⟨⟨556,772,170,5289⟩,5255817068544,9968090926⟩,10,3,2,432805,39⟩

theorem cover1168 : Cover (Triangular src1168) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1169 : Request := ⟨⟨⟨556,772,170,5358⟩,5255817068544,9968090926⟩,10,3,2,433027,38⟩

theorem cover1169 : Cover (Triangular src1169) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1170 : Request := ⟨⟨⟨556,772,170,5428⟩,5255817068544,9968090926⟩,10,3,2,433244,37⟩

theorem cover1170 : Cover (Triangular src1170) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1171 : Request := ⟨⟨⟨556,772,170,5500⟩,5255817068544,9968090926⟩,10,3,2,433454,36⟩

theorem cover1171 : Cover (Triangular src1171) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1172 : Request := ⟨⟨⟨556,772,170,5573⟩,5255817068544,9968090926⟩,10,3,2,433658,35⟩

theorem cover1172 : Cover (Triangular src1172) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1173 : Request := ⟨⟨⟨556,772,170,5648⟩,5255817068544,9968090926⟩,10,3,2,433856,34⟩

theorem cover1173 : Cover (Triangular src1173) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1174 : Request := ⟨⟨⟨556,772,170,5725⟩,5255817068544,9968090926⟩,10,3,2,434049,33⟩

theorem cover1174 : Cover (Triangular src1174) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1175 : Request := ⟨⟨⟨556,772,170,5803⟩,5255817068544,9968090926⟩,10,3,2,434235,32⟩

theorem cover1175 : Cover (Triangular src1175) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1176 : Request := ⟨⟨⟨556,772,170,5882⟩,5255817068544,9968090926⟩,10,3,2,434416,31⟩

theorem cover1176 : Cover (Triangular src1176) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1177 : Request := ⟨⟨⟨556,772,170,5963⟩,5255817068544,9968090926⟩,10,3,2,434591,30⟩

theorem cover1177 : Cover (Triangular src1177) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1178 : Request := ⟨⟨⟨556,772,170,6045⟩,5255817068544,9968090926⟩,10,3,2,434759,29⟩

theorem cover1178 : Cover (Triangular src1178) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1179 : Request := ⟨⟨⟨556,772,170,6129⟩,5255817068544,9968090926⟩,10,3,2,434922,28⟩

theorem cover1179 : Cover (Triangular src1179) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1180 : Request := ⟨⟨⟨556,772,170,6214⟩,5255817068544,9968090926⟩,10,3,2,435079,27⟩

theorem cover1180 : Cover (Triangular src1180) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1181 : Request := ⟨⟨⟨556,772,170,6301⟩,5255817068544,9968090926⟩,10,3,2,435230,26⟩

theorem cover1181 : Cover (Triangular src1181) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1182 : Request := ⟨⟨⟨556,772,170,6389⟩,5255817068544,9968090926⟩,10,3,2,435375,25⟩

theorem cover1182 : Cover (Triangular src1182) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1183 : Request := ⟨⟨⟨556,772,170,6477⟩,5255817068544,9968090926⟩,10,3,2,435514,24⟩

theorem cover1183 : Cover (Triangular src1183) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1184 : Request := ⟨⟨⟨556,772,170,6567⟩,5255817068544,9968090926⟩,10,3,2,435648,23⟩

theorem cover1184 : Cover (Triangular src1184) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1185 : Request := ⟨⟨⟨556,772,170,6658⟩,5255817068544,9968090926⟩,10,3,2,435775,22⟩

theorem cover1185 : Cover (Triangular src1185) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1186 : Request := ⟨⟨⟨556,772,170,6751⟩,5255817068544,9968090926⟩,10,3,2,435896,21⟩

theorem cover1186 : Cover (Triangular src1186) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1187 : Request := ⟨⟨⟨556,772,170,6844⟩,5255817068544,9968090926⟩,10,3,2,436012,20⟩

theorem cover1187 : Cover (Triangular src1187) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1188 : Request := ⟨⟨⟨556,772,170,6939⟩,5255817068544,9968090926⟩,10,3,2,436121,19⟩

theorem cover1188 : Cover (Triangular src1188) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1189 : Request := ⟨⟨⟨556,772,170,7034⟩,5255817068544,9968090926⟩,10,3,2,436225,18⟩

theorem cover1189 : Cover (Triangular src1189) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical30. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1354 : Request := ⟨⟨⟨3200,4462,982,35655⟩,997767489781760,11020095796464⟩,110,4,1,514639,49⟩

theorem cover1354 : Cover (Triangular src1354) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1355 : Request := ⟨⟨⟨3950,5507,1213,50764⟩,1877062482395136,25577387039299⟩,145,4,1,514639,49⟩

theorem cover1355 : Cover (Triangular src1355) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1356 : Request := ⟨⟨⟨5700,7948,1750,57109⟩,5637370734182400,110890906752819⟩,190,4,1,514639,49⟩

theorem cover1356 : Cover (Triangular src1356) 2411 2334 [2346, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1357 : Request := ⟨⟨⟨6900,9621,2174,72277⟩,10196763128627200,242895948111878⟩,245,4,1,514639,49⟩

theorem cover1357 : Cover (Triangular src1357) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1358 : Request := ⟨⟨⟨275,383,87,2674⟩,658033868800,625236061⟩,0,4,1,514639,53⟩

theorem cover1358 : Cover (Triangular src1358) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1359 : Request := ⟨⟨⟨325,453,98,3008⟩,1045036793856,1174588250⟩,1,4,1,514639,53⟩

theorem cover1359 : Cover (Triangular src1359) 2411 2334 [2353, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1360 : Request := ⟨⟨⟨325,453,98,3384⟩,1045036793856,1174588250⟩,2,4,1,514639,53⟩

theorem cover1360 : Cover (Triangular src1360) 2411 2334 [2347, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1361 : Request := ⟨⟨⟨325,453,102,3807⟩,1076928184320,1211360939⟩,3,4,1,514639,53⟩

theorem cover1361 : Cover (Triangular src1361) 2411 2334 [2351, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1362 : Request := ⟨⟨⟨400,558,123,3807⟩,1971918995456,2734096379⟩,4,4,1,514639,53⟩

theorem cover1362 : Cover (Triangular src1362) 2411 2334 [2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1363 : Request := ⟨⟨⟨400,558,123,4817⟩,1971918995456,2734096379⟩,6,4,1,514639,53⟩

theorem cover1363 : Cover (Triangular src1363) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1364 : Request := ⟨⟨⟨470,655,148,4817⟩,3250957582336,5279398867⟩,8,4,1,514639,53⟩

theorem cover1364 : Cover (Triangular src1364) 2411 2334 [2346, 2389, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1365 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,16,4,1,514639,53⟩

theorem cover1365 : Cover (Triangular src1365) 2411 2334 [2339, 2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1366 : Request := ⟨⟨⟨1000,1394,307,13899⟩,30557599170560,105471636407⟩,32,4,1,514639,53⟩

theorem cover1366 : Cover (Triangular src1366) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1367 : Request := ⟨⟨⟨1450,2022,457,17590⟩,94890063298560,475487789910⟩,50,4,1,514639,53⟩

theorem cover1367 : Cover (Triangular src1367) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1368 : Request := ⟨⟨⟨4800,6692,1512,57109⟩,3433136573644800,56871238465897⟩,190,4,1,514639,53⟩

theorem cover1368 : Cover (Triangular src1368) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1387 : Request := ⟨⟨⟨556,772,170,8174⟩,5255817068544,9968090926⟩,10,4,2,514638,2⟩

theorem cover1387 : Cover (Triangular src1387) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1388 : Request := ⟨⟨⟨556,772,170,8077⟩,5255817068544,9968090926⟩,10,4,2,514638,3⟩

theorem cover1388 : Cover (Triangular src1388) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1389 : Request := ⟨⟨⟨556,772,170,7886⟩,5255817068544,9968090926⟩,10,4,2,514638,5⟩

theorem cover1389 : Cover (Triangular src1389) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1390 : Request := ⟨⟨⟨556,772,170,7790⟩,5255817068544,9968090926⟩,10,4,2,514638,6⟩

theorem cover1390 : Cover (Triangular src1390) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1391 : Request := ⟨⟨⟨556,772,170,7696⟩,5255817068544,9968090926⟩,10,4,2,514638,7⟩

theorem cover1391 : Cover (Triangular src1391) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1392 : Request := ⟨⟨⟨556,772,170,7602⟩,5255817068544,9968090926⟩,10,4,2,514638,8⟩

theorem cover1392 : Cover (Triangular src1392) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1393 : Request := ⟨⟨⟨556,772,170,7509⟩,5255817068544,9968090926⟩,10,4,2,514638,9⟩

theorem cover1393 : Cover (Triangular src1393) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1394 : Request := ⟨⟨⟨556,772,170,7416⟩,5255817068544,9968090926⟩,10,4,2,514638,10⟩

theorem cover1394 : Cover (Triangular src1394) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1395 : Request := ⟨⟨⟨556,772,170,7325⟩,5255817068544,9968090926⟩,10,4,2,514638,11⟩

theorem cover1395 : Cover (Triangular src1395) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1396 : Request := ⟨⟨⟨556,772,170,7233⟩,5255817068544,9968090926⟩,10,4,2,514638,12⟩

theorem cover1396 : Cover (Triangular src1396) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1397 : Request := ⟨⟨⟨556,772,170,7143⟩,5255817068544,9968090926⟩,10,4,2,514638,13⟩

theorem cover1397 : Cover (Triangular src1397) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1398 : Request := ⟨⟨⟨556,772,170,7053⟩,5255817068544,9968090926⟩,10,4,2,514638,14⟩

theorem cover1398 : Cover (Triangular src1398) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1399 : Request := ⟨⟨⟨556,772,170,6964⟩,5255817068544,9968090926⟩,10,4,2,514638,15⟩

theorem cover1399 : Cover (Triangular src1399) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1400 : Request := ⟨⟨⟨556,772,170,6876⟩,5255817068544,9968090926⟩,10,4,2,514638,16⟩

theorem cover1400 : Cover (Triangular src1400) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1401 : Request := ⟨⟨⟨556,772,170,6789⟩,5255817068544,9968090926⟩,10,4,2,514638,17⟩

theorem cover1401 : Cover (Triangular src1401) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1402 : Request := ⟨⟨⟨556,772,170,6703⟩,5255817068544,9968090926⟩,10,4,2,514638,18⟩

theorem cover1402 : Cover (Triangular src1402) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1403 : Request := ⟨⟨⟨556,772,170,6617⟩,5255817068544,9968090926⟩,10,4,2,514638,19⟩

theorem cover1403 : Cover (Triangular src1403) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1404 : Request := ⟨⟨⟨556,772,170,6533⟩,5255817068544,9968090926⟩,10,4,2,514638,20⟩

theorem cover1404 : Cover (Triangular src1404) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1405 : Request := ⟨⟨⟨556,772,170,6449⟩,5255817068544,9968090926⟩,10,4,2,514638,21⟩

theorem cover1405 : Cover (Triangular src1405) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1406 : Request := ⟨⟨⟨556,772,170,6366⟩,5255817068544,9968090926⟩,10,4,2,514638,22⟩

theorem cover1406 : Cover (Triangular src1406) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical31. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1407 : Request := ⟨⟨⟨556,772,170,6285⟩,5255817068544,9968090926⟩,10,4,2,514638,23⟩

theorem cover1407 : Cover (Triangular src1407) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1408 : Request := ⟨⟨⟨556,772,170,6204⟩,5255817068544,9968090926⟩,10,4,2,514638,24⟩

theorem cover1408 : Cover (Triangular src1408) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1409 : Request := ⟨⟨⟨556,772,170,6124⟩,5255817068544,9968090926⟩,10,4,2,514638,25⟩

theorem cover1409 : Cover (Triangular src1409) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1410 : Request := ⟨⟨⟨556,772,170,6046⟩,5255817068544,9968090926⟩,10,4,2,514638,26⟩

theorem cover1410 : Cover (Triangular src1410) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1411 : Request := ⟨⟨⟨556,772,170,5969⟩,5255817068544,9968090926⟩,10,4,2,514638,27⟩

theorem cover1411 : Cover (Triangular src1411) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1412 : Request := ⟨⟨⟨556,772,170,5893⟩,5255817068544,9968090926⟩,10,4,2,514638,28⟩

theorem cover1412 : Cover (Triangular src1412) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1413 : Request := ⟨⟨⟨556,772,170,5818⟩,5255817068544,9968090926⟩,10,4,2,514638,29⟩

theorem cover1413 : Cover (Triangular src1413) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1414 : Request := ⟨⟨⟨556,772,170,5744⟩,5255817068544,9968090926⟩,10,4,2,514638,30⟩

theorem cover1414 : Cover (Triangular src1414) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1415 : Request := ⟨⟨⟨556,772,170,5671⟩,5255817068544,9968090926⟩,10,4,2,514638,31⟩

theorem cover1415 : Cover (Triangular src1415) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1416 : Request := ⟨⟨⟨556,772,170,5600⟩,5255817068544,9968090926⟩,10,4,2,514638,32⟩

theorem cover1416 : Cover (Triangular src1416) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1417 : Request := ⟨⟨⟨556,772,170,5530⟩,5255817068544,9968090926⟩,10,4,2,514638,33⟩

theorem cover1417 : Cover (Triangular src1417) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1418 : Request := ⟨⟨⟨556,772,170,5462⟩,5255817068544,9968090926⟩,10,4,2,514638,34⟩

theorem cover1418 : Cover (Triangular src1418) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1419 : Request := ⟨⟨⟨556,772,170,5395⟩,5255817068544,9968090926⟩,10,4,2,514638,35⟩

theorem cover1419 : Cover (Triangular src1419) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1420 : Request := ⟨⟨⟨556,772,170,5329⟩,5255817068544,9968090926⟩,10,4,2,514638,36⟩

theorem cover1420 : Cover (Triangular src1420) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1421 : Request := ⟨⟨⟨556,772,170,5265⟩,5255817068544,9968090926⟩,10,4,2,514638,37⟩

theorem cover1421 : Cover (Triangular src1421) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1422 : Request := ⟨⟨⟨556,772,170,5202⟩,5255817068544,9968090926⟩,10,4,2,514638,38⟩

theorem cover1422 : Cover (Triangular src1422) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1423 : Request := ⟨⟨⟨556,772,170,5140⟩,5255817068544,9968090926⟩,10,4,2,514638,39⟩

theorem cover1423 : Cover (Triangular src1423) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1424 : Request := ⟨⟨⟨556,772,170,5081⟩,5255817068544,9968090926⟩,10,4,2,514638,40⟩

theorem cover1424 : Cover (Triangular src1424) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1425 : Request := ⟨⟨⟨556,772,170,5022⟩,5255817068544,9968090926⟩,10,4,2,514638,41⟩

theorem cover1425 : Cover (Triangular src1425) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1426 : Request := ⟨⟨⟨556,772,170,4965⟩,5255817068544,9968090926⟩,10,4,2,514638,42⟩

theorem cover1426 : Cover (Triangular src1426) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1427 : Request := ⟨⟨⟨400,558,123,12355⟩,1971918995456,2734096379⟩,0,5,1,643299,1⟩

theorem cover1427 : Cover (Triangular src1427) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1428 : Request := ⟨⟨⟨470,655,141,13899⟩,3134317133824,5085275599⟩,1,5,1,643299,1⟩

theorem cover1428 : Cover (Triangular src1428) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1429 : Request := ⟨⟨⟨470,655,141,15636⟩,3134317133824,5085275599⟩,2,5,1,643299,1⟩

theorem cover1429 : Cover (Triangular src1429) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1430 : Request := ⟨⟨⟨560,781,169,17590⟩,5316921262080,10299257375⟩,4,5,1,643299,1⟩

theorem cover1430 : Cover (Triangular src1430) 2411 2334 [2350, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1431 : Request := ⟨⟨⟨690,962,212,22261⟩,10065769922560,23997864317⟩,8,5,1,643299,1⟩

theorem cover1431 : Cover (Triangular src1431) 2411 2334 [2351, 2407, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1432 : Request := ⟨⟨⟨1000,1395,301,28173⟩,30103476895744,104105680031⟩,13,5,1,643299,1⟩

theorem cover1432 : Cover (Triangular src1432) 2411 2334 [2350, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1433 : Request := ⟨⟨⟨1450,2022,445,40111⟩,92998964346880,465769321795⟩,25,5,1,643299,1⟩

theorem cover1433 : Cover (Triangular src1433) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1434 : Request := ⟨⟨⟨1450,2022,436,57109⟩,91566841790464,458421718666⟩,32,5,1,643299,1⟩

theorem cover1434 : Cover (Triangular src1434) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1435 : Request := ⟨⟨⟨2100,2929,645,57109⟩,282396798484480,2049139102608⟩,40,5,1,643299,1⟩

theorem cover1435 : Cover (Triangular src1435) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1438 : Request := ⟨⟨⟨8300,11577,2498,234698⟩,17139238515245056,491197457313663⟩,190,5,1,643299,1⟩

theorem cover1438 : Cover (Triangular src1438) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1439 : Request := ⟨⟨⟨400,558,120,12355⟩,1935519252480,2682384904⟩,0,5,1,643299,2⟩

theorem cover1439 : Cover (Triangular src1439) 2411 2334 [2344, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1440 : Request := ⟨⟨⟨400,558,123,13899⟩,1971918995456,2734096379⟩,1,5,1,643299,2⟩

theorem cover1440 : Cover (Triangular src1440) 2411 2334 [2349, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1441 : Request := ⟨⟨⟨560,781,169,13899⟩,5316921262080,10299257375⟩,2,5,1,643299,2⟩

theorem cover1441 : Cover (Triangular src1441) 2411 2334 [2341, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1442 : Request := ⟨⟨⟨560,781,169,15636⟩,5316921262080,10299257375⟩,3,5,1,643299,2⟩

theorem cover1442 : Cover (Triangular src1442) 2411 2334 [2353, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1443 : Request := ⟨⟨⟨560,781,169,17590⟩,5316921262080,10299257375⟩,4,5,1,643299,2⟩

theorem cover1443 : Cover (Triangular src1443) 2411 2334 [2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical36. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1646 : Request := ⟨⟨⟨325,453,100,4282⟩,1061047500800,1193036697⟩,3,6,1,771959,41⟩

theorem cover1646 : Cover (Triangular src1646) 2411 2334 [2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1647 : Request := ⟨⟨⟨400,558,123,5419⟩,1971918995456,2734096379⟩,6,6,1,771959,41⟩

theorem cover1647 : Cover (Triangular src1647) 2411 2334 [2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1648 : Request := ⟨⟨⟨560,781,172,7715⟩,5388141854720,10440670587⟩,13,6,1,771959,41⟩

theorem cover1648 : Cover (Triangular src1648) 2411 2334 [2353, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1649 : Request := ⟨⟨⟨1200,1673,378,15636⟩,53798525730816,222977190790⟩,40,6,1,771959,41⟩

theorem cover1649 : Cover (Triangular src1649) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1650 : Request := ⟨⟨⟨1450,2021,445,57109⟩,92998964346880,465028319332⟩,65,6,1,771959,41⟩

theorem cover1650 : Cover (Triangular src1650) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1651 : Request := ⟨⟨⟨1750,2440,537,25043⟩,163381988556800,986966790957⟩,65,6,1,771959,41⟩

theorem cover1651 : Cover (Triangular src1651) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1654 : Request := ⟨⟨⟨4800,6692,1474,64247⟩,3367547627110400,55757027345056⟩,190,6,1,771959,41⟩

theorem cover1654 : Cover (Triangular src1654) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1655 : Request := ⟨⟨⟨4800,6690,1512,234698⟩,3433136573644800,56816483122989⟩,245,6,1,771959,41⟩

theorem cover1655 : Cover (Triangular src1655) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1678 : Request := ⟨⟨⟨556,772,170,6982⟩,5255817068544,9968090926⟩,10,6,2,771958,2⟩

theorem cover1678 : Cover (Triangular src1678) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1679 : Request := ⟨⟨⟨556,772,170,6912⟩,5255817068544,9968090926⟩,10,6,2,771958,3⟩

theorem cover1679 : Cover (Triangular src1679) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1680 : Request := ⟨⟨⟨556,772,170,6775⟩,5255817068544,9968090926⟩,10,6,2,771958,5⟩

theorem cover1680 : Cover (Triangular src1680) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1681 : Request := ⟨⟨⟨556,772,170,6438⟩,5255817068544,9968090926⟩,10,6,2,771958,10⟩

theorem cover1681 : Cover (Triangular src1681) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1682 : Request := ⟨⟨⟨556,772,170,5988⟩,5255817068544,9968090926⟩,10,6,2,771958,17⟩

theorem cover1682 : Cover (Triangular src1682) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1683 : Request := ⟨⟨⟨556,772,170,5401⟩,5255817068544,9968090926⟩,10,6,2,771958,27⟩

theorem cover1683 : Cover (Triangular src1683) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1684 : Request := ⟨⟨⟨556,772,170,4675⟩,5255817068544,9968090926⟩,10,6,2,771958,42⟩

theorem cover1684 : Cover (Triangular src1684) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1685 : Request := ⟨⟨⟨325,453,100,5419⟩,1061047500800,1193036697⟩,0,7,1,900619,1⟩

theorem cover1685 : Cover (Triangular src1685) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1686 : Request := ⟨⟨⟨325,453,100,6096⟩,1061047500800,1193036697⟩,1,7,1,900619,1⟩

theorem cover1686 : Cover (Triangular src1686) 2411 2334 [2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1687 : Request := ⟨⟨⟨325,453,98,6858⟩,1045036793856,1174588250⟩,2,7,1,900619,1⟩

theorem cover1687 : Cover (Triangular src1687) 2411 2334 [2347, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1688 : Request := ⟨⟨⟨400,558,123,7715⟩,1971918995456,2734096379⟩,4,7,1,900619,1⟩

theorem cover1688 : Cover (Triangular src1688) 2411 2334 [2356, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1689 : Request := ⟨⟨⟨560,781,172,9763⟩,5388141854720,10440670587⟩,8,7,1,900619,1⟩

theorem cover1689 : Cover (Triangular src1689) 2411 2334 [2356, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1690 : Request := ⟨⟨⟨690,962,212,12355⟩,10065769922560,23997864317⟩,13,7,1,900619,1⟩

theorem cover1690 : Cover (Triangular src1690) 2411 2334 [2351, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1691 : Request := ⟨⟨⟨1000,1395,315,15636⟩,31157463285760,107844841957⟩,20,7,1,900619,1⟩

theorem cover1691 : Cover (Triangular src1691) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1692 : Request := ⟨⟨⟨1200,1673,368,22261⟩,52718727069696,218387554859⟩,32,7,1,900619,1⟩

theorem cover1692 : Cover (Triangular src1692) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1693 : Request := ⟨⟨⟨1750,2440,537,31694⟩,163381988556800,986966790957⟩,50,7,1,900619,1⟩

theorem cover1693 : Cover (Triangular src1693) 2411 2334 [2343, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1694 : Request := ⟨⟨⟨3200,4462,982,64247⟩,997767489781760,11020095796464⟩,110,7,1,900619,1⟩

theorem cover1694 : Cover (Triangular src1694) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1695 : Request := ⟨⟨⟨8300,11575,2615,130242⟩,17745461310914560,508734991702659⟩,245,7,1,900619,1⟩

theorem cover1695 : Cover (Triangular src1695) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1696 : Request := ⟨⟨⟨325,453,100,5419⟩,1061047500800,1193036697⟩,0,7,1,900619,2⟩

theorem cover1696 : Cover (Triangular src1696) 2411 2334 [2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1697 : Request := ⟨⟨⟨325,453,98,6096⟩,1045036793856,1174588250⟩,1,7,1,900619,2⟩

theorem cover1697 : Cover (Triangular src1697) 2411 2334 [2353, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1698 : Request := ⟨⟨⟨325,453,98,7715⟩,1045036793856,1174588250⟩,3,7,1,900619,2⟩

theorem cover1698 : Cover (Triangular src1698) 2411 2334 [2350, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1699 : Request := ⟨⟨⟨470,655,148,9763⟩,3250957582336,5279398867⟩,8,7,1,900619,2⟩

theorem cover1699 : Cover (Triangular src1699) 2411 2334 [2346, 2388, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1700 : Request := ⟨⟨⟨690,962,208,12355⟩,9921631092736,23645774460⟩,13,7,1,900619,2⟩

theorem cover1700 : Cover (Triangular src1700) 2411 2334 [2339, 2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1701 : Request := ⟨⟨⟨825,1150,260,15636⟩,17518948515840,49918096074⟩,20,7,1,900619,2⟩

theorem cover1701 : Cover (Triangular src1701) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1702 : Request := ⟨⟨⟨1750,2440,537,31694⟩,163381988556800,986966790957⟩,50,7,1,900619,2⟩

theorem cover1702 : Cover (Triangular src1702) 2411 2334 [2351, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1703 : Request := ⟨⟨⟨1750,2439,537,91474⟩,163381988556800,985665319192⟩,85,7,1,900619,2⟩

theorem cover1703 : Cover (Triangular src1703) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1704 : Request := ⟨⟨⟨3950,5507,1244,81311⟩,1913299978158080,26084011577468⟩,145,7,1,900619,2⟩

theorem cover1704 : Cover (Triangular src1704) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical38. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1740 : Request := ⟨⟨⟨325,453,100,4817⟩,1061047500800,1193036697⟩,3,7,1,900619,26⟩

theorem cover1740 : Cover (Triangular src1740) 2411 2334 [2346, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1741 : Request := ⟨⟨⟨400,558,123,6096⟩,1971918995456,2734096379⟩,6,7,1,900619,26⟩

theorem cover1741 : Cover (Triangular src1741) 2411 2334 [2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1742 : Request := ⟨⟨⟨560,781,172,8679⟩,5388141854720,10440670587⟩,13,7,1,900619,26⟩

theorem cover1742 : Cover (Triangular src1742) 2411 2334 [2349, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1743 : Request := ⟨⟨⟨1000,1394,307,15636⟩,30557599170560,105471636407⟩,32,7,1,900619,26⟩

theorem cover1743 : Cover (Triangular src1743) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1744 : Request := ⟨⟨⟨2600,3624,798,50764⟩,535425056505856,4799424311630⟩,110,7,1,900619,26⟩

theorem cover1744 : Cover (Triangular src1744) 2411 2334 [2351, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1745 : Request := ⟨⟨⟨2600,3623,819,164837⟩,546063062138880,4892906717079⟩,145,7,1,900619,26⟩

theorem cover1745 : Cover (Triangular src1745) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1746 : Request := ⟨⟨⟨3200,4459,1008,422931⟩,1017717693874176,11221829825062⟩,190,7,1,900619,26⟩

theorem cover1746 : Cover (Triangular src1746) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1747 : Request := ⟨⟨⟨4800,6692,1512,72277⟩,3433136573644800,56871238465897⟩,190,7,1,900619,26⟩

theorem cover1747 : Cover (Triangular src1747) 2411 2334 [2343, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1748 : Request := ⟨⟨⟨3950,5504,1244,1738186⟩,1913299978158080,26038250013848⟩,245,7,1,900619,26⟩

theorem cover1748 : Cover (Triangular src1748) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1749 : Request := ⟨⟨⟨225,314,68,3384⟩,349597597696,273591980⟩,0,7,1,900619,41⟩

theorem cover1749 : Cover (Triangular src1749) 2411 2334 [2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1750 : Request := ⟨⟨⟨275,383,83,3384⟩,635228389376,603020643⟩,1,7,1,900619,41⟩

theorem cover1750 : Cover (Triangular src1750) 2411 2334 [2387, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1751 : Request := ⟨⟨⟨275,383,83,3807⟩,635228389376,603020643⟩,2,7,1,900619,41⟩

theorem cover1751 : Cover (Triangular src1751) 2411 2334 [2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1752 : Request := ⟨⟨⟨325,453,98,4282⟩,1045036793856,1174588250⟩,4,7,1,900619,41⟩

theorem cover1752 : Cover (Triangular src1752) 2411 2334 [2350, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1753 : Request := ⟨⟨⟨400,558,123,5419⟩,1971918995456,2734096379⟩,8,7,1,900619,41⟩

theorem cover1753 : Cover (Triangular src1753) 2411 2334 [2345, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1754 : Request := ⟨⟨⟨690,962,212,8679⟩,10065769922560,23997864317⟩,20,7,1,900619,41⟩

theorem cover1754 : Cover (Triangular src1754) 2411 2334 [2346, 2386, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1755 : Request := ⟨⟨⟨1200,1673,378,19788⟩,53798525730816,222977190790⟩,50,7,1,900619,41⟩

theorem cover1755 : Cover (Triangular src1755) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1756 : Request := ⟨⟨⟨3200,4461,982,50764⟩,997767489781760,11012145571636⟩,145,7,1,900619,41⟩

theorem cover1756 : Cover (Triangular src1756) 2411 2334 [2348, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1757 : Request := ⟨⟨⟨3200,4459,1008,264035⟩,1017717693874176,11221829825062⟩,190,7,1,900619,41⟩

theorem cover1757 : Cover (Triangular src1757) 2411 2334 [2339, 2355, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1758 : Request := ⟨⟨⟨3950,5504,1244,1085143⟩,1913299978158080,26038250013848⟩,245,7,1,900619,41⟩

theorem cover1758 : Cover (Triangular src1758) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1759 : Request := ⟨⟨⟨5700,7946,1796,72277⟩,5749327563587584,113058766636997⟩,245,7,1,900619,41⟩

theorem cover1759 : Cover (Triangular src1759) 2411 2334 [2344, 2374, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1760 : Request := ⟨⟨⟨556,772,170,6510⟩,5255817068544,9968090926⟩,10,7,2,900618,2⟩

theorem cover1760 : Cover (Triangular src1760) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1761 : Request := ⟨⟨⟨556,772,170,6451⟩,5255817068544,9968090926⟩,10,7,2,900618,3⟩

theorem cover1761 : Cover (Triangular src1761) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1762 : Request := ⟨⟨⟨556,772,170,6334⟩,5255817068544,9968090926⟩,10,7,2,900618,5⟩

theorem cover1762 : Cover (Triangular src1762) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1763 : Request := ⟨⟨⟨556,772,170,6050⟩,5255817068544,9968090926⟩,10,7,2,900618,10⟩

theorem cover1763 : Cover (Triangular src1763) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1764 : Request := ⟨⟨⟨556,772,170,5670⟩,5255817068544,9968090926⟩,10,7,2,900618,17⟩

theorem cover1764 : Cover (Triangular src1764) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1765 : Request := ⟨⟨⟨556,772,170,5173⟩,5255817068544,9968090926⟩,10,7,2,900618,27⟩

theorem cover1765 : Cover (Triangular src1765) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1766 : Request := ⟨⟨⟨556,772,170,4554⟩,5255817068544,9968090926⟩,10,7,2,900618,42⟩

theorem cover1766 : Cover (Triangular src1766) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1767 : Request := ⟨⟨⟨556,772,170,6099⟩,5255817068544,9968090926⟩,10,8,2,1029278,2⟩

theorem cover1767 : Cover (Triangular src1767) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1768 : Request := ⟨⟨⟨556,772,170,6049⟩,5255817068544,9968090926⟩,10,8,2,1029278,3⟩

theorem cover1768 : Cover (Triangular src1768) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1769 : Request := ⟨⟨⟨556,772,170,5951⟩,5255817068544,9968090926⟩,10,8,2,1029278,5⟩

theorem cover1769 : Cover (Triangular src1769) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1770 : Request := ⟨⟨⟨556,772,170,5711⟩,5255817068544,9968090926⟩,10,8,2,1029278,10⟩

theorem cover1770 : Cover (Triangular src1770) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1771 : Request := ⟨⟨⟨556,772,170,5392⟩,5255817068544,9968090926⟩,10,8,2,1029278,17⟩

theorem cover1771 : Cover (Triangular src1771) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1772 : Request := ⟨⟨⟨556,772,170,4973⟩,5255817068544,9968090926⟩,10,8,2,1029278,27⟩

theorem cover1772 : Cover (Triangular src1772) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1773 : Request := ⟨⟨⟨556,772,170,4445⟩,5255817068544,9968090926⟩,10,8,2,1029278,42⟩

theorem cover1773 : Cover (Triangular src1773) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src900000 : Request := ⟨⟨⟨556,772,170,8941⟩,5255817068544,9968090926⟩,10,3,2,385978,2⟩

theorem cover900000 : Cover (Triangular src900000) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical11. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src567 : Request := ⟨⟨⟨1750,2442,527,208621⟩,161065121873920,975196209190⟩,4,2,1,308251,7⟩

theorem cover567 : Cover (Triangular src567) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src568 : Request := ⟨⟨⟨2100,2930,622,185441⟩,274699477319680,1994139134137⟩,4,2,1,308251,7⟩

theorem cover568 : Cover (Triangular src568) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src569 : Request := ⟨⟨⟨2600,3628,783,234698⟩,527755772952576,4745819470168⟩,8,2,1,308251,7⟩

theorem cover569 : Cover (Triangular src569) 2411 2334 [2338, 2353, 2395, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src570 : Request := ⟨⟨⟨3200,4465,947,264035⟩,970564165959680,10735676910569⟩,10,2,1,308251,7⟩

theorem cover570 : Cover (Triangular src570) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src571 : Request := ⟨⟨⟨3200,4465,963,297039⟩,983050615259136,10877088344236⟩,13,2,1,308251,7⟩

theorem cover571 : Cover (Triangular src571) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src572 : Request := ⟨⟨⟨4800,6698,1421,375939⟩,3274891856707584,54342858960622⟩,20,2,1,308251,7⟩

theorem cover572 : Cover (Triangular src572) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src573 : Request := ⟨⟨⟨5700,7954,1716,422931⟩,5553838907981824,109473260530676⟩,25,2,1,308251,7⟩

theorem cover573 : Cover (Triangular src573) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src574 : Request := ⟨⟨⟨1750,2442,527,128868⟩,161065121873920,975196209190⟩,0,2,1,308288,6⟩

theorem cover574 : Cover (Triangular src574) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src575 : Request := ⟨⟨⟨1750,2442,527,143332⟩,161065121873920,975196209190⟩,1,2,1,308288,6⟩

theorem cover575 : Cover (Triangular src575) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src576 : Request := ⟨⟨⟨1750,2442,527,161452⟩,161065121873920,975196209190⟩,2,2,1,308288,6⟩

theorem cover576 : Cover (Triangular src576) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src577 : Request := ⟨⟨⟨1750,2442,527,184812⟩,161065121873920,975196209190⟩,3,2,1,308288,6⟩

theorem cover577 : Cover (Triangular src577) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src578 : Request := ⟨⟨⟨1750,2442,527,216095⟩,161065121873920,975196209190⟩,4,2,1,308288,6⟩

theorem cover578 : Cover (Triangular src578) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src579 : Request := ⟨⟨⟨2100,2930,632,229220⟩,278060332482560,2019119590628⟩,6,2,1,308288,6⟩

theorem cover579 : Cover (Triangular src579) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src580 : Request := ⟨⟨⟨2600,3628,783,237343⟩,527755772952576,4745819470168⟩,8,2,1,308288,6⟩

theorem cover580 : Cover (Triangular src580) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src581 : Request := ⟨⟨⟨3200,4465,947,264942⟩,970564165959680,10735676910569⟩,10,2,1,308288,6⟩

theorem cover581 : Cover (Triangular src581) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src582 : Request := ⟨⟨⟨3200,4465,963,306734⟩,983050615259136,10877088344236⟩,13,2,1,308288,6⟩

theorem cover582 : Cover (Triangular src582) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src583 : Request := ⟨⟨⟨3950,5512,1189,414185⟩,1848744952463360,25255771038451⟩,20,2,1,308288,6⟩

theorem cover583 : Cover (Triangular src583) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src584 : Request := ⟨⟨⟨5700,7954,1716,433858⟩,5553838907981824,109473260530676⟩,25,2,1,308288,6⟩

theorem cover584 : Cover (Triangular src584) 2411 2334 [2334, 2337, 2345, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src585 : Request := ⟨⟨⟨1750,2442,527,135936⟩,161065121873920,975196209190⟩,0,2,1,308316,5⟩

theorem cover585 : Cover (Triangular src585) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src586 : Request := ⟨⟨⟨1750,2442,527,151194⟩,161065121873920,975196209190⟩,1,2,1,308316,5⟩

theorem cover586 : Cover (Triangular src586) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src587 : Request := ⟨⟨⟨1750,2442,527,170307⟩,161065121873920,975196209190⟩,2,2,1,308316,5⟩

theorem cover587 : Cover (Triangular src587) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src588 : Request := ⟨⟨⟨1750,2442,527,194947⟩,161065121873920,975196209190⟩,3,2,1,308316,5⟩

theorem cover588 : Cover (Triangular src588) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src589 : Request := ⟨⟨⟨1750,2442,527,227933⟩,161065121873920,975196209190⟩,4,2,1,308316,5⟩

theorem cover589 : Cover (Triangular src589) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src590 : Request := ⟨⟨⟨2100,2930,632,241770⟩,278060332482560,2019119590628⟩,6,2,1,308316,5⟩

theorem cover590 : Cover (Triangular src590) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src591 : Request := ⟨⟨⟨2600,3628,783,250353⟩,527755772952576,4745819470168⟩,8,2,1,308316,5⟩

theorem cover591 : Cover (Triangular src591) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src592 : Request := ⟨⟨⟨3200,4465,947,278889⟩,970564165959680,10735676910569⟩,10,2,1,308316,5⟩

theorem cover592 : Cover (Triangular src592) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src593 : Request := ⟨⟨⟨3200,4465,963,323516⟩,983050615259136,10877088344236⟩,13,2,1,308316,5⟩

theorem cover593 : Cover (Triangular src593) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src594 : Request := ⟨⟨⟨3950,5512,1189,436835⟩,1848744952463360,25255771038451⟩,20,2,1,308316,5⟩

theorem cover594 : Cover (Triangular src594) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src595 : Request := ⟨⟨⟨5700,7954,1716,457591⟩,5553838907981824,109473260530676⟩,25,2,1,308316,5⟩

theorem cover595 : Cover (Triangular src595) 2411 2334 [2334, 2337, 2345, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src596 : Request := ⟨⟨⟨1750,2442,527,143030⟩,161065121873920,975196209190⟩,0,2,1,308339,4⟩

theorem cover596 : Cover (Triangular src596) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src597 : Request := ⟨⟨⟨1750,2442,527,159083⟩,161065121873920,975196209190⟩,1,2,1,308339,4⟩

theorem cover597 : Cover (Triangular src597) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src598 : Request := ⟨⟨⟨1750,2442,527,179190⟩,161065121873920,975196209190⟩,2,2,1,308339,4⟩

theorem cover598 : Cover (Triangular src598) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src599 : Request := ⟨⟨⟨2100,2930,632,203615⟩,278060332482560,2019119590628⟩,4,2,1,308339,4⟩

theorem cover599 : Cover (Triangular src599) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src600 : Request := ⟨⟨⟨2100,2930,632,254356⟩,278060332482560,2019119590628⟩,6,2,1,308339,4⟩

theorem cover600 : Cover (Triangular src600) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src601 : Request := ⟨⟨⟨2600,3628,783,225437⟩,527755772952576,4745819470168⟩,6,2,1,308339,4⟩

theorem cover601 : Cover (Triangular src601) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical12. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src602 : Request := ⟨⟨⟨3200,4465,963,280016⟩,983050615259136,10877088344236⟩,10,2,1,308339,4⟩

theorem cover602 : Cover (Triangular src602) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src603 : Request := ⟨⟨⟨2600,3628,783,454999⟩,527755772952576,4745819470168⟩,13,2,1,308339,4⟩

theorem cover603 : Cover (Triangular src603) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src604 : Request := ⟨⟨⟨3950,5512,1189,317933⟩,1848744952463360,25255771038451⟩,13,2,1,308339,4⟩

theorem cover604 : Cover (Triangular src604) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src605 : Request := ⟨⟨⟨3950,5512,1189,366307⟩,1848744952463360,25255771038451⟩,16,2,1,308339,4⟩

theorem cover605 : Cover (Triangular src605) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src606 : Request := ⟨⟨⟨4800,6698,1445,415200⟩,3317023033262080,55058665830093⟩,20,2,1,308339,4⟩

theorem cover606 : Cover (Triangular src606) 2411 2334 [2334, 2337, 2346, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src607 : Request := ⟨⟨⟨1750,2442,527,150149⟩,161065121873920,975196209190⟩,0,2,1,308357,3⟩

theorem cover607 : Cover (Triangular src607) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src608 : Request := ⟨⟨⟨1750,2442,527,166999⟩,161065121873920,975196209190⟩,1,2,1,308357,3⟩

theorem cover608 : Cover (Triangular src608) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src609 : Request := ⟨⟨⟨1750,2442,527,188104⟩,161065121873920,975196209190⟩,2,2,1,308357,3⟩

theorem cover609 : Cover (Triangular src609) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src610 : Request := ⟨⟨⟨2100,2930,632,213734⟩,278060332482560,2019119590628⟩,4,2,1,308357,3⟩

theorem cover610 : Cover (Triangular src610) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src611 : Request := ⟨⟨⟨2100,2930,632,266984⟩,278060332482560,2019119590628⟩,6,2,1,308357,3⟩

theorem cover611 : Cover (Triangular src611) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src612 : Request := ⟨⟨⟨2600,3628,783,236649⟩,527755772952576,4745819470168⟩,6,2,1,308357,3⟩

theorem cover612 : Cover (Triangular src612) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src613 : Request := ⟨⟨⟨2600,3628,783,332472⟩,527755772952576,4745819470168⟩,10,2,1,308357,3⟩

theorem cover613 : Cover (Triangular src613) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src614 : Request := ⟨⟨⟨3200,4465,963,293921⟩,983050615259136,10877088344236⟩,10,2,1,308357,3⟩

theorem cover614 : Cover (Triangular src614) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src615 : Request := ⟨⟨⟨3950,5512,1189,333719⟩,1848744952463360,25255771038451⟩,13,2,1,308357,3⟩

theorem cover615 : Cover (Triangular src615) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src616 : Request := ⟨⟨⟨3950,5512,1189,384491⟩,1848744952463360,25255771038451⟩,16,2,1,308357,3⟩

theorem cover616 : Cover (Triangular src616) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src617 : Request := ⟨⟨⟨4800,6698,1445,435816⟩,3317023033262080,55058665830093⟩,20,2,1,308357,3⟩

theorem cover617 : Cover (Triangular src617) 2411 2334 [2334, 2337, 2346, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src618 : Request := ⟨⟨⟨1750,2442,527,157294⟩,161065121873920,975196209190⟩,0,2,1,308369,2⟩

theorem cover618 : Cover (Triangular src618) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src619 : Request := ⟨⟨⟨1750,2442,527,174944⟩,161065121873920,975196209190⟩,1,2,1,308369,2⟩

theorem cover619 : Cover (Triangular src619) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src620 : Request := ⟨⟨⟨1750,2442,527,197050⟩,161065121873920,975196209190⟩,2,2,1,308369,2⟩

theorem cover620 : Cover (Triangular src620) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src621 : Request := ⟨⟨⟨2100,2930,632,223889⟩,278060332482560,2019119590628⟩,4,2,1,308369,2⟩

theorem cover621 : Cover (Triangular src621) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src622 : Request := ⟨⟨⟨2100,2930,632,279658⟩,278060332482560,2019119590628⟩,6,2,1,308369,2⟩

theorem cover622 : Cover (Triangular src622) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src623 : Request := ⟨⟨⟨2600,3628,783,247902⟩,527755772952576,4745819470168⟩,6,2,1,308369,2⟩

theorem cover623 : Cover (Triangular src623) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src624 : Request := ⟨⟨⟨2600,3628,783,348262⟩,527755772952576,4745819470168⟩,10,2,1,308369,2⟩

theorem cover624 : Cover (Triangular src624) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src625 : Request := ⟨⟨⟨3200,4465,963,307875⟩,983050615259136,10877088344236⟩,10,2,1,308369,2⟩

theorem cover625 : Cover (Triangular src625) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src626 : Request := ⟨⟨⟨3950,5512,1189,349563⟩,1848744952463360,25255771038451⟩,13,2,1,308369,2⟩

theorem cover626 : Cover (Triangular src626) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src627 : Request := ⟨⟨⟨3950,5512,1189,402741⟩,1848744952463360,25255771038451⟩,16,2,1,308369,2⟩

theorem cover627 : Cover (Triangular src627) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src628 : Request := ⟨⟨⟨4800,6698,1445,456506⟩,3317023033262080,55058665830093⟩,20,2,1,308369,2⟩

theorem cover628 : Cover (Triangular src628) 2411 2334 [2334, 2337, 2346, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src629 : Request := ⟨⟨⟨1750,2442,527,164470⟩,161065121873920,975196209190⟩,0,2,1,308377,1⟩

theorem cover629 : Cover (Triangular src629) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src630 : Request := ⟨⟨⟨1750,2442,527,182926⟩,161065121873920,975196209190⟩,1,2,1,308377,1⟩

theorem cover630 : Cover (Triangular src630) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src631 : Request := ⟨⟨⟨1750,2442,527,206037⟩,161065121873920,975196209190⟩,2,2,1,308377,1⟩

theorem cover631 : Cover (Triangular src631) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src632 : Request := ⟨⟨⟨2100,2930,622,220122⟩,274699477319680,1994139134137⟩,3,2,1,308377,1⟩

theorem cover632 : Cover (Triangular src632) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src633 : Request := ⟨⟨⟨2100,2930,632,234092⟩,278060332482560,2019119590628⟩,4,2,1,308377,1⟩

theorem cover633 : Cover (Triangular src633) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src634 : Request := ⟨⟨⟨2100,2930,632,292397⟩,278060332482560,2019119590628⟩,6,2,1,308377,1⟩

theorem cover634 : Cover (Triangular src634) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src635 : Request := ⟨⟨⟨2600,3628,783,364135⟩,527755772952576,4745819470168⟩,10,2,1,308377,1⟩

theorem cover635 : Cover (Triangular src635) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src636 : Request := ⟨⟨⟨3200,4465,963,321892⟩,983050615259136,10877088344236⟩,10,2,1,308377,1⟩

theorem cover636 : Cover (Triangular src636) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical13. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src637 : Request := ⟨⟨⟨3200,4465,947,410737⟩,970564165959680,10735676910569⟩,13,2,1,308377,1⟩

theorem cover637 : Cover (Triangular src637) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src638 : Request := ⟨⟨⟨3950,5512,1189,365477⟩,1848744952463360,25255771038451⟩,13,2,1,308377,1⟩

theorem cover638 : Cover (Triangular src638) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src639 : Request := ⟨⟨⟨3950,5512,1189,421074⟩,1848744952463360,25255771038451⟩,16,2,1,308377,1⟩

theorem cover639 : Cover (Triangular src639) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src640 : Request := ⟨⟨⟨1000,1395,301,64247⟩,30103476895744,104105680031⟩,0,3,1,385979,1⟩

theorem cover640 : Cover (Triangular src640) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src641 : Request := ⟨⟨⟨1000,1395,301,72277⟩,30103476895744,104105680031⟩,1,3,1,385979,1⟩

theorem cover641 : Cover (Triangular src641) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src642 : Request := ⟨⟨⟨1000,1395,296,91474⟩,29722184515584,102755930405⟩,2,3,1,385979,1⟩

theorem cover642 : Cover (Triangular src642) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src643 : Request := ⟨⟨⟨1200,1674,355,102908⟩,51296765214720,212765123946⟩,4,3,1,385979,1⟩

theorem cover643 : Cover (Triangular src643) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src644 : Request := ⟨⟨⟨1450,2023,436,102908⟩,91566841790464,459151377566⟩,6,3,1,385979,1⟩

theorem cover644 : Cover (Triangular src644) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src645 : Request := ⟨⟨⟨1750,2442,527,115771⟩,161065121873920,975196209190⟩,8,3,1,385979,1⟩

theorem cover645 : Cover (Triangular src645) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src646 : Request := ⟨⟨⟨1750,2442,527,130242⟩,161065121873920,975196209190⟩,10,3,1,385979,1⟩

theorem cover646 : Cover (Triangular src646) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src647 : Request := ⟨⟨⟨2100,2930,632,146522⟩,278060332482560,2019119590628⟩,13,3,1,385979,1⟩

theorem cover647 : Cover (Triangular src647) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src648 : Request := ⟨⟨⟨3200,4465,963,185441⟩,983050615259136,10877088344236⟩,20,3,1,385979,1⟩

theorem cover648 : Cover (Triangular src648) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src651 : Request := ⟨⟨⟨5700,7953,1716,375939⟩,5553838907981824,109428971647179⟩,50,3,1,385979,1⟩

theorem cover651 : Cover (Triangular src651) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src652 : Request := ⟨⟨⟨1000,1395,296,64247⟩,29722184515584,102755930405⟩,0,3,1,385979,2⟩

theorem cover652 : Cover (Triangular src652) 2411 2334 [2339, 2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src653 : Request := ⟨⟨⟨1000,1395,301,72277⟩,30103476895744,104105680031⟩,1,3,1,385979,2⟩

theorem cover653 : Cover (Triangular src653) 2411 2334 [2345, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src654 : Request := ⟨⟨⟨1000,1395,301,81311⟩,30103476895744,104105680031⟩,2,3,1,385979,2⟩

theorem cover654 : Cover (Triangular src654) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src655 : Request := ⟨⟨⟨1200,1674,361,91474⟩,51955677528064,215563369662⟩,4,3,1,385979,2⟩

theorem cover655 : Cover (Triangular src655) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src656 : Request := ⟨⟨⟨1450,2023,436,102908⟩,91566841790464,459151377566⟩,6,3,1,385979,2⟩

theorem cover656 : Cover (Triangular src656) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src657 : Request := ⟨⟨⟨1750,2442,527,130242⟩,161065121873920,975196209190⟩,10,3,1,385979,2⟩

theorem cover657 : Cover (Triangular src657) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src658 : Request := ⟨⟨⟨2100,2930,622,146522⟩,274699477319680,1994139134137⟩,13,3,1,385979,2⟩

theorem cover658 : Cover (Triangular src658) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src659 : Request := ⟨⟨⟨2600,3628,783,185441⟩,527755772952576,4745819470168⟩,20,3,1,385979,2⟩

theorem cover659 : Cover (Triangular src659) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src661 : Request := ⟨⟨⟨3200,4465,963,208621⟩,983050615259136,10877088344236⟩,25,3,1,385979,2⟩

theorem cover661 : Cover (Triangular src661) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src663 : Request := ⟨⟨⟨4800,6698,1445,297039⟩,3317023033262080,55058665830093⟩,40,3,1,385979,2⟩

theorem cover663 : Cover (Triangular src663) 2411 2334 [2339, 2355, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src664 : Request := ⟨⟨⟨10000,13953,3010,762132⟩,29974681586237440,1036125345444439⟩,110,3,1,385979,2⟩

theorem cover664 : Cover (Triangular src664) 2411 2334 [2339, 2355, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src665 : Request := ⟨⟨⟨1000,1395,301,57109⟩,30103476895744,104105680031⟩,0,3,1,385979,4⟩

theorem cover665 : Cover (Triangular src665) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src666 : Request := ⟨⟨⟨1000,1395,301,64247⟩,30103476895744,104105680031⟩,1,3,1,385979,4⟩

theorem cover666 : Cover (Triangular src666) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src667 : Request := ⟨⟨⟨1450,2023,436,91474⟩,91566841790464,459151377566⟩,6,3,1,385979,4⟩

theorem cover667 : Cover (Triangular src667) 2411 2334 [2339, 2356, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src668 : Request := ⟨⟨⟨1750,2442,527,115771⟩,161065121873920,975196209190⟩,10,3,1,385979,4⟩

theorem cover668 : Cover (Triangular src668) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src669 : Request := ⟨⟨⟨2600,3628,770,146522⟩,521059839508480,4684185417862⟩,16,3,1,385979,4⟩

theorem cover669 : Cover (Triangular src669) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src670 : Request := ⟨⟨⟨2100,2930,632,234698⟩,278060332482560,2019119590628⟩,20,3,1,385979,4⟩

theorem cover670 : Cover (Triangular src670) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src672 : Request := ⟨⟨⟨3950,5512,1189,185441⟩,1848744952463360,25255771038451⟩,25,3,1,385979,4⟩

theorem cover672 : Cover (Triangular src672) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src674 : Request := ⟨⟨⟨5700,7954,1716,264035⟩,5553838907981824,109473260530676⟩,40,3,1,385979,4⟩

theorem cover674 : Cover (Triangular src674) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src675 : Request := ⟨⟨⟨10000,13953,3010,677451⟩,29974681586237440,1036125345444439⟩,110,3,1,385979,4⟩

theorem cover675 : Cover (Triangular src675) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src676 : Request := ⟨⟨⟨1000,1395,296,57109⟩,29722184515584,102755930405⟩,0,3,1,385979,5⟩

theorem cover676 : Cover (Triangular src676) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src677 : Request := ⟨⟨⟨1000,1395,296,64247⟩,29722184515584,102755930405⟩,1,3,1,385979,5⟩

theorem cover677 : Cover (Triangular src677) 2411 2334 [2339, 2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinPhysical25_5673eb15710fc552

-- merge9 module CP_Batch_EarlyJoinFreeRows0_2c4579696f657efb
section Merged_CP_Batch_EarlyJoinFreeRows0_2c4579696f657efb

/- Transported from Checkpoint.EarlyJoinFreeRows0. -/
section PackedOriginalSource



set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinFreeRows
open Research6969.TransitionBanks Research6969.Stock6971Sources

theorem free_0_1_1559 : Free 2334 0 (bank1 1559) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank1 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_0_2_1529 : Free 2334 0 (bank2 1529) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank2 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_0_3_1490 : Free 2334 0 (bank3 1490) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank3 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_0_4_1470 : Free 2334 0 (bank4 1470) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank4 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_0_5_1462 : Free 2334 0 (bank5 1462) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank5 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_0_6_1414 : Free 2334 0 (bank6 1414) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank6 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_8_1694 : Free 2334 1 (bank8 1694) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank8 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_9_1624 : Free 2334 1 (bank9 1624) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank9 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_10_1603 : Free 2334 1 (bank10 1603) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank10 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_11_1580 : Free 2334 1 (bank11 1580) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank11 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_12_1569 : Free 2334 1 (bank12 1569) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank12 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_1_13_1553 : Free 2334 1 (bank13 1553) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank13 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_2_14_1831 : Free 2334 2 (bank14 1831) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank14 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_2_16_1778 : Free 2334 2 (bank16 1778) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank16 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_2_17_1760 : Free 2334 2 (bank17 1760) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank17 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_2_18_1703 : Free 2334 2 (bank18 1703) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank18 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_2_19_1656 : Free 2334 2 (bank19 1656) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank19 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_3_20_1970 : Free 2334 3 (bank20 1970) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank20 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_3_21_1963 : Free 2334 3 (bank21 1963) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank21 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_3_22_1937 : Free 2334 3 (bank22 1937) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank22 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_3_23_1898 : Free 2334 3 (bank23 1898) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank23 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_3_24_1838 : Free 2334 3 (bank24 1838) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank24 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_25_2129 : Free 2334 4 (bank25 2129) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank25 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_26_2102 : Free 2334 4 (bank26 2102) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank26 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_28_2005 : Free 2334 4 (bank28 2005) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank28 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_29_1976 : Free 2334 4 (bank29 1976) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank29 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_30_1953 : Free 2334 4 (bank30 1953) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank30 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_31_1925 : Free 2334 4 (bank31 1925) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank31 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_4_33_1882 : Free 2334 4 (bank33 1882) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank33 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_30_2315 : Free 2334 5 (bank30 2315) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank30 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_31_2263 : Free 2334 5 (bank31 2263) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank31 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_32_2243 : Free 2334 5 (bank32 2243) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank32 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.EarlyJoinFreeRows
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinFreeRows1. -/
section PackedOriginalSource



set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinFreeRows
open Research6969.TransitionBanks Research6969.Stock6971Sources

theorem free_5_33_2191 : Free 2334 5 (bank33 2191) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank33 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_34_2131 : Free 2334 5 (bank34 2131) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank34 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_35_2061 : Free 2334 5 (bank35 2061) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank35 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_36_2062 : Free 2334 5 (bank36 2062) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank36 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_37_2039 : Free 2334 5 (bank37 2039) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank37 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_5_39_1983 : Free 2334 5 (bank39 1983) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank39 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_6_38_2327 : Free 2334 6 (bank38 2327) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank38 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_6_40_2218 : Free 2334 6 (bank40 2218) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank40 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_6_42_2171 : Free 2334 6 (bank42 2171) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank42 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_6_43_2152 : Free 2334 6 (bank43 2152) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank43 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_7_42_2497 : Free 2334 7 (bank42 2497) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank42 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_7_44_2409 : Free 2334 7 (bank44 2409) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank44 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_7_45_2316 : Free 2334 7 (bank45 2316) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank45 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_7_46_2247 : Free 2334 7 (bank46 2247) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank46 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_8_41_2989 : Free 2334 8 (bank41 2989) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank41 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_8_48_2482 : Free 2334 8 (bank48 2482) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank48 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_8_50_2450 : Free 2334 8 (bank50 2450) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank50 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_9_49_2815 : Free 2334 9 (bank49 2815) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank49 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_9_51_2810 : Free 2334 9 (bank51 2810) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank51 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_9_55_2427 : Free 2334 9 (bank55 2427) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank55 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_42_4552 : Free 2334 10 (bank42 4552) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank42 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_47_3362 : Free 2334 10 (bank47 3362) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank47 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_52_2900 : Free 2334 10 (bank52 2900) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank52 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_53_2871 : Free 2334 10 (bank53 2871) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank53 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_54_2755 : Free 2334 10 (bank54 2755) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank54 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_56_2591 : Free 2334 10 (bank56 2591) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank56 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_58_2557 : Free 2334 10 (bank58 2557) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank58 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_10_61_2536 : Free 2334 10 (bank61 2536) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank61 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_11_57_2831 : Free 2334 11 (bank57 2831) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank57 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_12_63_2899 : Free 2334 12 (bank63 2899) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank63 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_12_71_2671 : Free 2334 12 (bank71 2671) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank71 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_13_72_2841 : Free 2334 13 (bank72 2841) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank72 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.EarlyJoinFreeRows
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinFreeRows2. -/
section PackedOriginalSource



set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinFreeRows
open Research6969.TransitionBanks Research6969.Stock6971Sources

theorem free_13_74_2818 : Free 2334 13 (bank74 2818) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank74 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_13_83_2752 : Free 2334 13 (bank83 2752) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank83 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_62_3617 : Free 2334 14 (bank62 3617) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank62 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_64_3514 : Free 2334 14 (bank64 3514) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank64 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_68_3168 : Free 2334 14 (bank68 3168) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank68 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_82_2965 : Free 2334 14 (bank82 2965) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank82 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_85_2903 : Free 2334 14 (bank85 2903) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank85 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_14_88_2848 : Free 2334 14 (bank88 2848) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank88 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_15_65_3612 : Free 2334 15 (bank65 3612) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank65 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_15_66_3528 : Free 2334 15 (bank66 3528) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank66 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_15_70_3511 : Free 2334 15 (bank70 3511) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank70 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_15_93_2947 : Free 2334 15 (bank93 2947) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank93 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_16_67_3891 : Free 2334 16 (bank67 3891) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank67 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_16_74_3583 : Free 2334 16 (bank74 3583) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank74 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_16_95_3103 : Free 2334 16 (bank95 3103) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank95 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_17_96_3290 : Free 2334 17 (bank96 3290) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank96 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_17_97_3273 : Free 2334 17 (bank97 3273) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank97 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_17_98_3253 : Free 2334 17 (bank98 3253) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank98 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_17_99_3235 : Free 2334 17 (bank99 3235) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank99 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_69_4787 : Free 2334 18 (bank69 4787) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank69 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_76_4276 : Free 2334 18 (bank76 4276) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank76 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_86_3897 : Free 2334 18 (bank86 3897) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank86 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_87_3887 : Free 2334 18 (bank87 3887) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank87 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_89_3732 : Free 2334 18 (bank89 3732) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank89 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_90_3666 : Free 2334 18 (bank90 3666) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank90 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_103_3373 : Free 2334 18 (bank103 3373) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank103 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_104_3359 : Free 2334 18 (bank104 3359) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank104 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_18_105_3304 : Free 2334 18 (bank105 3304) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank105 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_19_106_3476 : Free 2334 19 (bank106 3476) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank106 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_73_5660 : Free 2334 20 (bank73 5660) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank73 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_75_5459 : Free 2334 20 (bank75 5459) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank75 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_77_5503 : Free 2334 20 (bank77 5503) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank77 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.EarlyJoinFreeRows
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinFreeRows3. -/
section PackedOriginalSource



set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinFreeRows
open Research6969.TransitionBanks Research6969.Stock6971Sources

theorem free_20_81_5502 : Free 2334 20 (bank81 5502) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank81 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_86_4712 : Free 2334 20 (bank86 4712) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank86 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_87_4698 : Free 2334 20 (bank87 4698) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank87 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_91_4262 : Free 2334 20 (bank91 4262) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank91 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_109_3631 : Free 2334 20 (bank109 3631) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank109 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_111_3583 : Free 2334 20 (bank111 3583) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank111 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_112_3547 : Free 2334 20 (bank112 3547) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank112 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_115_3521 : Free 2334 20 (bank115 3521) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank115 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_20_116_3482 : Free 2334 20 (bank116 3482) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank116 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_74_6544 : Free 2334 21 (bank74 6544) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank74 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_83_5597 : Free 2334 21 (bank83 5597) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank83 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_84_5564 : Free 2334 21 (bank84 5564) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank84 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_89_4866 : Free 2334 21 (bank89 4866) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank89 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_108_3859 : Free 2334 21 (bank108 3859) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank108 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_110_3824 : Free 2334 21 (bank110 3824) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank110 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_113_3716 : Free 2334 21 (bank113 3716) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank113 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_114_3710 : Free 2334 21 (bank114 3710) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank114 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_116_3644 : Free 2334 21 (bank116 3644) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank116 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_118_3641 : Free 2334 21 (bank118 3641) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank118 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_123_3616 : Free 2334 21 (bank123 3616) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank123 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_127_3592 : Free 2334 21 (bank127 3592) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank127 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_21_137_3540 : Free 2334 21 (bank137 3540) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank137 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_23_92_5432 : Free 2334 23 (bank92 5432) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank92 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_23_138_3813 : Free 2334 23 (bank138 3813) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank138 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_25_89_8176 : Free 2334 25 (bank89 8176) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank89 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_25_103_5586 : Free 2334 25 (bank103 5586) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank103 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_25_140_3997 : Free 2334 25 (bank140 3997) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank140 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_30_94_16634 : Free 2334 30 (bank94 16634) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank94 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_30_108_8100 : Free 2334 30 (bank108 8100) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank108 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_30_139_4862 : Free 2334 30 (bank139 4862) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank139 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_30_144_4704 : Free 2334 30 (bank144 4704) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank144 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_30_168_4492 : Free 2334 30 (bank168 4492) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank168 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.EarlyJoinFreeRows
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinFreeRows4. -/
section PackedOriginalSource



set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinFreeRows
open Research6969.TransitionBanks Research6969.Stock6971Sources

theorem free_40_122_24063 : Free 2334 40 (bank122 24063) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank122 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_124_22589 : Free 2334 40 (bank124 22589) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank124 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_136_13749 : Free 2334 40 (bank136 13749) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank136 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_147_6388 : Free 2334 40 (bank147 6388) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank147 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_149_6281 : Free 2334 40 (bank149 6281) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank149 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_151_6174 : Free 2334 40 (bank151 6174) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank151 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_40_159_6076 : Free 2334 40 (bank159 6076) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank159 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_119_41691 : Free 2334 41 (bank119 41691) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank119 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_120_36262 : Free 2334 41 (bank120 36262) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank120 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_121_32187 : Free 2334 41 (bank121 32187) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank121 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_125_29117 : Free 2334 41 (bank125 29117) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank125 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_126_26574 : Free 2334 41 (bank126 26574) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank126 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_128_25826 : Free 2334 41 (bank128 25826) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank128 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_129_24535 : Free 2334 41 (bank129 24535) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank129 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_130_22726 : Free 2334 41 (bank130 22726) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank130 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_131_21237 : Free 2334 41 (bank131 21237) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank131 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_145_7920 : Free 2334 41 (bank145 7920) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank145 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_148_6656 : Free 2334 41 (bank148 6656) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank148 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_150_6517 : Free 2334 41 (bank150 6517) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank150 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_152_6378 : Free 2334 41 (bank152 6378) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank152 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_153_6368 : Free 2334 41 (bank153 6368) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank153 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_161_6246 : Free 2334 41 (bank161 6246) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank161 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_164_6138 : Free 2334 41 (bank164 6138) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank164 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_165_6130 : Free 2334 41 (bank165 6130) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank165 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_41_166_6058 : Free 2334 41 (bank166 6058) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank166 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_158_51722 : Free 2334 65 (bank158 51722) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank158 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_160_43523 : Free 2334 65 (bank160 43523) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank160 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_162_40650 : Free 2334 65 (bank162 40650) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank162 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_167_24691 : Free 2334 65 (bank167 24691) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank167 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_198_9780 : Free 2334 65 (bank198 9780) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank198 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_199_9241 : Free 2334 65 (bank199 9241) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank199 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_65_206_8864 : Free 2334 65 (bank206 8864) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank206 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.EarlyJoinFreeRows
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinFreeRows5. -/
section PackedOriginalSource



set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinFreeRows
open Research6969.TransitionBanks Research6969.Stock6971Sources

theorem free_75_171_201573 : Free 2334 75 (bank171 201573) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank171 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_75_172_88577 : Free 2334 75 (bank172 88577) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank172 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_75_187_32183 : Free 2334 75 (bank187 32183) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank187 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_75_211_10626 : Free 2334 75 (bank211 10626) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank211 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_75_215_10166 : Free 2334 75 (bank215 10166) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank215 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_169_292467 : Free 2334 76 (bank169 292467) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank169 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_170_227095 : Free 2334 76 (bank170 227095) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank170 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_173_184768 : Free 2334 76 (bank173 184768) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank173 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_174_148759 : Free 2334 76 (bank174 148759) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank174 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_175_125592 : Free 2334 76 (bank175 125592) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank175 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_176_98699 : Free 2334 76 (bank176 98699) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank176 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_177_92547 : Free 2334 76 (bank177 92547) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank177 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_178_80371 : Free 2334 76 (bank178 80371) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank178 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_179_76613 : Free 2334 76 (bank179 76613) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank179 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_180_62680 : Free 2334 76 (bank180 62680) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank180 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_181_61748 : Free 2334 76 (bank181 61748) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank181 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_182_57760 : Free 2334 76 (bank182 57760) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank182 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_183_54742 : Free 2334 76 (bank183 54742) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank183 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_184_51224 : Free 2334 76 (bank184 51224) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank184 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_185_48641 : Free 2334 76 (bank185 48641) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank185 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_186_46700 : Free 2334 76 (bank186 46700) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank186 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_188_40375 : Free 2334 76 (bank188 40375) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank188 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_189_37687 : Free 2334 76 (bank189 37687) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank189 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_190_37026 : Free 2334 76 (bank190 37026) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank190 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_191_35220 : Free 2334 76 (bank191 35220) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank191 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_208_11310 : Free 2334 76 (bank208 11310) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank208 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_209_11249 : Free 2334 76 (bank209 11249) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank209 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_210_11036 : Free 2334 76 (bank210 11036) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank210 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_212_10770 : Free 2334 76 (bank212 10770) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank212 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_213_10766 : Free 2334 76 (bank213 10766) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank213 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_214_10456 : Free 2334 76 (bank214 10456) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank214 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

theorem free_76_216_10294 : Free 2334 76 (bank216 10294) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank216 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.EarlyJoinFreeRows
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinFreeRows6. -/
section PackedOriginalSource



set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinFreeRows
open Research6969.TransitionBanks Research6969.Stock6971Sources

theorem free_105_230_14067 : Free 2334 105 (bank230 14067) := by
  exact ⟨Checkpoint.EarlyJoinRanks.rank230 _, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide,
    by decide +kernel, by decide +kernel⟩

end Checkpoint.EarlyJoinFreeRows
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinFreeRows0_2c4579696f657efb

-- merge9 module CP_EarlyJoinMainPlans0
section Merged_CP_EarlyJoinMainPlans0

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.QuadraticSingletons0
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank30 1953, bank40 2218, bank49 2815, bank58 2557, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank126 26574, bank153 6368, bank199 9241, bank186 46700, bank176 98699, bank170 227095, bank212 10770] i
  head := src1187
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15027, 165763, 768018, 3712793],
    ![12303, 130616, 590614, 2778664],
    ![53398/9, 566116/9, 590614, 2778664],
    ![29433/8, 37922, 2746672/9, 12579272/9],
    ![63824/25, 653678/25, 408177/2, 3814209/4],
    ![72196/49, 739792/49, 3334324/25, 15179992/25],
    ![40539/50, 441173/50, 188605/2, 7924225/16],
    ![95180/121, 83070/11, 4109332/49, 17500108/49],
    ![95180/121, 83070/11, 1336459/18, 12837889/36],
    ![63754/121, 3082616/441, 543881/8, 12837889/36],
    ![63754/121, 3082616/441, 543881/8, 10582009/36],
    ![63754/121, 753076/121, 252225/4, 3230368/15],
    ![1355575/3362, 753076/121, 252225/4, 3230368/15],
    ![1355575/3362, 9093664/1681, 2448496/49, 6011392/29],
    ![1355575/3362, 6632380/1323, 9952912/225, 126490808/675],
    ![481425/1369, 6632380/1323, 9952912/225, 126490808/675],
    ![466774/1369, 6632380/1323, 9952912/225, 126490808/675],
    ![920087/2738, 6632380/1323, 9952912/225, 126490808/675],
    ![920087/2738, 6641474/1369, 219708/5, 4639716/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 24, 24] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 19 307353 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6844, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1187⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_176_98699
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [333197174, 332700328, 331974128, 332068544, 331551260, 331747343, 331972242, 146240031, 146597514, 146789285, 146522942, 73032174, 73063202, 87065647, 101033294, 108473872, 151195476, 101057369, 233857807], [1033597, 1034959, 1036950, 1036691, 1038109, 1037572, 1036955, 2633856, 2626016, 2621810, 2627651, 5486636, 5484169, 4564561, 3912122, 3632000, 2547705, 3911105, 1581352],
  ![124136401111740, 1607170869308, 210472026300, 4654567020], 181576219735347338⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 15, 15, 12, 11, 10, 7, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuadraticSingletons0


namespace Lower6960.EarlyJoinMainCases.RepricedHelperCases0
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 21, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank66 3528, bank91 4262, bank116 3644, bank168 4492, bank130 22726, bank166 6058, bank199 9241, bank181 61748, bank214 10456, bank170 227095] i
  head := src1426
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15985, 158302, 729995, 3200236],
    ![25417/2, 447715/4, 521808, 2411809],
    ![54680/9, 488110/9, 521808, 8455395/4],
    ![29433/8, 525955/16, 2382146/9, 3041890/3],
    ![64334/25, 112121/5, 204050, 3705625/4],
    ![17323/9, 599845/36, 2701163/16, 10123635/16],
    ![18775/16, 682605/64, 3086103/25, 2392137/5],
    ![89110/121, 791075/121, 3586570/49, 303601],
    ![89110/121, 791075/121, 3586570/49, 303601],
    ![258784/441, 2418002/441, 892889/16, 42321660/169],
    ![258784/441, 626361/121, 2707414/49, 9046230/49],
    ![258784/441, 626361/121, 2707414/49, 20178064/121],
    ![33463/82, 626361/121, 2707414/49, 20178064/121],
    ![33463/82, 7793540/1681, 4369073/98, 36699364/225],
    ![33463/82, 5674090/1323, 21050998/529, 275289390/1849],
    ![474397/1369, 5674090/1323, 21050998/529, 275289390/1849],
    ![474397/1369, 5682530/1369, 102276559/2601, 18169914/125],
    ![920087/2738, 5682530/1369, 102276559/2601, 18169914/125]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 8, 8, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 0, 3, 26, 27, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 41 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4965, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1426⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_66_3528
    · exact Checkpoint.EarlyJoinFreeRows.free_20_91_4262
    · exact Checkpoint.EarlyJoinFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_130_22726
    · exact Checkpoint.EarlyJoinFreeRows.free_41_166_6058
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [298762479, 298625235, 297473215, 297733845, 298237450, 297990051, 297138544, 149124934, 149346789, 149369215, 99363361, 65001395, 66834179, 76861113, 90626280, 89326314, 142979734, 227399835], [1196985, 1197688, 1203583, 1202249, 1199672, 1200938, 1205295, 2582140, 2578450, 2578077, 3982621, 6185870, 6013095, 5204108, 4384960, 4450531, 2705357, 1634463],
  ![120708380414700, 1614147307980, 204659851500, 5306725440], 159934672536368734⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 11, 17, 16, 14, 12, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.RepricedHelperCases0


namespace Lower6960.EarlyJoinMainCases.RepricedHelperCases1
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 20, 23, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank112 3547, bank92 5432, bank168 4492, bank129 24535, bank161 6246, bank199 9241, bank181 61748, bank212 10770, bank170 227095] i
  head := src1683
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15718, 160398, 741099, 3248142],
    ![25417/2, 463847/4, 526571, 2411809],
    ![54680/9, 505550/9, 526571, 9197903/4],
    ![29433/8, 544703/16, 2466730/9, 9927038/9],
    ![64334/25, 581097/25, 204050, 3705625/4],
    ![17323/9, 622081/36, 2800135/16, 11012639/16],
    ![18775/16, 706585/64, 638759/5, 13011009/25],
    ![89110/121, 819415/121, 3714754/49, 14879755/49],
    ![89110/121, 819415/121, 1336459/18, 14879755/49],
    ![308092/441, 346658/63, 897391/16, 12581209/64],
    ![21715/32, 346658/63, 897391/16, 12581209/64],
    ![21715/32, 346658/63, 897391/16, 20178064/121],
    ![33263/82, 346658/63, 897391/16, 20178064/121],
    ![33263/82, 8071188/1681, 9072499/196, 20178064/121],
    ![33263/82, 842350/189, 39857373/968, 85396081/529],
    ![474397/1369, 842350/189, 39857373/968, 85396081/529],
    ![474397/1369, 23666909/5476, 6865875/169, 12888100/81],
    ![920087/2738, 23666909/5476, 6865875/169, 12888100/81]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 22, 22, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 5 26 643299 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5401, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1683⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_20_112_3547
    · exact Checkpoint.EarlyJoinFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [307439344, 307367631, 307104066, 306257631, 306421857, 307258212, 307333763, 154634755, 154674012, 102741354, 102690242, 68038455, 60152741, 79698389, 92827353, 93049500, 145252944, 229135653], [1152584, 1152951, 1154300, 1158631, 1157791, 1153511, 1153124, 2490507, 2489854, 3840013, 3842171, 5903931, 6703249, 5008103, 4273935, 4262730, 2655504, 1620188],
  ![121629787325460, 1612271871252, 206222087700, 5106855420], 165380034179675218⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 11, 11, 16, 18, 14, 12, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.RepricedHelperCases1


namespace Lower6960.EarlyJoinMainCases.NearLight0
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank2 1529, bank8 1694, bank14 1831, bank23 1898, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank73 5660, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank145 7920, bank119 41691, bank198 9780, bank212 10770, bank180 62680, bank174 148759, bank169 292467] i
  head := src900000
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14057, 174605, 816979, 4523341],
    ![23965/2, 600915/4, 1360223/2, 7573027/2],
    ![17372/3, 651028/9, 629864, 3352561],
    ![3599, 349091/8, 1054682/3, 16970018/9],
    ![16211/9, 267179/12, 3653911/16, 20054663/16],
    ![24292/27, 982003/81, 4462289/36, 26724649/36],
    ![73478/121, 1256654/121, 5668925/49, 26724649/36],
    ![73478/121, 1256654/121, 5668925/49, 11095781/18],
    ![73478/121, 1065931/121, 4774207/49, 401956],
    ![77324/147, 55722/7, 7704513/98, 401956],
    ![77324/147, 55722/7, 7704513/98, 401956],
    ![61324/121, 55722/7, 152557/2, 401956],
    ![61324/121, 853367/121, 14785796/225, 13808656/49],
    ![61324/121, 853367/121, 14785796/225, 13808656/49],
    ![1640767/3362, 10805516/1681, 48418840/841, 13808656/49],
    ![1330489/3362, 10805516/1681, 48418840/841, 13808656/49],
    ![1330489/3362, 7652644/1323, 51592497/1058, 239121],
    ![1330489/3362, 30778769/5476, 762875/16, 134812398/605],
    ![25627/74, 30778769/5476, 762875/16, 134812398/605],
    ![462882/1369, 30778769/5476, 762875/16, 134812398/605],
    ![459151/1369, 30778769/5476, 762875/16, 134812398/605]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 19, 0, 3, 23, 22, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 1 257319 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 8941, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover900000⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_2_1529
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_20_73_5660
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_145_7920
    · exact Checkpoint.EarlyJoinFreeRows.free_41_119_41691
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨50/100, 60/100, [369682277, 369214345, 369708050, 369420357, 367979526, 369140742, 369184540, 369213117, 161390450, 162265921, 162320967, 162127482, 70659054, 79794220, 77671543, 103172481, 113643319, 113407496, 131941167, 179312344, 239402518], [933578, 934861, 933508, 934296, 938246, 935063, 934943, 934865, 2378153, 2363594, 2362678, 2365896, 5675297, 5001483, 5148122, 3821812, 3452497, 3460686, 2947442, 2120558, 1535752],
  ![127079644604760, 1601180678072, 215462266200, 4117078700], 208716909021465950⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 14, 14, 11, 10, 10, 8, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.NearLight0


namespace Lower6960.EarlyJoinMainCases.CubicSingletons0
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank1 1559, bank8 1694, bank14 1831, bank23 1898, bank26 2102, bank32 2243, bank44 2409, bank54 2755, bank65 3612, bank84 5564, bank95 3103, bank137 3540, bank121 32187, bank150 6517, bank210 11036, bank183 54742, bank174 148759, bank169 292467] i
  head := src1389
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14350, 170644, 794493, 4170405],
    ![23965/2, 281995/2, 638439, 3339721],
    ![17372/3, 67882, 629864, 3339721],
    ![3599, 40867, 2963596/9, 14967628/9],
    ![60658/25, 704324/25, 211251, 1104601],
    ![16211/9, 187988/9, 211251, 1104601],
    ![18775/16, 210815/16, 396682/3, 644809],
    ![89110/121, 980940/121, 4445344/49, 21725930/49],
    ![89110/121, 980940/121, 4445344/49, 21725930/49],
    ![63754/121, 81388/11, 543881/8, 21725930/49],
    ![63754/121, 81388/11, 543881/8, 12235129/36],
    ![63754/121, 74524/11, 64248, 3722192/15],
    ![671521/1681, 74524/11, 64248, 3722192/15],
    ![671521/1681, 9762496/1681, 43940216/841, 205572248/841],
    ![671521/1681, 7147350/1369, 128641044/2809, 7612081/36],
    ![954471/2738, 7147350/1369, 128641044/2809, 7612081/36],
    ![462882/1369, 7147350/1369, 128641044/2809, 7612081/36],
    ![459151/1369, 7147350/1369, 128641044/2809, 7612081/36]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 4 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7886, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1389⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_1_1559
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_4_26_2102
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_121_32187
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [350955598, 350568183, 350110000, 350459613, 349825079, 348928807, 348935220, 172948280, 172941348, 173109391, 172856010, 76961712, 83025944, 108699584, 108772278, 128355571, 175385984, 236394243], [984915, 985977, 987233, 986275, 988014, 990471, 990453, 2197321, 2197405, 2195378, 2198434, 5197159, 4803625, 3624162, 3621638, 3030770, 2167918, 1560493],
  ![125482792069260, 1604430804852, 212754818700, 4311562780], 194354853151568889⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 14, 13, 10, 10, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons0


namespace Lower6960.EarlyJoinMainCases.CubicSingletons1
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 16, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank2 1529, bank8 1694, bank14 1831, bank23 1898, bank25 2129, bank32 2243, bank44 2409, bank54 2755, bank65 3612, bank73 5660, bank95 3103, bank137 3540, bank121 32187, bank152 6378, bank198 9780, bank183 54742, bank210 11036, bank174 148759, bank169 292467] i
  head := src1390
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14416, 169471, 793585, 4112493],
    ![23965/2, 280315/2, 634647, 3299065],
    ![17372/3, 202430/3, 629864, 3299065],
    ![3599, 40615, 2945356/9, 14785420/9],
    ![60148/25, 140938/5, 210771, 4532641/4],
    ![16211/9, 186860/9, 210771, 8736485/8],
    ![18775/16, 209495/16, 396682/3, 644809],
    ![89110/121, 974700/121, 4417120/49, 21461450/49],
    ![89110/121, 974700/121, 4417120/49, 21461450/49],
    ![77324/147, 3319420/441, 3637595/49, 21461450/49],
    ![77324/147, 3319420/441, 3637595/49, 12086185/36],
    ![77324/147, 813620/121, 318808/5, 735376/3],
    ![671521/1681, 813620/121, 318808/5, 735376/3],
    ![671521/1681, 9727720/1681, 43657304/841, 198738480/841],
    ![671521/1681, 7095560/1323, 6382228/135, 10627600/49],
    ![954471/2738, 7095560/1323, 6382228/135, 10627600/49],
    ![954471/2738, 7100310/1369, 127801044/2809, 7612081/36],
    ![462882/1369, 7100310/1369, 127801044/2809, 7612081/36],
    ![459151/1369, 7100310/1369, 127801044/2809, 7612081/36]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 5 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7790, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1390⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_2_1529
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_4_25_2129
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_20_73_5660
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_121_32187
    · exact Checkpoint.EarlyJoinFreeRows.free_41_152_6378
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [349231632, 346602378, 348114845, 348581827, 348065694, 346818044, 348928888, 140537290, 138064555, 139747580, 139708923, 80704869, 82644606, 92523122, 101762123, 102142457, 127854919, 174885331, 236012267], [989641, 996849, 992702, 991422, 992837, 996257, 990471, 2758922, 2813151, 2776241, 2777089, 4941488, 4826275, 4289281, 3881353, 3865296, 3044769, 2173957, 1563634],
  ![125280031568940, 1604843170468, 212411040300, 4617534390], 192830032385298470⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 13, 13, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons1

end Merged_CP_EarlyJoinMainPlans0

-- merge9 module CP_EarlyJoinLight
section Merged_CP_EarlyJoinLight

set_option Elab.async false

section Z6969Source0692
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.EarlyJoinPrefix
noncomputable section

open Finset Polynomial
open K1 (K)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2_2 (Active mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open EarlyJoinMain (Band)
open Research6969 Research6966
open scoped Classical BigOperators

abbrev ordinaryNearFee : ℕ := 234329630343844473
abbrev ordinaryNearOrd : ℕ := 133994566145700
abbrev ordinaryNearSeed : ℕ := 1590006772040

/-- A low-weight quadratic uses its verified light primary source and pays
all original helper zeros directly before the ordinary near terminal count. -/
theorem light_packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2334≤M.overhead.toNat) (hi : M.overhead.toNat≤2411)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinHelper.helperBank.shape
      (EarlyJoinHelper.helperCutoff M.overhead.toNat)) G)
    (slope : G.natDegree=1) (quad : jetDegree G=2) (i : Fin 56)
    (positive : 1≤seedDegree G) (width : seedDegree G≤seed i)
    (low : RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw<threshold i) :
    Nonempty (Packet F Crt ordinaryNearFee ordinaryNearOrd ordinaryNearSeed 351 6143) := by
  have prime := Stock6971Transfer.prime_of_irred known.1
  have lower := HelperWeightCap.weight_lower phys prime.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [quad,slope] at lower
  have floor : 257319≤RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw := by omega
  obtain ⟨R,J,C,A,same,pay,ms,mg,mo,covered⟩ := EarlyJoinMain.main_prefix F Crt
    EarlyJoinMainCases.NearLight0.plan EarlyJoinMainCases.NearLight0.valid Band.near
    EarlyJoinMainCases.NearLight0.price EarlyJoinMainCases.NearLight0.priced
    EarlyJoinMainCases.NearLight0.sources (by decide) lo hi noPole residues phys known quad.ge positive floor
  let T := Γ.filter (fun γ=>jetAt G (M.label γ) (F.scalar γ)=0)
  have lowPay : T.card≤lowFee :=
    low_quadratic_count F (filter_subset _ _) lo hi noPole
      (fun γ h=>residues γ (mem_filter.mp h).1) phys prime slope quad i width low
      (fun _ h=>(mem_filter.mp h).2)
  have ma (P) (h:P∈J.final) : Active P := (J.kept_geom (mem_filter.mp h).1).1
  obtain ⟨f,project⟩:=JointProjection.exists_product A (fun q h=>(mg q h).1)
  have measures := JointProjection.measures project J.final ma mo
  have md : mass J.final 0≤335 := by
    have q := ms 0
    change (mass J.final 0:ℚ)≤459151/1369 at q
    apply Nat.le_of_lt_succ
    exact_mod_cast q.trans_lt (by decide +kernel : (459151:ℚ)/1369<336)
  have mv : mass J.final 1≤5620 := by
    have q := ms 1
    change (mass J.final 1:ℚ)≤30778769/5476 at q
    apply Nat.le_of_lt_succ
    exact_mod_cast q.trans_lt (by decide +kernel : (30778769:ℚ)/5476<5621)
  let price := EarlyJoinMainCases.NearLight0.price
  let extra := (ordinaryNearOrd-price.retainedCredit 0)*335+(ordinaryNearSeed-price.retainedCredit 1)*5620
  have adj : ordinaryNearOrd*f.natDegree+ordinaryNearSeed*K1_14_4.seedDegree f≤
      price.charge J.final+extra := by
    have p0:=Nat.mul_le_mul_left ordinaryNearOrd measures.1
    have p1:=Nat.mul_le_mul_left ordinaryNearSeed measures.2
    have q0 := EarlyJoinPairExit.compensate ordinaryNearOrd (price.retainedCredit 0) (mass J.final 0) 335 md
    have q1 := EarlyJoinPairExit.compensate ordinaryNearSeed (price.retainedCredit 1) (mass J.final 1) 5620 mv
    unfold EarlyJoinMain.Pricing.charge extra
    simp only [Fin.sum_univ_four]
    omega
  have bill : price.fee+extra+lowFee≤ordinaryNearFee := by decide +kernel
  change C.paid.card+price.charge J.final≤price.fee at pay
  refine ⟨⟨C.paid∪T,A,f,project,fun q h=>(mg q h).1,fun q h=>(mg q h).2,
    (measures.1.trans md).trans (by decide),(measures.2.trans mv).trans (by decide),?_,?_⟩⟩
  · have union:=card_union_le C.paid T
    omega
  · intro γ hγ
    by_cases root : jetAt G (M.label γ) (F.scalar γ)=0
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨hγ,root⟩))
    · have inMain : γ∈R.marks := mem_filter.mpr ⟨hγ,by simpa only [same] using root⟩
      rcases covered γ inMain with p|on
      · exact Or.inl (mem_union_left _ p)
      · exact Or.inr on

end
end Lower6960.EarlyJoinPrefix
end Z6969Source0692

end Merged_CP_EarlyJoinLight

-- merge9 module CP_Batch_EarlyJoinPhysical26_5c07d4506b2688a4
section Merged_CP_Batch_EarlyJoinPhysical26_5c07d4506b2688a4

/- Transported from Checkpoint.EarlyJoinPhysical26. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1190 : Request := ⟨⟨⟨556,772,170,7131⟩,5255817068544,9968090926⟩,10,3,2,436323,17⟩

theorem cover1190 : Cover (Triangular src1190) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1191 : Request := ⟨⟨⟨556,772,170,7228⟩,5255817068544,9968090926⟩,10,3,2,436413,16⟩

theorem cover1191 : Cover (Triangular src1191) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1192 : Request := ⟨⟨⟨556,772,170,7326⟩,5255817068544,9968090926⟩,10,3,2,436495,15⟩

theorem cover1192 : Cover (Triangular src1192) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1193 : Request := ⟨⟨⟨556,772,170,7426⟩,5255817068544,9968090926⟩,10,3,2,436571,14⟩

theorem cover1193 : Cover (Triangular src1193) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1194 : Request := ⟨⟨⟨556,772,170,7526⟩,5255817068544,9968090926⟩,10,3,2,436642,13⟩

theorem cover1194 : Cover (Triangular src1194) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1195 : Request := ⟨⟨⟨556,772,170,7627⟩,5255817068544,9968090926⟩,10,3,2,436707,12⟩

theorem cover1195 : Cover (Triangular src1195) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1196 : Request := ⟨⟨⟨556,772,170,7728⟩,5255817068544,9968090926⟩,10,3,2,436766,11⟩

theorem cover1196 : Cover (Triangular src1196) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1197 : Request := ⟨⟨⟨556,772,170,7830⟩,5255817068544,9968090926⟩,10,3,2,436820,10⟩

theorem cover1197 : Cover (Triangular src1197) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1198 : Request := ⟨⟨⟨556,772,170,7933⟩,5255817068544,9968090926⟩,10,3,2,436868,9⟩

theorem cover1198 : Cover (Triangular src1198) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1199 : Request := ⟨⟨⟨556,772,170,8037⟩,5255817068544,9968090926⟩,10,3,2,436910,8⟩

theorem cover1199 : Cover (Triangular src1199) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1200 : Request := ⟨⟨⟨556,772,170,8141⟩,5255817068544,9968090926⟩,10,3,2,436947,7⟩

theorem cover1200 : Cover (Triangular src1200) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1201 : Request := ⟨⟨⟨556,772,170,8247⟩,5255817068544,9968090926⟩,10,3,2,436975,6⟩

theorem cover1201 : Cover (Triangular src1201) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1202 : Request := ⟨⟨⟨556,772,170,8353⟩,5255817068544,9968090926⟩,10,3,2,436998,5⟩

theorem cover1202 : Cover (Triangular src1202) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1203 : Request := ⟨⟨⟨556,772,170,8460⟩,5255817068544,9968090926⟩,10,3,2,437016,4⟩

theorem cover1203 : Cover (Triangular src1203) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1204 : Request := ⟨⟨⟨556,772,170,8567⟩,5255817068544,9968090926⟩,10,3,2,437028,3⟩

theorem cover1204 : Cover (Triangular src1204) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1205 : Request := ⟨⟨⟨556,772,170,8675⟩,5255817068544,9968090926⟩,10,3,2,437036,2⟩

theorem cover1205 : Cover (Triangular src1205) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1206 : Request := ⟨⟨⟨560,781,169,25043⟩,5316921262080,10299257375⟩,0,4,1,514639,1⟩

theorem cover1206 : Cover (Triangular src1206) 2411 2334 [2351, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1207 : Request := ⟨⟨⟨560,781,169,28173⟩,5316921262080,10299257375⟩,1,4,1,514639,1⟩

theorem cover1207 : Cover (Triangular src1207) 2411 2334 [2342, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1208 : Request := ⟨⟨⟨690,962,208,28173⟩,9921631092736,23645774460⟩,2,4,1,514639,1⟩

theorem cover1208 : Cover (Triangular src1208) 2411 2334 [2339, 2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1209 : Request := ⟨⟨⟨560,781,169,45124⟩,5316921262080,10299257375⟩,3,4,1,514639,1⟩

theorem cover1209 : Cover (Triangular src1209) 2411 2334 [2351, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1210 : Request := ⟨⟨⟨690,962,208,31694⟩,9921631092736,23645774460⟩,3,4,1,514639,1⟩

theorem cover1210 : Cover (Triangular src1210) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1211 : Request := ⟨⟨⟨825,1151,248,40111⟩,16903818182656,48256472894⟩,6,4,1,514639,1⟩

theorem cover1211 : Cover (Triangular src1211) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1212 : Request := ⟨⟨⟨1200,1674,368,45124⟩,52718727069696,218807905514⟩,10,4,1,514639,1⟩

theorem cover1212 : Cover (Triangular src1212) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1213 : Request := ⟨⟨⟨1450,2023,445,50764⟩,92998964346880,466511127281⟩,13,4,1,514639,1⟩

theorem cover1213 : Cover (Triangular src1213) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1214 : Request := ⟨⟨⟨2100,2930,632,81311⟩,278060332482560,2019119590628⟩,25,4,1,514639,1⟩

theorem cover1214 : Cover (Triangular src1214) 2411 2334 [2343, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1217 : Request := ⟨⟨⟨4800,6697,1474,164837⟩,3367547627110400,55891290082931⟩,65,4,1,514639,1⟩

theorem cover1217 : Cover (Triangular src1217) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1218 : Request := ⟨⟨⟨6900,9626,2118,264035⟩,9997036108906496,238415548481346⟩,110,4,1,514639,1⟩

theorem cover1218 : Cover (Triangular src1218) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1219 : Request := ⟨⟨⟨690,963,212,22261⟩,10065769922560,24078187611⟩,0,4,1,514639,2⟩

theorem cover1219 : Cover (Triangular src1219) 2411 2334 [2341, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1220 : Request := ⟨⟨⟨690,963,208,25043⟩,9921631092736,23724874690⟩,1,4,1,514639,2⟩

theorem cover1220 : Cover (Triangular src1220) 2411 2334 [2344, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1221 : Request := ⟨⟨⟨690,962,208,31694⟩,9921631092736,23645774460⟩,3,4,1,514639,2⟩

theorem cover1221 : Cover (Triangular src1221) 2411 2334 [2347, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1222 : Request := ⟨⟨⟨1000,1395,307,40111⟩,30557599170560,105715278267⟩,8,4,1,514639,2⟩

theorem cover1222 : Cover (Triangular src1222) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1223 : Request := ⟨⟨⟨1450,2023,436,50764⟩,91566841790464,459151377566⟩,13,4,1,514639,2⟩

theorem cover1223 : Cover (Triangular src1223) 2411 2334 [2338, 2353, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1224 : Request := ⟨⟨⟨1750,2441,537,64247⟩,163381988556800,988269431527⟩,20,4,1,514639,2⟩

theorem cover1224 : Cover (Triangular src1224) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1225 : Request := ⟨⟨⟨1750,2441,537,130242⟩,163381988556800,988269431527⟩,32,4,1,514639,2⟩

theorem cover1225 : Cover (Triangular src1225) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1227 : Request := ⟨⟨⟨3950,5511,1189,130242⟩,1848744952463360,25241028863276⟩,50,4,1,514639,2⟩

theorem cover1227 : Cover (Triangular src1227) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical10. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src532 : Request := ⟨⟨⟨1750,2442,527,130242⟩,161065121873920,975196209190⟩,2,2,1,308107,10⟩

theorem cover532 : Cover (Triangular src532) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src533 : Request := ⟨⟨⟨2100,2930,632,146522⟩,278060332482560,2019119590628⟩,4,2,1,308107,10⟩

theorem cover533 : Cover (Triangular src533) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src534 : Request := ⟨⟨⟨2100,2930,632,185441⟩,278060332482560,2019119590628⟩,6,2,1,308107,10⟩

theorem cover534 : Cover (Triangular src534) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src535 : Request := ⟨⟨⟨2600,3628,783,164837⟩,527755772952576,4745819470168⟩,6,2,1,308107,10⟩

theorem cover535 : Cover (Triangular src535) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src536 : Request := ⟨⟨⟨3200,4465,963,208621⟩,983050615259136,10877088344236⟩,10,2,1,308107,10⟩

theorem cover536 : Cover (Triangular src536) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src537 : Request := ⟨⟨⟨2600,3628,783,334168⟩,527755772952576,4745819470168⟩,13,2,1,308107,10⟩

theorem cover537 : Cover (Triangular src537) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src538 : Request := ⟨⟨⟨3950,5512,1189,234698⟩,1848744952463360,25255771038451⟩,13,2,1,308107,10⟩

theorem cover538 : Cover (Triangular src538) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src539 : Request := ⟨⟨⟨3950,5512,1189,264035⟩,1848744952463360,25255771038451⟩,16,2,1,308107,10⟩

theorem cover539 : Cover (Triangular src539) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src540 : Request := ⟨⟨⟨4800,6698,1445,297039⟩,3317023033262080,55058665830093⟩,20,2,1,308107,10⟩

theorem cover540 : Cover (Triangular src540) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src541 : Request := ⟨⟨⟨1450,2023,436,115771⟩,91566841790464,459151377566⟩,0,2,1,308161,9⟩

theorem cover541 : Cover (Triangular src541) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src542 : Request := ⟨⟨⟨1750,2442,518,130242⟩,158964379549696,962176592398⟩,1,2,1,308161,9⟩

theorem cover542 : Cover (Triangular src542) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src543 : Request := ⟨⟨⟨2100,2930,632,130242⟩,278060332482560,2019119590628⟩,2,2,1,308161,9⟩

theorem cover543 : Cover (Triangular src543) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src544 : Request := ⟨⟨⟨2100,2930,632,146522⟩,278060332482560,2019119590628⟩,3,2,1,308161,9⟩

theorem cover544 : Cover (Triangular src544) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src545 : Request := ⟨⟨⟨1750,2442,527,185441⟩,161065121873920,975196209190⟩,4,2,1,308161,9⟩

theorem cover545 : Cover (Triangular src545) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src546 : Request := ⟨⟨⟨2100,2930,622,164837⟩,274699477319680,1994139134137⟩,4,2,1,308161,9⟩

theorem cover546 : Cover (Triangular src546) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src547 : Request := ⟨⟨⟨2600,3628,783,208621⟩,527755772952576,4745819470168⟩,8,2,1,308161,9⟩

theorem cover547 : Cover (Triangular src547) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src548 : Request := ⟨⟨⟨3200,4465,947,234698⟩,970564165959680,10735676910569⟩,10,2,1,308161,9⟩

theorem cover548 : Cover (Triangular src548) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src549 : Request := ⟨⟨⟨3200,4465,963,264035⟩,983050615259136,10877088344236⟩,13,2,1,308161,9⟩

theorem cover549 : Cover (Triangular src549) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src550 : Request := ⟨⟨⟨3200,4465,963,334168⟩,983050615259136,10877088344236⟩,16,2,1,308161,9⟩

theorem cover550 : Cover (Triangular src550) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src551 : Request := ⟨⟨⟨4800,6698,1421,334168⟩,3274891856707584,54342858960622⟩,20,2,1,308161,9⟩

theorem cover551 : Cover (Triangular src551) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src552 : Request := ⟨⟨⟨1750,2442,527,115771⟩,161065121873920,975196209190⟩,0,2,1,308209,8⟩

theorem cover552 : Cover (Triangular src552) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src553 : Request := ⟨⟨⟨1750,2442,527,130242⟩,161065121873920,975196209190⟩,1,2,1,308209,8⟩

theorem cover553 : Cover (Triangular src553) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src554 : Request := ⟨⟨⟨1750,2442,527,146522⟩,161065121873920,975196209190⟩,2,2,1,308209,8⟩

theorem cover554 : Cover (Triangular src554) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src555 : Request := ⟨⟨⟨2100,2930,632,164837⟩,278060332482560,2019119590628⟩,4,2,1,308209,8⟩

theorem cover555 : Cover (Triangular src555) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src556 : Request := ⟨⟨⟨2100,2930,632,208621⟩,278060332482560,2019119590628⟩,6,2,1,308209,8⟩

theorem cover556 : Cover (Triangular src556) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src557 : Request := ⟨⟨⟨2600,3628,783,185441⟩,527755772952576,4745819470168⟩,6,2,1,308209,8⟩

theorem cover557 : Cover (Triangular src557) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src558 : Request := ⟨⟨⟨2600,3628,783,264035⟩,527755772952576,4745819470168⟩,10,2,1,308209,8⟩

theorem cover558 : Cover (Triangular src558) 2411 2334 [2337, 2349, 2382, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src559 : Request := ⟨⟨⟨3200,4465,963,234698⟩,983050615259136,10877088344236⟩,10,2,1,308209,8⟩

theorem cover559 : Cover (Triangular src559) 2411 2334 [2339, 2355, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src560 : Request := ⟨⟨⟨3950,5512,1189,264035⟩,1848744952463360,25255771038451⟩,13,2,1,308209,8⟩

theorem cover560 : Cover (Triangular src560) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src561 : Request := ⟨⟨⟨3950,5512,1189,297039⟩,1848744952463360,25255771038451⟩,16,2,1,308209,8⟩

theorem cover561 : Cover (Triangular src561) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src562 : Request := ⟨⟨⟨4800,6698,1445,334168⟩,3317023033262080,55058665830093⟩,20,2,1,308209,8⟩

theorem cover562 : Cover (Triangular src562) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src563 : Request := ⟨⟨⟨1450,2023,436,130242⟩,91566841790464,459151377566⟩,0,2,1,308251,7⟩

theorem cover563 : Cover (Triangular src563) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src564 : Request := ⟨⟨⟨1750,2442,518,146522⟩,158964379549696,962176592398⟩,1,2,1,308251,7⟩

theorem cover564 : Cover (Triangular src564) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src565 : Request := ⟨⟨⟨2100,2930,632,146522⟩,278060332482560,2019119590628⟩,2,2,1,308251,7⟩

theorem cover565 : Cover (Triangular src565) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src566 : Request := ⟨⟨⟨2100,2930,622,164837⟩,274699477319680,1994139134137⟩,3,2,1,308251,7⟩

theorem cover566 : Cover (Triangular src566) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical9. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src497 : Request := ⟨⟨⟨5700,7954,1716,334168⟩,5553838907981824,109473260530676⟩,32,2,1,307836,14⟩

theorem cover497 : Cover (Triangular src497) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src498 : Request := ⟨⟨⟨1750,2442,527,81311⟩,161065121873920,975196209190⟩,0,2,1,307912,13⟩

theorem cover498 : Cover (Triangular src498) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src499 : Request := ⟨⟨⟨1750,2442,527,91474⟩,161065121873920,975196209190⟩,1,2,1,307912,13⟩

theorem cover499 : Cover (Triangular src499) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src500 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,2,2,1,307912,13⟩

theorem cover500 : Cover (Triangular src500) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src501 : Request := ⟨⟨⟨2100,2930,632,115771⟩,278060332482560,2019119590628⟩,4,2,1,307912,13⟩

theorem cover501 : Cover (Triangular src501) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src502 : Request := ⟨⟨⟨2100,2930,632,146522⟩,278060332482560,2019119590628⟩,6,2,1,307912,13⟩

theorem cover502 : Cover (Triangular src502) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src503 : Request := ⟨⟨⟨3200,4465,963,164837⟩,983050615259136,10877088344236⟩,10,2,1,307912,13⟩

theorem cover503 : Cover (Triangular src503) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src504 : Request := ⟨⟨⟨2600,3628,783,264035⟩,527755772952576,4745819470168⟩,13,2,1,307912,13⟩

theorem cover504 : Cover (Triangular src504) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src505 : Request := ⟨⟨⟨3950,5512,1189,208621⟩,1848744952463360,25255771038451⟩,16,2,1,307912,13⟩

theorem cover505 : Cover (Triangular src505) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src506 : Request := ⟨⟨⟨4800,6698,1445,234698⟩,3317023033262080,55058665830093⟩,20,2,1,307912,13⟩

theorem cover506 : Cover (Triangular src506) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src507 : Request := ⟨⟨⟨3950,5512,1169,422931⟩,1824966114017280,24923274283249⟩,25,2,1,307912,13⟩

theorem cover507 : Cover (Triangular src507) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src508 : Request := ⟨⟨⟨1750,2442,527,91474⟩,161065121873920,975196209190⟩,0,2,1,307983,12⟩

theorem cover508 : Cover (Triangular src508) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src509 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,1,2,1,307983,12⟩

theorem cover509 : Cover (Triangular src509) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src510 : Request := ⟨⟨⟨1750,2442,527,115771⟩,161065121873920,975196209190⟩,2,2,1,307983,12⟩

theorem cover510 : Cover (Triangular src510) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src511 : Request := ⟨⟨⟨1750,2442,527,130242⟩,161065121873920,975196209190⟩,3,2,1,307983,12⟩

theorem cover511 : Cover (Triangular src511) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src512 : Request := ⟨⟨⟨1750,2442,527,146522⟩,161065121873920,975196209190⟩,4,2,1,307983,12⟩

theorem cover512 : Cover (Triangular src512) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src513 : Request := ⟨⟨⟨2100,2930,632,164837⟩,278060332482560,2019119590628⟩,6,2,1,307983,12⟩

theorem cover513 : Cover (Triangular src513) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src514 : Request := ⟨⟨⟨2600,3628,783,164837⟩,527755772952576,4745819470168⟩,8,2,1,307983,12⟩

theorem cover514 : Cover (Triangular src514) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src515 : Request := ⟨⟨⟨3200,4465,947,185441⟩,970564165959680,10735676910569⟩,10,2,1,307983,12⟩

theorem cover515 : Cover (Triangular src515) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src516 : Request := ⟨⟨⟨3200,4465,963,208621⟩,983050615259136,10877088344236⟩,13,2,1,307983,12⟩

theorem cover516 : Cover (Triangular src516) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src517 : Request := ⟨⟨⟨3950,5512,1189,297039⟩,1848744952463360,25255771038451⟩,20,2,1,307983,12⟩

theorem cover517 : Cover (Triangular src517) 2411 2334 [2339, 2355, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src518 : Request := ⟨⟨⟨5700,7954,1716,297039⟩,5553838907981824,109473260530676⟩,25,2,1,307983,12⟩

theorem cover518 : Cover (Triangular src518) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src519 : Request := ⟨⟨⟨1450,2023,436,102908⟩,91566841790464,459151377566⟩,0,2,1,308048,11⟩

theorem cover519 : Cover (Triangular src519) 2411 2334 [2338, 2353, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src520 : Request := ⟨⟨⟨1750,2442,518,115771⟩,158964379549696,962176592398⟩,1,2,1,308048,11⟩

theorem cover520 : Cover (Triangular src520) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src521 : Request := ⟨⟨⟨1750,2442,518,146522⟩,158964379549696,962176592398⟩,3,2,1,308048,11⟩

theorem cover521 : Cover (Triangular src521) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src522 : Request := ⟨⟨⟨2100,2930,622,130242⟩,274699477319680,1994139134137⟩,3,2,1,308048,11⟩

theorem cover522 : Cover (Triangular src522) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src523 : Request := ⟨⟨⟨1750,2442,527,164837⟩,161065121873920,975196209190⟩,4,2,1,308048,11⟩

theorem cover523 : Cover (Triangular src523) 2411 2334 [2338, 2353, 2395, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src524 : Request := ⟨⟨⟨2600,3628,783,208621⟩,527755772952576,4745819470168⟩,10,2,1,308048,11⟩

theorem cover524 : Cover (Triangular src524) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src525 : Request := ⟨⟨⟨3200,4465,963,185441⟩,983050615259136,10877088344236⟩,10,2,1,308048,11⟩

theorem cover525 : Cover (Triangular src525) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src526 : Request := ⟨⟨⟨3200,4465,963,297039⟩,983050615259136,10877088344236⟩,16,2,1,308048,11⟩

theorem cover526 : Cover (Triangular src526) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src527 : Request := ⟨⟨⟨3950,5512,1169,264035⟩,1824966114017280,24923274283249⟩,16,2,1,308048,11⟩

theorem cover527 : Cover (Triangular src527) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src528 : Request := ⟨⟨⟨4800,6698,1421,297039⟩,3274891856707584,54342858960622⟩,20,2,1,308048,11⟩

theorem cover528 : Cover (Triangular src528) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src529 : Request := ⟨⟨⟨5700,7954,1716,334168⟩,5553838907981824,109473260530676⟩,25,2,1,308048,11⟩

theorem cover529 : Cover (Triangular src529) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src530 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,0,2,1,308107,10⟩

theorem cover530 : Cover (Triangular src530) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src531 : Request := ⟨⟨⟨1750,2442,527,115771⟩,161065121873920,975196209190⟩,1,2,1,308107,10⟩

theorem cover531 : Cover (Triangular src531) 2411 2334 [2338, 2353, 2395, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical8. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src462 : Request := ⟨⟨⟨3200,4465,963,130242⟩,983050615259136,10877088344236⟩,13,2,1,307566,17⟩

theorem cover462 : Cover (Triangular src462) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src463 : Request := ⟨⟨⟨4800,6698,1445,164837⟩,3317023033262080,55058665830093⟩,20,2,1,307566,17⟩

theorem cover463 : Cover (Triangular src463) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src464 : Request := ⟨⟨⟨5700,7954,1716,234698⟩,5553838907981824,109473260530676⟩,32,2,1,307566,17⟩

theorem cover464 : Cover (Triangular src464) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src465 : Request := ⟨⟨⟨1450,2023,436,64247⟩,91566841790464,459151377566⟩,0,2,1,307664,16⟩

theorem cover465 : Cover (Triangular src465) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src466 : Request := ⟨⟨⟨1750,2442,527,72277⟩,161065121873920,975196209190⟩,1,2,1,307664,16⟩

theorem cover466 : Cover (Triangular src466) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src467 : Request := ⟨⟨⟨2100,2930,632,72277⟩,278060332482560,2019119590628⟩,2,2,1,307664,16⟩

theorem cover467 : Cover (Triangular src467) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src468 : Request := ⟨⟨⟨2100,2930,632,81311⟩,278060332482560,2019119590628⟩,3,2,1,307664,16⟩

theorem cover468 : Cover (Triangular src468) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src469 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,4,2,1,307664,16⟩

theorem cover469 : Cover (Triangular src469) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src470 : Request := ⟨⟨⟨2100,2930,632,91474⟩,278060332482560,2019119590628⟩,4,2,1,307664,16⟩

theorem cover470 : Cover (Triangular src470) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src471 : Request := ⟨⟨⟨2600,3628,783,115771⟩,527755772952576,4745819470168⟩,8,2,1,307664,16⟩

theorem cover471 : Cover (Triangular src471) 2411 2334 [2338, 2353, 2395, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src472 : Request := ⟨⟨⟨3200,4465,947,130242⟩,970564165959680,10735676910569⟩,10,2,1,307664,16⟩

theorem cover472 : Cover (Triangular src472) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src473 : Request := ⟨⟨⟨3200,4465,963,146522⟩,983050615259136,10877088344236⟩,13,2,1,307664,16⟩

theorem cover473 : Cover (Triangular src473) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src474 : Request := ⟨⟨⟨4800,6698,1445,185441⟩,3317023033262080,55058665830093⟩,20,2,1,307664,16⟩

theorem cover474 : Cover (Triangular src474) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src475 : Request := ⟨⟨⟨5700,7954,1716,264035⟩,5553838907981824,109473260530676⟩,32,2,1,307664,16⟩

theorem cover475 : Cover (Triangular src475) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src476 : Request := ⟨⟨⟨1450,2023,436,72277⟩,91566841790464,459151377566⟩,0,2,1,307754,15⟩

theorem cover476 : Cover (Triangular src476) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src477 : Request := ⟨⟨⟨1750,2442,518,81311⟩,158964379549696,962176592398⟩,1,2,1,307754,15⟩

theorem cover477 : Cover (Triangular src477) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src478 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,3,2,1,307754,15⟩

theorem cover478 : Cover (Triangular src478) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src479 : Request := ⟨⟨⟨2100,2930,632,91474⟩,278060332482560,2019119590628⟩,3,2,1,307754,15⟩

theorem cover479 : Cover (Triangular src479) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src480 : Request := ⟨⟨⟨1750,2442,527,115771⟩,161065121873920,975196209190⟩,4,2,1,307754,15⟩

theorem cover480 : Cover (Triangular src480) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src481 : Request := ⟨⟨⟨2100,2930,622,102908⟩,274699477319680,1994139134137⟩,4,2,1,307754,15⟩

theorem cover481 : Cover (Triangular src481) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src482 : Request := ⟨⟨⟨2600,3628,783,130242⟩,527755772952576,4745819470168⟩,8,2,1,307754,15⟩

theorem cover482 : Cover (Triangular src482) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src483 : Request := ⟨⟨⟨3200,4465,947,146522⟩,970564165959680,10735676910569⟩,10,2,1,307754,15⟩

theorem cover483 : Cover (Triangular src483) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src484 : Request := ⟨⟨⟨3200,4465,963,164837⟩,983050615259136,10877088344236⟩,13,2,1,307754,15⟩

theorem cover484 : Cover (Triangular src484) 2411 2334 [2337, 2349, 2382, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src485 : Request := ⟨⟨⟨4800,6698,1445,208621⟩,3317023033262080,55058665830093⟩,20,2,1,307754,15⟩

theorem cover485 : Cover (Triangular src485) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src486 : Request := ⟨⟨⟨5700,7954,1716,297039⟩,5553838907981824,109473260530676⟩,32,2,1,307754,15⟩

theorem cover486 : Cover (Triangular src486) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src487 : Request := ⟨⟨⟨1450,2023,436,81311⟩,91566841790464,459151377566⟩,0,2,1,307836,14⟩

theorem cover487 : Cover (Triangular src487) 2411 2334 [2339, 2357, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src488 : Request := ⟨⟨⟨2100,2931,632,81311⟩,278060332482560,2021337557218⟩,1,2,1,307836,14⟩

theorem cover488 : Cover (Triangular src488) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src489 : Request := ⟨⟨⟨2100,2930,632,91474⟩,278060332482560,2019119590628⟩,2,2,1,307836,14⟩

theorem cover489 : Cover (Triangular src489) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src490 : Request := ⟨⟨⟨1750,2442,518,115771⟩,158964379549696,962176592398⟩,3,2,1,307836,14⟩

theorem cover490 : Cover (Triangular src490) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src491 : Request := ⟨⟨⟨2100,2930,622,102908⟩,274699477319680,1994139134137⟩,3,2,1,307836,14⟩

theorem cover491 : Cover (Triangular src491) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src492 : Request := ⟨⟨⟨2600,3628,770,130242⟩,521059839508480,4684185417862⟩,6,2,1,307836,14⟩

theorem cover492 : Cover (Triangular src492) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src493 : Request := ⟨⟨⟨2600,3628,783,164837⟩,527755772952576,4745819470168⟩,10,2,1,307836,14⟩

theorem cover493 : Cover (Triangular src493) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src494 : Request := ⟨⟨⟨3200,4465,963,146522⟩,983050615259136,10877088344236⟩,10,2,1,307836,14⟩

theorem cover494 : Cover (Triangular src494) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src495 : Request := ⟨⟨⟨3950,5512,1189,164837⟩,1848744952463360,25255771038451⟩,13,2,1,307836,14⟩

theorem cover495 : Cover (Triangular src495) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src496 : Request := ⟨⟨⟨5700,7954,1716,264035⟩,5553838907981824,109473260530676⟩,25,2,1,307836,14⟩

theorem cover496 : Cover (Triangular src496) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical7. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src419 : Request := ⟨⟨⟨2600,3628,783,81311⟩,527755772952576,4745819470168⟩,10,2,1,307237,20⟩

theorem cover419 : Cover (Triangular src419) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src420 : Request := ⟨⟨⟨3950,5512,1189,115771⟩,1848744952463360,25255771038451⟩,20,2,1,307237,20⟩

theorem cover420 : Cover (Triangular src420) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src421 : Request := ⟨⟨⟨4800,6698,1445,475797⟩,3317023033262080,55058665830093⟩,40,2,1,307237,20⟩

theorem cover421 : Cover (Triangular src421) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src422 : Request := ⟨⟨⟨6900,9629,2077,185441⟩,9849424459857920,235044796335102⟩,40,2,1,307237,20⟩

theorem cover422 : Cover (Triangular src422) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src423 : Request := ⟨⟨⟨6900,9628,2077,1085143⟩,9849424459857920,234966243278304⟩,65,2,1,307237,20⟩

theorem cover423 : Cover (Triangular src423) 2411 2334 [2335, 2341, 2358, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src424 : Request := ⟨⟨⟨10000,13955,3010,297039⟩,29974681586237440,1036603432174989⟩,65,2,1,307237,20⟩

theorem cover424 : Cover (Triangular src424) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src433 : Request := ⟨⟨⟨1450,2023,436,45124⟩,91566841790464,459151377566⟩,0,2,1,307353,19⟩

theorem cover433 : Cover (Triangular src433) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src434 : Request := ⟨⟨⟨1750,2442,527,50764⟩,161065121873920,975196209190⟩,1,2,1,307353,19⟩

theorem cover434 : Cover (Triangular src434) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src435 : Request := ⟨⟨⟨2100,2930,632,57109⟩,278060332482560,2019119590628⟩,3,2,1,307353,19⟩

theorem cover435 : Cover (Triangular src435) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src436 : Request := ⟨⟨⟨2100,2930,632,64247⟩,278060332482560,2019119590628⟩,4,2,1,307353,19⟩

theorem cover436 : Cover (Triangular src436) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src437 : Request := ⟨⟨⟨2600,3628,783,81311⟩,527755772952576,4745819470168⟩,8,2,1,307353,19⟩

theorem cover437 : Cover (Triangular src437) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src438 : Request := ⟨⟨⟨3200,4465,963,102908⟩,983050615259136,10877088344236⟩,13,2,1,307353,19⟩

theorem cover438 : Cover (Triangular src438) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src439 : Request := ⟨⟨⟨5700,7954,1716,185441⟩,5553838907981824,109473260530676⟩,32,2,1,307353,19⟩

theorem cover439 : Cover (Triangular src439) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src440 : Request := ⟨⟨⟨6900,9628,2077,1220785⟩,9849424459857920,234966243278304⟩,65,2,1,307353,19⟩

theorem cover440 : Cover (Triangular src440) 2411 2334 [2335, 2340, 2354, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src441 : Request := ⟨⟨⟨8300,11582,2498,422931⟩,17139238515245056,491880571317053⟩,65,2,1,307353,19⟩

theorem cover441 : Cover (Triangular src441) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src442 : Request := ⟨⟨⟨10000,13955,3010,334168⟩,29974681586237440,1036603432174989⟩,65,2,1,307353,19⟩

theorem cover442 : Cover (Triangular src442) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src443 : Request := ⟨⟨⟨1450,2023,436,50764⟩,91566841790464,459151377566⟩,0,2,1,307462,18⟩

theorem cover443 : Cover (Triangular src443) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src444 : Request := ⟨⟨⟨1750,2442,527,57109⟩,161065121873920,975196209190⟩,1,2,1,307462,18⟩

theorem cover444 : Cover (Triangular src444) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src445 : Request := ⟨⟨⟨1750,2442,527,64247⟩,161065121873920,975196209190⟩,2,2,1,307462,18⟩

theorem cover445 : Cover (Triangular src445) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src446 : Request := ⟨⟨⟨2100,2930,632,64247⟩,278060332482560,2019119590628⟩,3,2,1,307462,18⟩

theorem cover446 : Cover (Triangular src446) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src447 : Request := ⟨⟨⟨1750,2442,527,81311⟩,161065121873920,975196209190⟩,4,2,1,307462,18⟩

theorem cover447 : Cover (Triangular src447) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src448 : Request := ⟨⟨⟨2100,2930,632,72277⟩,278060332482560,2019119590628⟩,4,2,1,307462,18⟩

theorem cover448 : Cover (Triangular src448) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src449 : Request := ⟨⟨⟨2600,3628,783,91474⟩,527755772952576,4745819470168⟩,8,2,1,307462,18⟩

theorem cover449 : Cover (Triangular src449) 2411 2334 [2339, 2355, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src450 : Request := ⟨⟨⟨3200,4465,963,102908⟩,983050615259136,10877088344236⟩,10,2,1,307462,18⟩

theorem cover450 : Cover (Triangular src450) 2411 2334 [2343, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src451 : Request := ⟨⟨⟨3200,4465,963,115771⟩,983050615259136,10877088344236⟩,13,2,1,307462,18⟩

theorem cover451 : Cover (Triangular src451) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src452 : Request := ⟨⟨⟨4800,6698,1445,264035⟩,3317023033262080,55058665830093⟩,32,2,1,307462,18⟩

theorem cover452 : Cover (Triangular src452) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src453 : Request := ⟨⟨⟨5700,7954,1716,208621⟩,5553838907981824,109473260530676⟩,32,2,1,307462,18⟩

theorem cover453 : Cover (Triangular src453) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src454 : Request := ⟨⟨⟨1750,2442,527,57109⟩,161065121873920,975196209190⟩,0,2,1,307566,17⟩

theorem cover454 : Cover (Triangular src454) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src455 : Request := ⟨⟨⟨1750,2442,527,64247⟩,161065121873920,975196209190⟩,1,2,1,307566,17⟩

theorem cover455 : Cover (Triangular src455) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src456 : Request := ⟨⟨⟨1750,2442,527,72277⟩,161065121873920,975196209190⟩,2,2,1,307566,17⟩

theorem cover456 : Cover (Triangular src456) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src457 : Request := ⟨⟨⟨1750,2442,527,81311⟩,161065121873920,975196209190⟩,3,2,1,307566,17⟩

theorem cover457 : Cover (Triangular src457) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src458 : Request := ⟨⟨⟨1750,2442,527,91474⟩,161065121873920,975196209190⟩,4,2,1,307566,17⟩

theorem cover458 : Cover (Triangular src458) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src459 : Request := ⟨⟨⟨2100,2930,632,102908⟩,278060332482560,2019119590628⟩,6,2,1,307566,17⟩

theorem cover459 : Cover (Triangular src459) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src460 : Request := ⟨⟨⟨2600,3628,783,102908⟩,527755772952576,4745819470168⟩,8,2,1,307566,17⟩

theorem cover460 : Cover (Triangular src460) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src461 : Request := ⟨⟨⟨3200,4465,963,115771⟩,983050615259136,10877088344236⟩,10,2,1,307566,17⟩

theorem cover461 : Cover (Triangular src461) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical14. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src678 : Request := ⟨⟨⟨1200,1674,361,64247⟩,51955677528064,215563369662⟩,2,3,1,385979,5⟩

theorem cover678 : Cover (Triangular src678) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src679 : Request := ⟨⟨⟨1200,1674,361,72277⟩,51955677528064,215563369662⟩,3,3,1,385979,5⟩

theorem cover679 : Cover (Triangular src679) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src680 : Request := ⟨⟨⟨1200,1674,361,81311⟩,51955677528064,215563369662⟩,4,3,1,385979,5⟩

theorem cover680 : Cover (Triangular src680) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src681 : Request := ⟨⟨⟨1200,1674,361,102908⟩,51955677528064,215563369662⟩,6,3,1,385979,5⟩

theorem cover681 : Cover (Triangular src681) 2411 2334 [2337, 2349, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src682 : Request := ⟨⟨⟨1750,2442,518,102908⟩,158964379549696,962176592398⟩,8,3,1,385979,5⟩

theorem cover682 : Cover (Triangular src682) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src683 : Request := ⟨⟨⟨1750,2442,518,115771⟩,158964379549696,962176592398⟩,10,3,1,385979,5⟩

theorem cover683 : Cover (Triangular src683) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src684 : Request := ⟨⟨⟨2100,2930,632,102908⟩,278060332482560,2019119590628⟩,10,3,1,385979,5⟩

theorem cover684 : Cover (Triangular src684) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src685 : Request := ⟨⟨⟨3200,4465,963,185441⟩,983050615259136,10877088344236⟩,25,3,1,385979,5⟩

theorem cover685 : Cover (Triangular src685) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src686 : Request := ⟨⟨⟨10000,13954,3010,475797⟩,29974681586237440,1036364370066239⟩,85,3,1,385979,5⟩

theorem cover686 : Cover (Triangular src686) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src687 : Request := ⟨⟨⟨1000,1395,301,50764⟩,30103476895744,104105680031⟩,0,3,1,385979,6⟩

theorem cover687 : Cover (Triangular src687) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src688 : Request := ⟨⟨⟨1200,1674,361,57109⟩,51955677528064,215563369662⟩,1,3,1,385979,6⟩

theorem cover688 : Cover (Triangular src688) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src689 : Request := ⟨⟨⟨1200,1674,355,64247⟩,51296765214720,212765123946⟩,2,3,1,385979,6⟩

theorem cover689 : Cover (Triangular src689) 2411 2334 [2338, 2353, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src690 : Request := ⟨⟨⟨1200,1674,355,72277⟩,51296765214720,212765123946⟩,3,3,1,385979,6⟩

theorem cover690 : Cover (Triangular src690) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src691 : Request := ⟨⟨⟨1200,1674,355,81311⟩,51296765214720,212765123946⟩,4,3,1,385979,6⟩

theorem cover691 : Cover (Triangular src691) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src692 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,10,3,1,385979,6⟩

theorem cover692 : Cover (Triangular src692) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src693 : Request := ⟨⟨⟨3200,4465,963,146522⟩,983050615259136,10877088344236⟩,20,3,1,385979,6⟩

theorem cover693 : Cover (Triangular src693) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src694 : Request := ⟨⟨⟨3950,5512,1189,208621⟩,1848744952463360,25255771038451⟩,32,3,1,385979,6⟩

theorem cover694 : Cover (Triangular src694) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src695 : Request := ⟨⟨⟨3200,4464,963,422931⟩,983050615259136,10869251283552⟩,40,3,1,385979,6⟩

theorem cover695 : Cover (Triangular src695) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src696 : Request := ⟨⟨⟨5700,7953,1716,297039⟩,5553838907981824,109428971647179⟩,50,3,1,385979,6⟩

theorem cover696 : Cover (Triangular src696) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src697 : Request := ⟨⟨⟨8300,11581,2498,475797⟩,17139238515245056,491743896877039⟩,85,3,1,385979,6⟩

theorem cover697 : Cover (Triangular src697) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src698 : Request := ⟨⟨⟨1000,1395,301,50764⟩,30103476895744,104105680031⟩,0,3,1,385979,7⟩

theorem cover698 : Cover (Triangular src698) 2411 2334 [2345, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src699 : Request := ⟨⟨⟨1200,1674,361,57109⟩,51955677528064,215563369662⟩,2,3,1,385979,7⟩

theorem cover699 : Cover (Triangular src699) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src700 : Request := ⟨⟨⟨1200,1674,361,72277⟩,51955677528064,215563369662⟩,4,3,1,385979,7⟩

theorem cover700 : Cover (Triangular src700) 2411 2334 [2339, 2357, 2409, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src701 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,10,3,1,385979,7⟩

theorem cover701 : Cover (Triangular src701) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src702 : Request := ⟨⟨⟨2600,3628,770,130242⟩,521059839508480,4684185417862⟩,16,3,1,385979,7⟩

theorem cover702 : Cover (Triangular src702) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src703 : Request := ⟨⟨⟨3200,4465,963,164837⟩,983050615259136,10877088344236⟩,25,3,1,385979,7⟩

theorem cover703 : Cover (Triangular src703) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src704 : Request := ⟨⟨⟨3200,4464,963,422931⟩,983050615259136,10869251283552⟩,40,3,1,385979,7⟩

theorem cover704 : Cover (Triangular src704) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src705 : Request := ⟨⟨⟨6900,9628,2042,375939⟩,9722458861731840,231866079487253⟩,65,3,1,385979,7⟩

theorem cover705 : Cover (Triangular src705) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src706 : Request := ⟨⟨⟨10000,13953,3010,602179⟩,29974681586237440,1036125345444439⟩,110,3,1,385979,7⟩

theorem cover706 : Cover (Triangular src706) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src707 : Request := ⟨⟨⟨1000,1395,296,50764⟩,29722184515584,102755930405⟩,0,3,1,385979,8⟩

theorem cover707 : Cover (Triangular src707) 2411 2334 [2344, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src708 : Request := ⟨⟨⟨1200,1674,361,50764⟩,51955677528064,215563369662⟩,1,3,1,385979,8⟩

theorem cover708 : Cover (Triangular src708) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src709 : Request := ⟨⟨⟨1200,1674,361,57109⟩,51955677528064,215563369662⟩,2,3,1,385979,8⟩

theorem cover709 : Cover (Triangular src709) 2411 2334 [2344, 2377, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src710 : Request := ⟨⟨⟨1200,1674,361,72277⟩,51955677528064,215563369662⟩,4,3,1,385979,8⟩

theorem cover710 : Cover (Triangular src710) 2411 2334 [2345, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src711 : Request := ⟨⟨⟨2100,2930,632,91474⟩,278060332482560,2019119590628⟩,10,3,1,385979,8⟩

theorem cover711 : Cover (Triangular src711) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src712 : Request := ⟨⟨⟨2600,3628,783,115771⟩,527755772952576,4745819470168⟩,16,3,1,385979,8⟩

theorem cover712 : Cover (Triangular src712) 2411 2334 [2337, 2349, 2382, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical15. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src713 : Request := ⟨⟨⟨2600,3627,783,375939⟩,527755772952576,4741611634368⟩,32,3,1,385979,8⟩

theorem cover713 : Cover (Triangular src713) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src714 : Request := ⟨⟨⟨3950,5512,1189,185441⟩,1848744952463360,25255771038451⟩,32,3,1,385979,8⟩

theorem cover714 : Cover (Triangular src714) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src715 : Request := ⟨⟨⟨6900,9628,2077,334168⟩,9849424459857920,234966243278304⟩,65,3,1,385979,8⟩

theorem cover715 : Cover (Triangular src715) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src716 : Request := ⟨⟨⟨10000,13954,3010,422931⟩,29974681586237440,1036364370066239⟩,85,3,1,385979,8⟩

theorem cover716 : Cover (Triangular src716) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src717 : Request := ⟨⟨⟨1000,1395,301,45124⟩,30103476895744,104105680031⟩,0,3,1,385979,9⟩

theorem cover717 : Cover (Triangular src717) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src718 : Request := ⟨⟨⟨1000,1395,301,50764⟩,30103476895744,104105680031⟩,1,3,1,385979,9⟩

theorem cover718 : Cover (Triangular src718) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src719 : Request := ⟨⟨⟨1000,1395,301,57109⟩,30103476895744,104105680031⟩,2,3,1,385979,9⟩

theorem cover719 : Cover (Triangular src719) 2411 2334 [2339, 2356, 2407, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src720 : Request := ⟨⟨⟨1200,1674,361,64247⟩,51955677528064,215563369662⟩,4,3,1,385979,9⟩

theorem cover720 : Cover (Triangular src720) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src721 : Request := ⟨⟨⟨1450,2023,436,72277⟩,91566841790464,459151377566⟩,6,3,1,385979,9⟩

theorem cover721 : Cover (Triangular src721) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src722 : Request := ⟨⟨⟨1750,2442,527,91474⟩,161065121873920,975196209190⟩,10,3,1,385979,9⟩

theorem cover722 : Cover (Triangular src722) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src723 : Request := ⟨⟨⟨2600,3628,770,115771⟩,521059839508480,4684185417862⟩,16,3,1,385979,9⟩

theorem cover723 : Cover (Triangular src723) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src725 : Request := ⟨⟨⟨3950,5512,1189,146522⟩,1848744952463360,25255771038451⟩,25,3,1,385979,9⟩

theorem cover725 : Cover (Triangular src725) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src727 : Request := ⟨⟨⟨4800,6698,1445,208621⟩,3317023033262080,55058665830093⟩,40,3,1,385979,9⟩

theorem cover727 : Cover (Triangular src727) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src728 : Request := ⟨⟨⟨4800,6697,1445,535271⟩,3317023033262080,55032215749682⟩,65,3,1,385979,9⟩

theorem cover728 : Cover (Triangular src728) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src729 : Request := ⟨⟨⟨10000,13953,3010,535271⟩,29974681586237440,1036125345444439⟩,110,3,1,385979,9⟩

theorem cover729 : Cover (Triangular src729) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src730 : Request := ⟨⟨⟨1000,1395,296,45124⟩,29722184515584,102755930405⟩,0,3,1,385979,10⟩

theorem cover730 : Cover (Triangular src730) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src731 : Request := ⟨⟨⟨1200,1674,361,45124⟩,51955677528064,215563369662⟩,1,3,1,385979,10⟩

theorem cover731 : Cover (Triangular src731) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src732 : Request := ⟨⟨⟨1200,1674,361,50764⟩,51955677528064,215563369662⟩,2,3,1,385979,10⟩

theorem cover732 : Cover (Triangular src732) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src733 : Request := ⟨⟨⟨1450,2023,436,57109⟩,91566841790464,459151377566⟩,4,3,1,385979,10⟩

theorem cover733 : Cover (Triangular src733) 2411 2334 [2339, 2356, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src734 : Request := ⟨⟨⟨1750,2442,527,72277⟩,161065121873920,975196209190⟩,8,3,1,385979,10⟩

theorem cover734 : Cover (Triangular src734) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src735 : Request := ⟨⟨⟨2600,3628,783,102908⟩,527755772952576,4745819470168⟩,16,3,1,385979,10⟩

theorem cover735 : Cover (Triangular src735) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src736 : Request := ⟨⟨⟨4800,6698,1445,164837⟩,3317023033262080,55058665830093⟩,32,3,1,385979,10⟩

theorem cover736 : Cover (Triangular src736) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src737 : Request := ⟨⟨⟨6900,9628,2077,297039⟩,9849424459857920,234966243278304⟩,65,3,1,385979,10⟩

theorem cover737 : Cover (Triangular src737) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src738 : Request := ⟨⟨⟨5700,7952,1716,857398⟩,5553838907981824,109384694947514⟩,85,3,1,385979,10⟩

theorem cover738 : Cover (Triangular src738) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src739 : Request := ⟨⟨⟨10000,13954,3010,375939⟩,29974681586237440,1036364370066239⟩,85,3,1,385979,10⟩

theorem cover739 : Cover (Triangular src739) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src740 : Request := ⟨⟨⟨1000,1395,301,40111⟩,30103476895744,104105680031⟩,0,3,1,385979,11⟩

theorem cover740 : Cover (Triangular src740) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src741 : Request := ⟨⟨⟨1000,1395,301,45124⟩,30103476895744,104105680031⟩,1,3,1,385979,11⟩

theorem cover741 : Cover (Triangular src741) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src742 : Request := ⟨⟨⟨1000,1395,301,50764⟩,30103476895744,104105680031⟩,2,3,1,385979,11⟩

theorem cover742 : Cover (Triangular src742) 2411 2334 [2339, 2356, 2407, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src743 : Request := ⟨⟨⟨1200,1674,361,57109⟩,51955677528064,215563369662⟩,4,3,1,385979,11⟩

theorem cover743 : Cover (Triangular src743) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src744 : Request := ⟨⟨⟨1750,2442,527,81311⟩,161065121873920,975196209190⟩,10,3,1,385979,11⟩

theorem cover744 : Cover (Triangular src744) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src745 : Request := ⟨⟨⟨2600,3628,783,102908⟩,527755772952576,4745819470168⟩,16,3,1,385979,11⟩

theorem cover745 : Cover (Triangular src745) 2411 2334 [2345, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src746 : Request := ⟨⟨⟨3950,5512,1189,130242⟩,1848744952463360,25255771038451⟩,25,3,1,385979,11⟩

theorem cover746 : Cover (Triangular src746) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src747 : Request := ⟨⟨⟨4800,6698,1445,185441⟩,3317023033262080,55058665830093⟩,40,3,1,385979,11⟩

theorem cover747 : Cover (Triangular src747) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src748 : Request := ⟨⟨⟨5700,7952,1716,857398⟩,5553838907981824,109384694947514⟩,85,3,1,385979,11⟩

theorem cover748 : Cover (Triangular src748) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src749 : Request := ⟨⟨⟨6900,9626,2077,1545055⟩,9849424459857920,234809190715807⟩,110,3,1,385979,11⟩

theorem cover749 : Cover (Triangular src749) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical16. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src750 : Request := ⟨⟨⟨10000,13953,3010,475797⟩,29974681586237440,1036125345444439⟩,110,3,1,385979,11⟩

theorem cover750 : Cover (Triangular src750) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src751 : Request := ⟨⟨⟨1000,1395,296,40111⟩,29722184515584,102755930405⟩,0,3,1,385979,12⟩

theorem cover751 : Cover (Triangular src751) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src752 : Request := ⟨⟨⟨1200,1674,361,40111⟩,51955677528064,215563369662⟩,1,3,1,385979,12⟩

theorem cover752 : Cover (Triangular src752) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src753 : Request := ⟨⟨⟨1200,1674,361,45124⟩,51955677528064,215563369662⟩,2,3,1,385979,12⟩

theorem cover753 : Cover (Triangular src753) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src754 : Request := ⟨⟨⟨1200,1674,361,57109⟩,51955677528064,215563369662⟩,4,3,1,385979,12⟩

theorem cover754 : Cover (Triangular src754) 2411 2334 [2345, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src755 : Request := ⟨⟨⟨1450,2023,436,72277⟩,91566841790464,459151377566⟩,8,3,1,385979,12⟩

theorem cover755 : Cover (Triangular src755) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src756 : Request := ⟨⟨⟨2100,2930,632,72277⟩,278060332482560,2019119590628⟩,10,3,1,385979,12⟩

theorem cover756 : Cover (Triangular src756) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src757 : Request := ⟨⟨⟨2600,3628,783,91474⟩,527755772952576,4745819470168⟩,16,3,1,385979,12⟩

theorem cover757 : Cover (Triangular src757) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src758 : Request := ⟨⟨⟨3950,5512,1213,146522⟩,1877062482395136,25652240151764⟩,32,3,1,385979,12⟩

theorem cover758 : Cover (Triangular src758) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src759 : Request := ⟨⟨⟨6900,9628,2077,264035⟩,9849424459857920,234966243278304⟩,65,3,1,385979,12⟩

theorem cover759 : Cover (Triangular src759) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src760 : Request := ⟨⟨⟨5700,7952,1716,762132⟩,5553838907981824,109384694947514⟩,85,3,1,385979,12⟩

theorem cover760 : Cover (Triangular src760) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src761 : Request := ⟨⟨⟨10000,13954,3010,334168⟩,29974681586237440,1036364370066239⟩,85,3,1,385979,12⟩

theorem cover761 : Cover (Triangular src761) 2411 2334 [2339, 2355, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src762 : Request := ⟨⟨⟨1000,1395,301,35655⟩,30103476895744,104105680031⟩,0,3,1,385979,13⟩

theorem cover762 : Cover (Triangular src762) 2411 2334 [2345, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src763 : Request := ⟨⟨⟨1000,1395,301,40111⟩,30103476895744,104105680031⟩,1,3,1,385979,13⟩

theorem cover763 : Cover (Triangular src763) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src764 : Request := ⟨⟨⟨1200,1674,368,40111⟩,52718727069696,218807905514⟩,2,3,1,385979,13⟩

theorem cover764 : Cover (Triangular src764) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src765 : Request := ⟨⟨⟨1200,1674,361,45124⟩,51955677528064,215563369662⟩,3,3,1,385979,13⟩

theorem cover765 : Cover (Triangular src765) 2411 2334 [2339, 2356, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src766 : Request := ⟨⟨⟨1450,2023,436,57109⟩,91566841790464,459151377566⟩,6,3,1,385979,13⟩

theorem cover766 : Cover (Triangular src766) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src767 : Request := ⟨⟨⟨1750,2442,527,72277⟩,161065121873920,975196209190⟩,10,3,1,385979,13⟩

theorem cover767 : Cover (Triangular src767) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src768 : Request := ⟨⟨⟨2600,3628,783,102908⟩,527755772952576,4745819470168⟩,20,3,1,385979,13⟩

theorem cover768 : Cover (Triangular src768) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src772 : Request := ⟨⟨⟨3200,4465,963,164837⟩,983050615259136,10877088344236⟩,32,3,1,385979,13⟩

theorem cover772 : Cover (Triangular src772) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src774 : Request := ⟨⟨⟨4800,6698,1445,164837⟩,3317023033262080,55058665830093⟩,40,3,1,385979,13⟩

theorem cover774 : Cover (Triangular src774) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src775 : Request := ⟨⟨⟨5700,7952,1716,762132⟩,5553838907981824,109384694947514⟩,85,3,1,385979,13⟩

theorem cover775 : Cover (Triangular src775) 2411 2334 [2338, 2351, 2388, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src776 : Request := ⟨⟨⟨10000,13953,3010,422931⟩,29974681586237440,1036125345444439⟩,110,3,1,385979,13⟩

theorem cover776 : Cover (Triangular src776) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src777 : Request := ⟨⟨⟨1000,1395,301,31694⟩,30103476895744,104105680031⟩,0,3,1,385979,14⟩

theorem cover777 : Cover (Triangular src777) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src778 : Request := ⟨⟨⟨1000,1395,301,35655⟩,30103476895744,104105680031⟩,1,3,1,385979,14⟩

theorem cover778 : Cover (Triangular src778) 2411 2334 [2337, 2349, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src779 : Request := ⟨⟨⟨1450,2023,445,40111⟩,92998964346880,466511127281⟩,3,3,1,385979,14⟩

theorem cover779 : Cover (Triangular src779) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src780 : Request := ⟨⟨⟨1450,2023,445,50764⟩,92998964346880,466511127281⟩,6,3,1,385979,14⟩

theorem cover780 : Cover (Triangular src780) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src781 : Request := ⟨⟨⟨1750,2442,527,64247⟩,161065121873920,975196209190⟩,10,3,1,385979,14⟩

theorem cover781 : Cover (Triangular src781) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src782 : Request := ⟨⟨⟨2100,2930,632,72277⟩,278060332482560,2019119590628⟩,13,3,1,385979,14⟩

theorem cover782 : Cover (Triangular src782) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src783 : Request := ⟨⟨⟨2100,2930,632,130242⟩,278060332482560,2019119590628⟩,20,3,1,385979,14⟩

theorem cover783 : Cover (Triangular src783) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src784 : Request := ⟨⟨⟨3200,4465,963,91474⟩,983050615259136,10877088344236⟩,20,3,1,385979,14⟩

theorem cover784 : Cover (Triangular src784) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src787 : Request := ⟨⟨⟨5700,7953,1716,185441⟩,5553838907981824,109428971647179⟩,50,3,1,385979,14⟩

theorem cover787 : Cover (Triangular src787) 2411 2334 [2337, 2349, 2382, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src788 : Request := ⟨⟨⟨5700,7952,1716,677451⟩,5553838907981824,109384694947514⟩,85,3,1,385979,14⟩

theorem cover788 : Cover (Triangular src788) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src789 : Request := ⟨⟨⟨8300,11581,2498,297039⟩,17139238515245056,491743896877039⟩,85,3,1,385979,14⟩

theorem cover789 : Cover (Triangular src789) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src790 : Request := ⟨⟨⟨1000,1395,296,31694⟩,29722184515584,102755930405⟩,0,3,1,385979,15⟩

theorem cover790 : Cover (Triangular src790) 2411 2334 [2338, 2353, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinPhysical26_5c07d4506b2688a4

-- merge9 module CP_EarlyJoinMainPlans6
section Merged_CP_EarlyJoinMainPlans6

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.CubicSingletons5
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank23 1898, bank26 2102, bank32 2243, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank125 29117, bank152 6378, bank198 9780, bank183 54742, bank210 11036, bank174 148759, bank169 292467] i
  head := src1394
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14917, 167206, 778580, 3845490],
    ![12303, 135764, 613780, 3010896],
    ![53398/9, 588424/9, 613780, 3010896],
    ![3599, 158533/4, 2874296/9, 1563952],
    ![60658/25, 683644/25, 211251, 1104601],
    ![16211/9, 364931/18, 831509/4, 2079261/2],
    ![18775/16, 408705/32, 396682/3, 644809],
    ![89110/121, 950390/121, 4307164/49, 20431080/49],
    ![89110/121, 950390/121, 1383061/18, 369049],
    ![63754/121, 454592/63, 543881/8, 369049],
    ![63754/121, 454592/63, 543881/8, 10582009/36],
    ![63754/121, 789684/121, 252225/4, 1166784/5],
    ![675632/1681, 789684/121, 252225/4, 1166784/5],
    ![675632/1681, 9468912/1681, 42506880/841, 189196992/841],
    ![675632/1681, 329264/63, 10368016/225, 1074496/5],
    ![954471/2738, 329264/63, 10368016/225, 1074496/5],
    ![954471/2738, 6917050/1369, 124528544/2809, 572900832/2809],
    ![462882/1369, 6917050/1369, 124528544/2809, 572900832/2809],
    ![459151/1369, 6917050/1369, 124528544/2809, 572900832/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 9 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7416, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1394⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_4_26_2102
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_125_29117
    · exact Checkpoint.EarlyJoinFreeRows.free_41_152_6378
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [343641084, 340941862, 342408099, 342410683, 343110075, 343510802, 343026186, 147118620, 147358119, 147528797, 147159164, 74223356, 74411283, 89784125, 103179208, 103067425, 125904459, 172934871, 234524152], [1004967, 1012366, 1008347, 1008340, 1006422, 1005324, 1006652, 2615507, 2611524, 2608685, 2614832, 5391937, 5376997, 4427439, 3821528, 3826247, 3099307, 2197483, 1575872],
  ![124490110364640, 1606450783508, 211071736800, 4551977290], 187837616348557525⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 15, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons5


namespace Lower6960.EarlyJoinMainCases.CubicSingletons6
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 14, 14, 21, 21, 21, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank44 2409, bank53 2871, bank62 3617, bank82 2965, bank84 5564, bank116 3644, bank110 3824, bank168 4492, bank121 32187, bank150 6517, bank198 9780, bank179 76613, bank212 10770, bank170 227095] i
  head := src1395
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![14876, 167619, 779582, 3826350],
    ![12303, 134945, 1220189/2, 2973950],
    ![53398/9, 584875/9, 1220189/2, 2973950],
    ![29433/8, 627435/16, 315554, 13463350/9],
    ![16211/9, 725585/36, 3306471/16, 16429975/16],
    ![18775/16, 812405/64, 396682/3, 644809],
    ![86808/121, 956870/121, 87688, 21030075/49],
    ![86808/121, 956870/121, 87688, 21030075/49],
    ![86808/121, 956870/121, 87688, 43437250/121],
    ![63754/121, 452330/63, 543881/8, 43437250/121],
    ![63754/121, 765601/121, 119341/2, 2135384/9],
    ![63754/121, 1515425/242, 117349/2, 2135384/9],
    ![63754/121, 1515425/242, 117349/2, 24677925/121],
    ![671521/1681, 1515425/242, 117349/2, 24677925/121],
    ![671521/1681, 228860/41, 42245996/841, 24677925/121],
    ![671521/1681, 981500/189, 6181534/135, 24677925/121],
    ![470505/1369, 981500/189, 6181534/135, 24677925/121],
    ![470505/1369, 27532225/5476, 123576705/2809, 552231750/2809],
    ![920087/2738, 27532225/5476, 123576705/2809, 552231750/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 10 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7325, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1395⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_14_62_3617
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinFreeRows.free_21_110_3824
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_121_32187
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_179_76613
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [342402278, 341232983, 341292954, 341652789, 342004062, 340613795, 150440488, 150377921, 150469907, 150449223, 92897403, 114081140, 74770370, 69755332, 91927760, 106978032, 107005349, 151588154, 234483700], [1008363, 1011568, 1011404, 1010417, 1009454, 1013265, 2560261, 2561302, 2559772, 2560116, 4270402, 3437294, 5348541, 5748300, 4319312, 3683941, 3682993, 2541174, 1576205],
  ![124468637634000, 1606494702200, 211035330000, 4404481380], 187459063155866266⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 12, 10, 14, 16, 12, 10, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons6


namespace Lower6960.EarlyJoinMainCases.CubicSingletons7
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank150 6517, bank120 36262, bank198 9780, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1396
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 168368, 782724, 4077215],
    ![12303, 134117, 1212737/2, 2936598],
    ![53398/9, 581287/9, 1212737/2, 2936598],
    ![29433/8, 623479/16, 2822138/9, 4431418/3],
    ![16211/9, 721261/36, 3286691/16, 16223619/16],
    ![24292/27, 891479/81, 4050661/36, 7206479/12],
    ![73478/121, 1164422/121, 5257297/49, 7206479/12],
    ![73478/121, 1164422/121, 1920041/18, 2992051/6],
    ![73478/121, 944663/121, 4236187/49, 18342888/49],
    ![63754/121, 3150302/441, 543881/8, 18342888/49],
    ![63754/121, 3150302/441, 543881/8, 41994798/121],
    ![61324/121, 3150302/441, 543881/8, 41994798/121],
    ![61324/121, 756011/121, 235037/4, 17918552/75],
    ![61324/121, 756011/121, 235037/4, 17918552/75],
    ![61324/121, 9321068/1681, 100415/2, 188549844/841],
    ![667406/1681, 9321068/1681, 100415/2, 188549844/841],
    ![667406/1681, 2275324/441, 3412126/75, 3143944/15],
    ![667406/1681, 27347397/5476, 219708/5, 545295870/2809],
    ![954471/2738, 27347397/5476, 219708/5, 545295870/2809],
    ![462882/1369, 27347397/5476, 219708/5, 545295870/2809],
    ![459151/1369, 27347397/5476, 219708/5, 545295870/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 11 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7233, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1396⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [339646300, 339388551, 338868966, 339352465, 337550263, 338544552, 338876011, 339208881, 169324804, 169596432, 169532204, 169607335, 80220871, 84541964, 67225139, 88470296, 102746252, 102457988, 125193031, 172223443, 233980418], [1015918, 1016624, 1018049, 1016723, 1021664, 1018938, 1018029, 1017117, 2246198, 2241681, 2242749, 2241499, 4972009, 4713580, 5977656, 4493709, 3839806, 3851976, 3119200, 2206064, 1580344],
  ![124201485482760, 1607038457272, 210582376200, 4582585280], 186397379176689676⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 14, 13, 16, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons7


namespace Lower6960.EarlyJoinMainCases.CubicSingletons8
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank150 6517, bank120 36262, bank198 9780, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1397
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 168098, 781284, 4063445],
    ![12303, 133307, 1205447/2, 2900058],
    ![53398/9, 577777/9, 1205447/2, 2900058],
    ![29433/8, 619609/16, 2804678/9, 4376278/3],
    ![16211/9, 717031/36, 3267341/16, 16021749/16],
    ![24292/27, 886709/81, 4028971/36, 7116809/12],
    ![73478/121, 1159562/121, 5235607/49, 7116809/12],
    ![73478/121, 1159562/121, 1908071/18, 2954821/6],
    ![73478/121, 938273/121, 4207837/49, 18114648/49],
    ![63754/121, 447806/63, 543881/8, 18114648/49],
    ![63754/121, 447806/63, 543881/8, 41472258/121],
    ![61324/121, 447806/63, 543881/8, 41472258/121],
    ![61324/121, 750881/121, 235037/4, 17695592/75],
    ![61324/121, 750881/121, 235037/4, 17695592/75],
    ![61324/121, 9260228/1681, 100415/2, 186203724/841],
    ![667406/1681, 9260228/1681, 100415/2, 186203724/841],
    ![667406/1681, 322972/63, 1130182/25, 3104824/15],
    ![667406/1681, 27166587/5476, 219708/5, 538510770/2809],
    ![954471/2738, 27166587/5476, 219708/5, 538510770/2809],
    ![462882/1369, 27166587/5476, 219708/5, 538510770/2809],
    ![459151/1369, 27166587/5476, 219708/5, 538510770/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 12 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7143, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1397⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [337929640, 337203915, 336343554, 336973518, 337035968, 336473837, 336963882, 336056069, 167518851, 167678598, 167724165, 167978182, 65013774, 84196654, 65784139, 88125172, 102452891, 102308034, 125053890, 172084302, 233871985], [1020624, 1022613, 1024972, 1023245, 1023074, 1024615, 1023271, 1025760, 2276233, 2273576, 2272818, 2268594, 6184601, 4734090, 6108279, 4511118, 3852191, 3858306, 3123091, 2207743, 1581236],
  ![124143927077700, 1607155323920, 210484786500, 4600069440], 185381843213024389⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 17, 13, 16, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons8


namespace Lower6960.EarlyJoinMainCases.CubicSingletons9
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank150 6517, bank120 36262, bank198 9780, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1398
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 167828, 779844, 4049675],
    ![12303, 132497, 1198157/2, 2863518],
    ![53398/9, 574267/9, 1198157/2, 2863518],
    ![29433/8, 615739/16, 2787218/9, 4321138/3],
    ![16211/9, 712801/36, 3247991/16, 15819879/16],
    ![24292/27, 881939/81, 4007281/36, 7027139/12],
    ![73478/121, 1154702/121, 5213917/49, 7027139/12],
    ![73478/121, 1154702/121, 1896101/18, 2917591/6],
    ![73478/121, 931883/121, 4179487/49, 17886408/49],
    ![63754/121, 3118982/441, 543881/8, 17886408/49],
    ![63754/121, 3118982/441, 543881/8, 40949718/121],
    ![61324/121, 3118982/441, 543881/8, 40949718/121],
    ![61324/121, 745751/121, 235037/4, 17472632/75],
    ![61324/121, 745751/121, 235037/4, 17472632/75],
    ![61324/121, 9199388/1681, 100415/2, 183857604/841],
    ![667406/1681, 9199388/1681, 100415/2, 183857604/841],
    ![667406/1681, 2246284/441, 3368966/75, 3065704/15],
    ![667406/1681, 26985777/5476, 219708/5, 531725670/2809],
    ![954471/2738, 26985777/5476, 219708/5, 531725670/2809],
    ![462882/1369, 26985777/5476, 219708/5, 531725670/2809],
    ![459151/1369, 26985777/5476, 219708/5, 531725670/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 13 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7053, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1398⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [336212980, 334985949, 334873450, 335233376, 334204762, 335120347, 335028610, 334363921, 167871179, 167963321, 168198603, 168319668, 81915988, 83851345, 65696987, 88667432, 102667053, 102888670, 124914750, 171945162, 233763552], [1025330, 1028693, 1029002, 1028015, 1030835, 1028325, 1028576, 1030399, 2270373, 2268841, 2264928, 2262914, 4869552, 4754600, 6116179, 4483766, 3843150, 3833794, 3126981, 2209421, 1582128],
  ![124086368672640, 1607272721388, 210387196800, 4572178560], 184371112181718252⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 16, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons9


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal0
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 20, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank1 1559, bank8 1694, bank14 1831, bank21 1963, bank30 2315, bank41 2989, bank42 4552, bank48 2482, bank58 2557, bank73 5660, bank82 2965, bank74 6544, bank111 3583, bank140 3997, bank145 7920, bank119 41691, bank198 9780, bank208 11310, bank181 61748, bank174 148759, bank169 292467] i
  head := src1204
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![13905, 174874, 811280, 4552523],
    ![23965/2, 587825/4, 1330677/2, 7256249/2],
    ![17372/3, 212272/3, 629864, 3352561],
    ![7059/2, 684957/16, 346385, 16817021/9],
    ![15956/9, 796199/36, 3577683/16, 19832605/16],
    ![24292/27, 106909/9, 485795/4, 25606763/36],
    ![73478/121, 1236458/121, 5578791/49, 25606763/36],
    ![73478/121, 1236458/121, 5578791/49, 10631647/18],
    ![73478/121, 1034380/121, 663844/7, 6538249/16],
    ![77324/147, 3448402/441, 7565011/98, 6538249/16],
    ![77324/147, 3448402/441, 7565011/98, 6538249/16],
    ![61324/121, 3448402/441, 152557/2, 6538249/16],
    ![61324/121, 3120094/441, 1000963/14, 61391122/225],
    ![61324/121, 3120094/441, 1000963/14, 61391122/225],
    ![1640767/3362, 10582612/1681, 47416520/841, 61391122/225],
    ![1330489/3362, 10582612/1681, 47416520/841, 61391122/225],
    ![1330489/3362, 7471628/1323, 7035080/147, 125677890/529],
    ![1330489/3362, 14945203/2738, 7035080/147, 113041565/486],
    ![474397/1369, 14945203/2738, 7035080/147, 113041565/486],
    ![462882/1369, 14945203/2738, 7035080/147, 113041565/486],
    ![459151/1369, 14945203/2738, 7035080/147, 113041565/486]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 20, 0, 3, 0, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 2 308369 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 8567, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1204⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_1_1559
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_21_1963
    · exact Checkpoint.EarlyJoinFreeRows.free_5_30_2315
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_20_73_5660
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_20_111_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_145_7920
    · exact Checkpoint.EarlyJoinFreeRows.free_41_119_41691
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_208_11310
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [362315883, 361774598, 361252498, 362222808, 361525171, 362313791, 362219968, 360452931, 159996443, 160297803, 160575178, 160052944, 70418531, 83022269, 73845132, 100589819, 112601354, 112501521, 131501682, 178840533, 239029959], [953772, 955256, 956687, 954027, 955940, 953778, 954035, 958879, 2401337, 2396325, 2391712, 2400397, 5694418, 4803844, 5422006, 3930844, 3488678, 3492144, 2957080, 2126249, 1538816],
  ![126881882836380, 1601583626796, 215126963100, 4154504200], 203628043737974039⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 13, 15, 11, 10, 10, 8, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal0

end Merged_CP_EarlyJoinMainPlans6

-- merge9 module CP_EarlyJoinMainPlans7
section Merged_CP_EarlyJoinMainPlans7

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal1
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 20, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank1 1559, bank8 1694, bank14 1831, bank21 1963, bank31 2263, bank41 2989, bank42 4552, bank48 2482, bank58 2557, bank73 5660, bank82 2965, bank74 6544, bank111 3583, bank140 3997, bank145 7920, bank119 41691, bank199 9241, bank209 11249, bank181 61748, bank174 148759, bank169 292467] i
  head := src1203
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![13920, 174349, 809860, 4524884],
    ![23965/2, 146020, 661112, 3582810],
    ![17372/3, 632750/9, 629864, 3352561],
    ![7059/2, 340285/8, 3097456/9, 1845220],
    ![32167/18, 391165/18, 885139/4, 4786245/4],
    ![24292/27, 956510/81, 1086592/9, 702415],
    ![73478/121, 111880/11, 5553004/49, 702415],
    ![73478/121, 111880/11, 5553004/49, 583270],
    ![73478/121, 1026890/121, 4613524/49, 6538249/16],
    ![77324/147, 3430640/441, 3762550/49, 6538249/16],
    ![77324/147, 3430640/441, 3762550/49, 6538249/16],
    ![61324/121, 3430640/441, 152557/2, 6538249/16],
    ![61324/121, 3096340/441, 3476888/49, 1347208/5],
    ![61324/121, 3096340/441, 3476888/49, 1347208/5],
    ![1640767/3362, 10518840/1681, 47129760/841, 1347208/5],
    ![1330489/3362, 10518840/1681, 47129760/841, 1347208/5],
    ![1330489/3362, 1065220/189, 21050998/441, 85396081/400],
    ![1330489/3362, 14865515/2738, 133570976/2809, 85396081/400],
    ![474397/1369, 14865515/2738, 133570976/2809, 85396081/400],
    ![462882/1369, 14865515/2738, 133570976/2809, 85396081/400],
    ![459151/1369, 14865515/2738, 133570976/2809, 85396081/400]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 19, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 3 308357 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 8460, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1203⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_1_1559
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_21_1963
    · exact Checkpoint.EarlyJoinFreeRows.free_5_31_2263
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_20_73_5660
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_20_111_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_145_7920
    · exact Checkpoint.EarlyJoinFreeRows.free_41_119_41691
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_209_11249
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [360397498, 358725311, 359813645, 359184664, 359711941, 359170423, 360245536, 358607008, 163842506, 164274426, 164256911, 164260305, 61731104, 82308138, 73521917, 99850929, 112154437, 112061691, 131014171, 178353021, 238658431], [959031, 963615, 960632, 962356, 960911, 962395, 959448, 963940, 2337374, 2330190, 2330482, 2330425, 6521522, 4846260, 5447701, 3962037, 3504197, 3507417, 2967772, 2132130, 1541872],
  ![126684668343420, 1601984653124, 214792587900, 4172674310], 202031721355214859⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 18, 13, 15, 11, 10, 10, 8, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal1


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal10
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank23 1898, bank25 2129, bank32 2243, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank116 3644, bank168 4492, bank125 29117, bank150 6517, bank198 9780, bank183 54742, bank210 11036, bank174 148759, bank169 292467] i
  head := src1194
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![14908, 168210, 783398, 3876553],
    ![12303, 136754, 618235, 3055556],
    ![53398/9, 592714/9, 618235, 3055556],
    ![3599, 39922, 2895196/9, 14284348/9],
    ![60148/25, 693074/25, 210771, 4532641/4],
    ![16211/9, 183758/9, 1674843/8, 8440409/8],
    ![18775/16, 205865/16, 396682/3, 644809],
    ![89110/121, 957540/121, 4339504/49, 20734130/49],
    ![89110/121, 957540/121, 928879/12, 13482829/36],
    ![63754/121, 3201284/441, 543881/8, 13482829/36],
    ![63754/121, 777460/121, 4504528/75, 54849488/225],
    ![63754/121, 777460/121, 4504528/75, 25355094/121],
    ![675632/1681, 777460/121, 4504528/75, 25355094/121],
    ![675632/1681, 9519136/1681, 42853016/841, 25355094/121],
    ![675632/1681, 6967784/1323, 31341428/675, 25355094/121],
    ![954471/2738, 6967784/1323, 31341428/675, 25355094/121],
    ![954471/2738, 6970950/1369, 125491044/2809, 10969784/53],
    ![462882/1369, 6970950/1369, 125491044/2809, 10969784/53],
    ![459151/1369, 6970950/1369, 125491044/2809, 10969784/53]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 7, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 12 307983 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7526, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1194⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_4_25_2129
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_125_29117
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [346637688, 344269577, 345619771, 344389332, 346583922, 346431214, 345948067, 148276282, 148286168, 148015580, 115204231, 72174725, 70938634, 90577119, 104163548, 103997084, 126478123, 173508536, 234961833], [996752, 1003244, 999542, 1002915, 996899, 997318, 998642, 2596254, 2596089, 2600589, 3398505, 5554802, 5653070, 4387439, 3781671, 3787451, 3083267, 2190564, 1572273],
  ![124722440193060, 1605978237552, 211465649700, 4505821950], 189925271703869378⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 9, 15, 15, 12, 10, 10, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal10


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal11
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank150 6517, bank120 36262, bank198 9780, bank210 11036, bank183 54742, bank174 148759, bank169 292467] i
  head := src1193
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 168947, 785812, 4106744],
    ![12303, 135854, 614185, 3014956],
    ![53398/9, 588814/9, 614185, 3014956],
    ![29433/8, 315889/8, 2859580/9, 13648988/9],
    ![16211/9, 20287, 1664093/8, 8328259/8],
    ![24292/27, 901708/81, 2048587/18, 11098157/18],
    ![73478/121, 106804/11, 5303810/49, 11098157/18],
    ![73478/121, 106804/11, 108095, 4607833/9],
    ![73478/121, 958366/121, 4296982/49, 18832336/49],
    ![63754/121, 3183884/441, 543881/8, 18832336/49],
    ![63754/121, 3183884/441, 543881/8, 43115356/121],
    ![61324/121, 3183884/441, 543881/8, 43115356/121],
    ![61324/121, 767012/121, 13252616/225, 55190032/225],
    ![61324/121, 767012/121, 13252616/225, 55190032/225],
    ![61324/121, 9451536/1681, 42551016/841, 193580968/841],
    ![667406/1681, 9451536/1681, 42551016/841, 193580968/841],
    ![667406/1681, 6919384/1323, 31125628/675, 9683504/45],
    ![667406/1681, 6921950/1369, 124616044/2809, 573673352/2809],
    ![954471/2738, 6921950/1369, 124616044/2809, 573673352/2809],
    ![462882/1369, 6921950/1369, 124616044/2809, 573673352/2809],
    ![459151/1369, 6921950/1369, 124616044/2809, 573673352/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 13 307912 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7426, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1193⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [343327582, 341189021, 341626312, 343212877, 341490189, 341440659, 342758902, 341873686, 166176893, 166760033, 166774755, 166775386, 82086581, 85399035, 66322186, 89606398, 103422350, 103280909, 125956610, 172987022, 234563942], [1005826, 1011689, 1010490, 1006140, 1010863, 1010999, 1007385, 1009812, 2298551, 2288853, 2288608, 2288597, 4859420, 4662673, 6059506, 4436403, 3811263, 3817235, 3097849, 2196854, 1575545],
  ![124511231692440, 1606407875728, 211107547800, 4541255390], 188708062550891927⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 16, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal11


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal12
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 19
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 14, 13, 21, 18, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank44 2409, bank53 2871, bank62 3617, bank72 2841, bank84 5564, bank104 3359, bank137 3540, bank168 4492, bank125 29117, bank150 6517, bank198 9780, bank181 61748, bank212 10770, bank174 148759, bank169 292467] i
  head := src1192
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14876, 167196, 777376, 3825815],
    ![12303, 134954, 610135, 2974356],
    ![53398/9, 584914/9, 610135, 2974356],
    ![29433/8, 313739/8, 2840180/9, 1496132],
    ![16211/9, 181408/9, 1653343/8, 8216109/8],
    ![18775/16, 203115/16, 396682/3, 644809],
    ![86808/121, 86994/11, 4296996/49, 21032946/49],
    ![86808/121, 86994/11, 4296996/49, 21032946/49],
    ![86808/121, 86994/11, 4296996/49, 10406583/25],
    ![63754/121, 3166484/441, 543881/8, 20380932/49],
    ![63754/121, 3166484/441, 543881/8, 49216068/169],
    ![63754/121, 783924/121, 252225/4, 1152624/5],
    ![63754/121, 783924/121, 252225/4, 2243754/11],
    ![675632/1681, 783924/121, 252225/4, 2243754/11],
    ![675632/1681, 9383936/1681, 42249016/841, 2243754/11],
    ![675632/1681, 2290328/441, 10303276/225, 2243754/11],
    ![474397/1369, 2290328/441, 10303276/225, 2243754/11],
    ![474397/1369, 13767117/2738, 123585630/2809, 552307140/2809],
    ![462882/1369, 13767117/2738, 123585630/2809, 552307140/2809],
    ![459151/1369, 13767117/2738, 123585630/2809, 552307140/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 7, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 14 307836 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7326, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1192⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_14_62_3617
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_18_104_3359
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_125_29117
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [341787488, 341116563, 341144819, 341682580, 340027131, 339521361, 147288481, 147223286, 147650649, 147775109, 147178201, 113894694, 73919046, 70300188, 89071748, 101196160, 101453735, 125093474, 172432324, 234141703], [1010048, 1011887, 1011810, 1010336, 1014874, 1016260, 2612682, 2613766, 2606659, 2604589, 2614516, 3443768, 5416130, 5703826, 4463372, 3905246, 3894372, 3121984, 2203545, 1579018],
  ![124287098786460, 1606864249892, 210727532700, 4645959920], 186704456270121570⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 10, 15, 15, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal12


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal13
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank150 6517, bank121 32187, bank198 9780, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1191
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 168353, 782644, 4076450],
    ![12303, 134072, 606166, 2934568],
    ![53398/9, 581092/9, 606166, 2934568],
    ![29433/8, 38954, 2821168/9, 13285064/9],
    ![16211/9, 40057/2, 205351, 4053101/4],
    ![24292/27, 891214/81, 1012364/9, 5401123/9],
    ![73478/121, 105832/11, 5256092/49, 5401123/9],
    ![73478/121, 105832/11, 106632, 4484974/9],
    ![73478/121, 944308/121, 4234612/49, 18330208/49],
    ![63754/121, 3149432/441, 543881/8, 18330208/49],
    ![63754/121, 3149432/441, 543881/8, 41965768/121],
    ![61324/121, 3149432/441, 543881/8, 41965768/121],
    ![61324/121, 755726/121, 235037/4, 53718496/225],
    ![61324/121, 755726/121, 235037/4, 53718496/225],
    ![61324/121, 9317688/1681, 100415/2, 188419504/841],
    ![671521/1681, 9317688/1681, 100415/2, 188419504/841],
    ![671521/1681, 6823552/1323, 30698344/675, 9425312/45],
    ![671521/1681, 6834338/1369, 219708/5, 544918920/2809],
    ![954471/2738, 6834338/1369, 219708/5, 544918920/2809],
    ![462882/1369, 6834338/1369, 219708/5, 544918920/2809],
    ![459151/1369, 6834338/1369, 219708/5, 544918920/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 15 307754 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7228, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1191⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_121_32187
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [339550930, 339238879, 338727720, 339254986, 337514555, 338518759, 338852278, 339179408, 168294376, 168699440, 168586567, 168329140, 81353571, 84522780, 72515807, 90245608, 104272541, 104306061, 125185301, 172215713, 233974394], [1016179, 1017035, 1018436, 1016990, 1021762, 1019009, 1018094, 1017198, 2263335, 2256599, 2258476, 2262757, 4902958, 4714719, 5527686, 4404161, 3777886, 3776722, 3119416, 2206158, 1580394],
  ![124198287823080, 1607044684636, 210576954600, 4494443170], 186346131256671011⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 15, 12, 10, 10, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal13


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal14
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank150 6517, bank121 32187, bank198 9780, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1190
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 168062, 781092, 4061609],
    ![12303, 133199, 1204475/2, 2895186],
    ![53398/9, 577309/9, 1204475/2, 2895186],
    ![29433/8, 619093/16, 2802350/9, 4368926/3],
    ![16211/9, 716467/36, 3264761/16, 15994833/16],
    ![24292/27, 886073/81, 4026079/36, 7104853/12],
    ![73478/121, 1158914/121, 5232715/49, 7104853/12],
    ![73478/121, 1158914/121, 1906475/18, 2949857/6],
    ![73478/121, 937421/121, 4204057/49, 18084216/49],
    ![63754/121, 3132554/441, 543881/8, 18084216/49],
    ![63754/121, 3132554/441, 543881/8, 41402586/121],
    ![61324/121, 3132554/441, 543881/8, 41402586/121],
    ![61324/121, 750197/121, 235037/4, 17665864/75],
    ![61324/121, 750197/121, 235037/4, 17665864/75],
    ![61324/121, 9252116/1681, 100415/2, 185890908/841],
    ![671521/1681, 9252116/1681, 100415/2, 185890908/841],
    ![671521/1681, 752956/147, 10163006/225, 3099608/15],
    ![671521/1681, 27142479/5476, 219708/5, 537606090/2809],
    ![954471/2738, 27142479/5476, 219708/5, 537606090/2809],
    ![462882/1369, 27142479/5476, 219708/5, 537606090/2809],
    ![459151/1369, 27142479/5476, 219708/5, 537606090/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 16 307664 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7131, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1190⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_121_32187
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [337700752, 337181060, 336004369, 336741499, 336916566, 336411906, 336906862, 335970315, 166673743, 166697715, 167188636, 167139984, 70496896, 83794317, 72423544, 88183894, 102348147, 102432460, 125035338, 172065750, 233857527], [1021251, 1022676, 1025902, 1023881, 1023401, 1024784, 1023428, 1025995, 2290288, 2289889, 2281725, 2282534, 5688188, 4757987, 5535021, 4508156, 3856613, 3853053, 3123610, 2207966, 1581355],
  ![124136252482140, 1607171011428, 210471774300, 4597049220], 185253955986684427⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 13, 15, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal14

end Merged_CP_EarlyJoinMainPlans7

-- merge9 module CP_Batch_EarlyJoinMainPlans8_1f4c98421aa2a161
section Merged_CP_Batch_EarlyJoinMainPlans8_1f4c98421aa2a161

/- Transported from Checkpoint.EarlyJoinMainPlans8. -/
section PackedOriginalSource












set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal15
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 21
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 14, 14, 21, 21, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank30 1953, bank40 2218, bank50 2450, bank54 2755, bank62 3617, bank82 2965, bank84 5564, bank74 6544, bank116 3644, bank110 3824, bank168 4492, bank125 29117, bank153 6368, bank199 9241, bank181 61748, bank212 10770, bank174 148759, bank169 292467] i
  head := src1189
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  historyValues := [![14899, 166190, 770330, 3756021],
    ![12303, 132326, 598309, 2855804],
    ![53398/9, 573526/9, 598309, 2855804],
    ![29433/8, 307461/8, 927844/3, 12928492/9],
    ![63824/25, 662608/25, 408177/2, 3814209/4],
    ![72196/49, 749862/49, 3379354/25, 15601412/25],
    ![81680/81, 838540/81, 944128/9, 4308325/9],
    ![89110/121, 925560/121, 4194856/49, 19378670/49],
    ![89110/121, 925560/121, 4194856/49, 19378670/49],
    ![89110/121, 925560/121, 4194856/49, 351649],
    ![63754/121, 3115676/441, 543881/8, 351649],
    ![61324/121, 3115676/441, 543881/8, 351649],
    ![61324/121, 748432/121, 119341/2, 51263792/225],
    ![61324/121, 741853/121, 117349/2, 51263792/225],
    ![61324/121, 741853/121, 117349/2, 5044516/25],
    ![675632/1681, 741853/121, 117349/2, 5044516/25],
    ![675632/1681, 9225904/1681, 2448496/49, 5044516/25],
    ![675632/1681, 6729280/1323, 30291556/675, 130002388/675],
    ![474397/1369, 6729280/1323, 30291556/675, 130002388/675],
    ![474397/1369, 13473803/2738, 219708/5, 530293260/2809],
    ![462882/1369, 13473803/2738, 219708/5, 530293260/2809],
    ![459151/1369, 13473803/2738, 219708/5, 530293260/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 17 307566 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7034, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1189⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_14_62_3617
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinFreeRows.free_21_110_3824
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_125_29117
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [335802046, 334603366, 335761934, 334961960, 335691360, 333549253, 334702775, 165881465, 166211283, 163411391, 160886776, 161032276, 94700938, 112102856, 69956224, 65970644, 87755331, 99654816, 99749563, 124576937, 171915788, 233740661], [1026456, 1029742, 1026566, 1028759, 1026760, 1032632, 1029470, 2303464, 2297979, 2344543, 2386530, 2384110, 4179454, 3505988, 5731171, 6091372, 4529773, 3970317, 3966317, 3136427, 2209775, 1582316],
  ![124074217672020, 1607297341504, 210366594900, 4723372990], 183003301207099954⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 11, 10, 15, 16, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal15


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal16
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 16, 21, 17, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank168 4492, bank126 26574, bank153 6368, bank199 9241, bank185 48641, bank212 10770, bank175 125592, bank169 292467] i
  head := src1188
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![14984, 166091, 772092, 3763989],
    ![12303, 131471, 1188923/2, 2817234],
    ![53398/9, 569821/9, 1188923/2, 2817234],
    ![29433/8, 610837/16, 2765102/9, 1417098],
    ![16211/9, 707443/36, 3223481/16, 15564177/16],
    ![18775/16, 791175/64, 396682/3, 644809],
    ![89110/121, 919385/121, 4166926/49, 19116945/49],
    ![89110/121, 919385/121, 5354323/72, 12837889/36],
    ![63754/121, 3099146/441, 543881/8, 12837889/36],
    ![63754/121, 3099146/441, 543881/8, 10582009/36],
    ![63754/121, 759156/121, 252225/4, 1091736/5],
    ![63754/121, 759156/121, 9185560/147, 5044516/25],
    ![1355575/3362, 759156/121, 9185560/147, 5044516/25],
    ![1355575/3362, 9159784/1681, 2448496/49, 5044516/25],
    ![1355575/3362, 6680830/1323, 30075146/675, 4749874/25],
    ![480830/1369, 6680830/1323, 30075146/675, 4749874/25],
    ![480830/1369, 26756751/5476, 219708/5, 523131210/2809],
    ![929061/2738, 26756751/5476, 219708/5, 523131210/2809],
    ![459151/1369, 26756751/5476, 219708/5, 523131210/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 10, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 18 307462 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6939, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1188⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_185_48641
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [335216398, 332883294, 335134975, 333149596, 332571944, 333193919, 153760756, 153553789, 153521054, 153410196, 111163540, 72223288, 69720100, 87437547, 101419491, 101477070, 116992213, 172121095, 233626203], [1028062, 1034458, 1028285, 1033728, 1035311, 1033606, 2505042, 2508484, 2509028, 2510872, 3538604, 5550941, 5751494, 4545802, 3895818, 3893387, 3348510, 2207299, 1583257],
  ![124013461076460, 1607420963052, 210263582700, 4635437940], 182736402001369276⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 10, 15, 16, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal16


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal2
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 20, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank1 1559, bank8 1694, bank14 1831, bank22 1937, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank58 2557, bank73 5660, bank82 2965, bank74 6544, bank111 3583, bank140 3997, bank145 7920, bank120 36262, bank199 9241, bank210 11036, bank181 61748, bank174 148759, bank169 292467] i
  head := src1202
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![13938, 173982, 807816, 4498313],
    ![23965/2, 580335/4, 1313771/2, 7074991/2],
    ![17372/3, 628684/9, 629864, 3352561],
    ![28537/8, 170029/4, 1019125/3, 16179761/9],
    ![16211/9, 85989/4, 3527491/16, 18735779/16],
    ![24292/27, 950839/81, 4320581/36, 24967117/36],
    ![73478/121, 1224902/121, 5527217/49, 24967117/36],
    ![73478/121, 1224902/121, 5527217/49, 10366073/18],
    ![73478/121, 1019400/121, 4580140/49, 6538249/16],
    ![77324/147, 162518/21, 7485189/98, 6538249/16],
    ![77324/147, 162518/21, 7485189/98, 6538249/16],
    ![61324/121, 162518/21, 152557/2, 6538249/16],
    ![61324/121, 3072586/441, 6900811/98, 59857598/225],
    ![61324/121, 3072586/441, 6900811/98, 59857598/225],
    ![1640767/3362, 10455068/1681, 46843000/841, 59857598/225],
    ![667406/1681, 10455068/1681, 46843000/841, 59857598/225],
    ![667406/1681, 7401970/1323, 21050998/441, 85396081/400],
    ![667406/1681, 7376180/1369, 132727294/2809, 85396081/400],
    ![474397/1369, 7376180/1369, 132727294/2809, 85396081/400],
    ![462882/1369, 7376180/1369, 132727294/2809, 85396081/400],
    ![459151/1369, 7376180/1369, 132727294/2809, 85396081/400]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 19, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 4 308339 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 8353, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1202⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_1_1559
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_22_1937
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_20_73_5660
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_20_111_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_145_7920
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [358489998, 355676025, 357955892, 356172665, 356029029, 357939930, 356287998, 357713066, 166117348, 166446147, 166492495, 166390769, 70820441, 81594007, 70549171, 99176483, 110921019, 110957263, 130482600, 177821451, 238252397], [964260, 971975, 965725, 970613, 971007, 965768, 970297, 966390, 2299541, 2294073, 2293302, 2294994, 5662467, 4888677, 5684032, 3990510, 3547025, 3545767, 2979430, 2138541, 1545211],
  ![126469137375540, 1602423114628, 214427157300, 4219794740], 200516603733775435⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 13, 15, 11, 10, 10, 8, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal2


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal3
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 20, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank1 1559, bank8 1694, bank14 1831, bank23 1898, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank58 2557, bank73 5660, bank82 2965, bank74 6544, bank111 3583, bank140 3997, bank145 7920, bank120 36262, bank199 9241, bank210 11036, bank182 57760, bank174 148759, bank169 292467] i
  head := src1201
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![13949, 173536, 806270, 4473731],
    ![23965/2, 576625/4, 1305397/2, 6985209/2],
    ![17372/3, 624656/9, 629864, 3352561],
    ![3599, 334517/8, 3032186/9, 5217602/3],
    ![16211/9, 768919/36, 3504701/16, 18498021/16],
    ![24292/27, 945221/81, 4295035/36, 8216761/12],
    ![73478/121, 1219178/121, 112279, 8216761/12],
    ![73478/121, 1219178/121, 112279, 3411509/6],
    ![73478/121, 1011980/121, 4547068/49, 6538249/16],
    ![77324/147, 3395282/441, 7445651/98, 6538249/16],
    ![77324/147, 3395282/441, 7445651/98, 48904710/121],
    ![61324/121, 3395282/441, 7445651/98, 48904710/121],
    ![61324/121, 3049054/441, 6848341/98, 19699334/75],
    ![61324/121, 3049054/441, 6848341/98, 19699334/75],
    ![1640767/3362, 10391892/1681, 1605480/29, 19699334/75],
    ![667406/1681, 10391892/1681, 1605480/29, 19699334/75],
    ![667406/1681, 7347910/1323, 21050998/441, 85396081/400],
    ![667406/1681, 7324240/1369, 131799794/2809, 85396081/400],
    ![476343/1369, 7324240/1369, 131799794/2809, 85396081/400],
    ![462882/1369, 7324240/1369, 131799794/2809, 85396081/400],
    ![459151/1369, 7324240/1369, 131799794/2809, 85396081/400]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 19, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 5 308316 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 8247, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1201⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_1_1559
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_20_73_5660
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_20_111_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_145_7920
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_182_57760
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [356571975, 356083778, 356387930, 356304246, 355800186, 356402962, 356114145, 354792226, 164460333, 164925175, 164956607, 164792818, 82129874, 80886550, 74108143, 98443680, 111143564, 111138776, 130141253, 177268647, 237830632], [969518, 970857, 970023, 970252, 971634, 969982, 970773, 974397, 2327099, 2319368, 2318845, 2321569, 4856848, 4930697, 5401097, 4021447, 3539298, 3539464, 2986916, 2145209, 1548680],
  ![126245256078240, 1602878922128, 214047568800, 4210799530], 199181843746569533⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 15, 11, 10, 10, 8, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal3


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal4
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 19
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 14, 20, 14, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank1 1559, bank8 1694, bank14 1831, bank23 1898, bank26 2102, bank38 2327, bank49 2815, bank62 3617, bank73 5660, bank82 2965, bank74 6544, bank116 3644, bank168 4492, bank148 6656, bank120 36262, bank199 9241, bank210 11036, bank182 57760, bank174 148759, bank169 292467] i
  head := src1200
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14197, 172468, 800423, 4333670],
    ![23965/2, 572915/4, 1297023/2, 6895427/2],
    ![17372/3, 206876/3, 629864, 3352561],
    ![3599, 332291/8, 3012046/9, 15451618/9],
    ![60658/25, 715544/25, 211251, 1104601],
    ![69802/49, 810781/49, 3668874/25, 18944107/25],
    ![40539/50, 958869/100, 188605/2, 7924225/16],
    ![40539/50, 958869/100, 188605/2, 7924225/16],
    ![77324/147, 3377686/441, 7406113/98, 7924225/16],
    ![77324/147, 3377686/441, 7406113/98, 48276130/121],
    ![61324/121, 3377686/441, 7406113/98, 48276130/121],
    ![61324/121, 813745/121, 4719368/75, 59331608/225],
    ![61324/121, 813745/121, 4719368/75, 27427029/121],
    ![61324/121, 9931704/1681, 44683652/841, 27427029/121],
    ![667406/1681, 9931704/1681, 44683652/841, 27427029/121],
    ![667406/1681, 7293850/1323, 21050998/441, 225692943/1058],
    ![667406/1681, 7272300/1369, 130872294/2809, 225692943/1058],
    ![476343/1369, 7272300/1369, 130872294/2809, 225692943/1058],
    ![462882/1369, 7272300/1369, 130872294/2809, 225692943/1058],
    ![459151/1369, 7272300/1369, 130872294/2809, 225692943/1058]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 20, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 6 308288 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 8141, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1200⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_1_1559
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_4_26_2102
    · exact Checkpoint.EarlyJoinFreeRows.free_6_38_2327
    · exact Checkpoint.EarlyJoinFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinFreeRows.free_14_62_3617
    · exact Checkpoint.EarlyJoinFreeRows.free_20_73_5660
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_148_6656
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_182_57760
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [355475423, 353033621, 354550622, 354276382, 355167953, 352599506, 160834122, 160834842, 161602193, 161438929, 161395733, 118291330, 75486893, 68734385, 94927951, 109791379, 109771412, 129588449, 176715842, 237408867], [972524, 979218, 975060, 975811, 973367, 980408, 2387406, 2387394, 2374632, 2377347, 2378066, 3312184, 5299042, 5840846, 4169870, 3586251, 3586944, 2999039, 2151877, 1552148],
  ![126021374780940, 1603334729628, 213667980300, 4267285260], 197594873709667386⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 9, 14, 16, 11, 10, 10, 8, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal4


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal5
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 14, 14, 21, 20, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank1 1559, bank8 1694, bank14 1831, bank20 1970, bank25 2129, bank32 2243, bank44 2409, bank53 2871, bank62 3617, bank82 2965, bank84 5564, bank116 3482, bank121 32187, bank148 6656, bank210 11036, bank182 57760, bank174 148759, bank169 292467] i
  head := src1199
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14261, 171509, 797702, 4182968],
    ![23965/2, 569275/4, 1288807/2, 6807339/2],
    ![17372/3, 616676/9, 629864, 3352561],
    ![28151/8, 664417/16, 3015722/9, 1759210],
    ![60148/25, 715558/25, 210771, 4532641/4],
    ![16211/9, 759049/36, 210771, 18026991/16],
    ![18775/16, 851565/64, 396682/3, 644809],
    ![86808/121, 1002438/121, 4498920/49, 23074227/49],
    ![86808/121, 1002438/121, 4498920/49, 23074227/49],
    ![86808/121, 1002438/121, 455424/5, 47659410/121],
    ![63754/121, 1803673/242, 543881/8, 47659410/121],
    ![63754/121, 3080612/441, 543881/8, 6218852/25],
    ![671521/1681, 3080612/441, 543881/8, 6218852/25],
    ![671521/1681, 9862648/1681, 44375396/841, 6218852/25],
    ![671521/1681, 7221340/1369, 129962294/2809, 17246509/81],
    ![476343/1369, 7221340/1369, 129962294/2809, 17246509/81],
    ![462882/1369, 7221340/1369, 129962294/2809, 17246509/81],
    ![459151/1369, 7221340/1369, 129962294/2809, 17246509/81]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 6, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 7 308251 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 8037, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1199⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_1_1559
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_20_1970
    · exact Checkpoint.EarlyJoinFreeRows.free_4_25_2129
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_14_62_3617
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_20_116_3482
    · exact Checkpoint.EarlyJoinFreeRows.free_41_121_32187
    · exact Checkpoint.EarlyJoinFreeRows.free_41_148_6656
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_182_57760
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [353473415, 352287920, 352911962, 351854640, 351964230, 352168777, 353062695, 183370907, 183338996, 182881533, 182944097, 80010096, 77453226, 109988668, 109875656, 129046075, 176173469, 236995059], [978013, 981263, 979552, 982450, 982150, 981589, 979139, 2071604, 2071989, 2077507, 2076752, 4986570, 5163204, 3579400, 3583324, 3011462, 2158419, 1555551],
  ![125801717218380, 1603781633796, 213295553100, 4262978650], 196416699516579825⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 14, 14, 10, 10, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal5

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinMainPlans9. -/
section PackedOriginalSource












set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal6
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 20, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank8 1694, bank14 1831, bank23 1898, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank115 3521, bank144 4704, bank148 6656, bank120 36262, bank198 9780, bank210 11036, bank183 54742, bank174 148759, bank169 292467] i
  head := src1198
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14337, 171166, 797731, 4262233],
    ![23965/2, 565635/4, 1280591/2, 6719251/2],
    ![17372/3, 612724/9, 629864, 3352561],
    ![3599, 327923/8, 990842/3, 15056834/9],
    ![16211/9, 251387/12, 3437191/16, 17793719/16],
    ![24292/27, 928579/81, 4219361/36, 23711737/36],
    ![73478/121, 1202222/121, 5425997/49, 23711737/36],
    ![73478/121, 1202222/121, 5425997/49, 9844853/18],
    ![73478/121, 994363/121, 4456687/49, 401956],
    ![63754/121, 1794625/242, 543881/8, 401956],
    ![63754/121, 1794625/242, 543881/8, 46058998/121],
    ![61324/121, 1794625/242, 543881/8, 46058998/121],
    ![61324/121, 3021730/441, 543881/8, 253009],
    ![61324/121, 1981697/300, 1272419/21, 27987624/121],
    ![61324/121, 9793592/1681, 44067140/841, 27987624/121],
    ![667406/1681, 9793592/1681, 44067140/841, 27987624/121],
    ![667406/1681, 7164772/1323, 32219734/675, 116377110/529],
    ![667406/1681, 7170380/1369, 129052294/2809, 7612081/36],
    ![954471/2738, 7170380/1369, 129052294/2809, 7612081/36],
    ![462882/1369, 7170380/1369, 129052294/2809, 7612081/36],
    ![459151/1369, 7170380/1369, 129052294/2809, 7612081/36]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 10, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 8 308209 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7933, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1198⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_148_6656
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [352391623, 350761234, 351017448, 350307991, 350891832, 351604621, 351720504, 350261632, 168561101, 169026130, 169192221, 168579809, 117248868, 74694934, 74594654, 93387963, 108370948, 108371601, 128600683, 175631095, 236581252], [980978, 985448, 984745, 986690, 985090, 983136, 982818, 986817, 2258899, 2251165, 2248403, 2258588, 3341333, 5354447, 5362420, 4245658, 3635574, 3635551, 3023916, 2164961, 1558955],
  ![125582060186640, 1604228541248, 212923126800, 4329375720], 195204584695309990⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 9, 15, 15, 12, 10, 10, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal6


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal7
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 16, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank2 1529, bank8 1694, bank14 1831, bank23 1898, bank25 2129, bank32 2243, bank44 2409, bank53 2871, bank65 3612, bank73 5660, bank95 3103, bank137 3540, bank121 32187, bank152 6378, bank198 9780, bank183 54742, bank210 11036, bank174 148759, bank169 292467] i
  head := src1197
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14389, 169810, 794204, 4132960],
    ![23965/2, 281015/2, 636227, 3316005],
    ![17372/3, 608810/9, 629864, 3316005],
    ![3599, 40720, 2952956/9, 1651260],
    ![60148/25, 28258, 210771, 4532641/4],
    ![16211/9, 187330/9, 210771, 8781345/8],
    ![18775/16, 210045/16, 396682/3, 644809],
    ![86808/121, 989190/121, 4440132/49, 22479930/49],
    ![86808/121, 989190/121, 4440132/49, 22479930/49],
    ![77324/147, 3326060/441, 3645055/49, 22479930/49],
    ![77324/147, 3326060/441, 3645055/49, 1349805/4],
    ![77324/147, 816180/121, 959464/15, 246384],
    ![671521/1681, 816180/121, 959464/15, 246384],
    ![671521/1681, 9755400/1681, 43780344/841, 6888240/29],
    ![671521/1681, 2371640/441, 2133164/45, 114866100/529],
    ![954471/2738, 2371640/441, 2133164/45, 114866100/529],
    ![954471/2738, 192430/37, 128151044/2809, 7612081/36],
    ![462882/1369, 192430/37, 128151044/2809, 7612081/36],
    ![459151/1369, 192430/37, 128151044/2809, 7612081/36]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 9 308161 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7830, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1197⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_2_1529
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_4_25_2129
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_20_73_5660
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_121_32187
    · exact Checkpoint.EarlyJoinFreeRows.free_41_152_6378
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [349906170, 348895978, 349103355, 349450810, 349584877, 349677924, 349559947, 159820211, 159389321, 159548261, 159570258, 80904054, 82992655, 92827701, 103561999, 103602567, 128063524, 175093936, 236171424], [987792, 990561, 989993, 989040, 988673, 988417, 988741, 2404268, 2411434, 2408791, 2408425, 4929657, 4805603, 4273918, 3805368, 3803655, 3038936, 2171441, 1562325],
  ![125364515287680, 1604671529496, 212554281600, 4527137230], 193339203513452733⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal7


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal8
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank2 1529, bank8 1694, bank14 1831, bank23 1898, bank26 2102, bank32 2243, bank44 2409, bank54 2755, bank65 3612, bank84 5564, bank95 3103, bank137 3540, bank121 32187, bank152 6378, bank198 9780, bank183 54742, bank210 11036, bank174 148759, bank169 292467] i
  head := src1196
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14455, 169120, 792149, 4094305],
    ![23965/2, 139615, 632198, 3272808],
    ![17372/3, 604934/9, 629864, 3272808],
    ![3599, 161809/4, 2933576/9, 4889248/3],
    ![60658/25, 697372/25, 211251, 1104601],
    ![16211/9, 372263/18, 211251, 1083369],
    ![18775/16, 417285/32, 396682/3, 644809],
    ![89110/121, 970670/121, 4398892/49, 3041520/7],
    ![89110/121, 970670/121, 4398892/49, 3041520/7],
    ![63754/121, 3236432/441, 543881/8, 3041520/7],
    ![63754/121, 3236432/441, 543881/8, 999166/3],
    ![63754/121, 809652/121, 951712/15, 1215872/5],
    ![671521/1681, 809652/121, 951712/15, 1215872/5],
    ![671521/1681, 9684816/1681, 1498848/29, 197156736/841],
    ![671521/1681, 2355184/441, 3530816/75, 10627600/49],
    ![954471/2738, 2355184/441, 3530816/75, 10627600/49],
    ![954471/2738, 7069930/1369, 127258544/2809, 7612081/36],
    ![462882/1369, 7069930/1369, 127258544/2809, 7612081/36],
    ![459151/1369, 7069930/1369, 127258544/2809, 7612081/36]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 10 308107 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7728, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1196⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_2_1529
    · exact Checkpoint.EarlyJoinFreeRows.free_1_8_1694
    · exact Checkpoint.EarlyJoinFreeRows.free_2_14_1831
    · exact Checkpoint.EarlyJoinFreeRows.free_3_23_1898
    · exact Checkpoint.EarlyJoinFreeRows.free_4_26_2102
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_121_32187
    · exact Checkpoint.EarlyJoinFreeRows.free_41_152_6378
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [348183810, 347719013, 347551230, 348141871, 346713063, 347778152, 346748249, 150245683, 150587662, 150705137, 150447865, 80817601, 81784538, 92051024, 104780319, 104820144, 127531580, 174561992, 235765574], [992513, 993788, 994247, 992628, 996545, 993625, 996449, 2563501, 2557813, 2555860, 2560138, 4934792, 4877360, 4313094, 3760254, 3758871, 3053810, 2177857, 1565663],
  ![125149081990680, 1605110064436, 212189016600, 4473467040], 191998565333558799⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 12, 10, 10, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal8


namespace Lower6960.EarlyJoinMainCases.HighQuadraticFinal9
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank144 4704, bank150 6517, bank120 36262, bank198 9780, bank210 11036, bank183 54742, bank174 148759, bank169 292467] i
  head := src1195
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 169611, 789260, 4134723],
    ![12303, 137663, 1244651/2, 3096562],
    ![53398/9, 596653/9, 619520, 3096562],
    ![29433/8, 640421/16, 2898574/9, 14018426/9],
    ![16211/9, 246593/12, 3371401/16, 17107361/16],
    ![24292/27, 912361/81, 4145615/36, 22797103/36],
    ![73478/121, 1185698/121, 5352251/49, 22797103/36],
    ![73478/121, 1185698/121, 5352251/49, 9465107/18],
    ![73478/121, 972637/121, 4360297/49, 19342072/49],
    ![63754/121, 3218858/441, 543881/8, 19342072/49],
    ![63754/121, 3218858/441, 543881/8, 44282362/121],
    ![61324/121, 3218858/441, 543881/8, 44282362/121],
    ![61324/121, 778469/121, 13456028/225, 56683864/225],
    ![61324/121, 778469/121, 1243349/21, 26908056/121],
    ![61324/121, 9587412/1681, 43158036/841, 26908056/121],
    ![667406/1681, 9587412/1681, 43158036/841, 26908056/121],
    ![667406/1681, 7016668/1323, 31559386/675, 10627600/49],
    ![667406/1681, 7020440/1369, 126374794/2809, 589201004/2809],
    ![954471/2738, 7020440/1369, 126374794/2809, 589201004/2809],
    ![462882/1369, 7020440/1369, 126374794/2809, 589201004/2809],
    ![459151/1369, 7020440/1369, 126374794/2809, 589201004/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 10, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 11 308048 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7627, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1195⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [347237618, 345737371, 346866748, 345292806, 345345864, 346411895, 345454338, 346601321, 167393660, 167913672, 168100202, 167868382, 115705130, 74375446, 67007639, 91113394, 105978186, 105482226, 127004852, 174035264, 235363704], [995107, 999220, 996124, 1000439, 1000293, 997371, 999996, 996852, 2278315, 2269667, 2266564, 2270420, 3384499, 5379846, 5997372, 4360389, 3718660, 3735881, 3068538, 2184210, 1568968],
  ![124935761357280, 1605544152636, 211827333600, 4446368700], 191215860069715746⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 9, 15, 16, 12, 10, 10, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticFinal9


namespace Lower6960.EarlyJoinMainCases.HighQuadraticUpper0
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 14, 20, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank65 3612, bank88 2848, bank87 4698, bank127 3592, bank131 21237, bank166 6058, bank199 9241, bank189 37687, bank176 98699, bank170 227095, bank214 10456] i
  head := src1165
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15875, 158588, 730828, 3214537],
    ![25417/2, 226429/2, 521808, 2411809],
    ![54680/9, 493670/9, 521808, 2173028],
    ![29433/8, 132983/4, 2409112/9, 9381152/9],
    ![64334/25, 567138/25, 204050, 3705625/4],
    ![17323/9, 303467/18, 683179/4, 650441],
    ![18775/16, 345125/32, 3120436/25, 12295536/25],
    ![89110/121, 800110/121, 3627436/49, 303601],
    ![89110/121, 800110/121, 3627436/49, 303601],
    ![89110/121, 800110/121, 3627436/49, 7268096/25],
    ![27452/49, 285302/49, 467451/8, 47957184/169],
    ![27452/49, 636420/121, 2769696/49, 9166784/49],
    ![688141/1681, 636420/121, 2769696/49, 9166784/49],
    ![688141/1681, 7896400/1681, 2212962/49, 36699364/225],
    ![688141/1681, 5744980/1323, 9710631/242, 282996384/1849],
    ![977501/2738, 5744980/1323, 9710631/242, 282996384/1849],
    ![466774/1369, 5744980/1323, 9710631/242, 282996384/1849],
    ![920087/2738, 5744980/1323, 9710631/242, 282996384/1849],
    ![920087/2738, 5754532/1369, 103558000/2601, 93392992/625]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 0, 8, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 26, 27] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 41 296085 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5104, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1165⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_14_88_2848
    · exact Checkpoint.EarlyJoinFreeRows.free_20_87_4698
    · exact Checkpoint.EarlyJoinFreeRows.free_21_127_3592
    · exact Checkpoint.EarlyJoinFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinFreeRows.free_41_166_6058
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_189_37687
    · exact Checkpoint.EarlyJoinFreeRows.free_76_176_98699
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [300736736, 300066489, 298734563, 299280615, 299881531, 299873292, 299243369, 162619094, 162977905, 163046919, 162902837, 74177829, 74214949, 75569266, 87566734, 101286254, 143479721, 100000000, 228015960], [1186883, 1190312, 1197128, 1194334, 1191259, 1191301, 1194525, 2357720, 2351753, 2350605, 2353001, 5395557, 5392606, 5293352, 4539286, 3901443, 2694392, 3955744, 1629396],
  ![121035431887200, 1613481528360, 205214364000, 5400259270], 161078406734163518⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 14, 12, 11, 8, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticUpper0


namespace Lower6960.EarlyJoinMainCases.HighQuadraticUpper1
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 10, 15, 14, 18, 19, 23, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank43 2152, bank50 2450, bank53 2871, bank58 2557, bank65 3612, bank82 2965, bank76 4276, bank106 3476, bank138 3813, bank161 6246, bank126 26574, bank199 9241, bank214 10456, bank183 54742, bank174 148759, bank169 292467] i
  head := src1164
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![15971, 155915, 717148, 3095243],
    ![25417/2, 432841/4, 521808, 2411809],
    ![54680/9, 472030/9, 521808, 7770789/4],
    ![29433/8, 508669/16, 2304158/9, 931866],
    ![64334/25, 541711/25, 204050, 3705625/4],
    ![73988/49, 612242/49, 1050176/9, 4631104/9],
    ![81680/81, 690280/81, 778571/9, 1500625/4],
    ![86808/121, 780102/121, 3512304/49, 8242641/25],
    ![86808/121, 754100/121, 69340, 6538249/25],
    ![86808/121, 754100/121, 69340, 6538249/25],
    ![86808/121, 754100/121, 69340, 6538249/25],
    ![230520/361, 2229550/361, 3224104/49, 6538249/25],
    ![230520/361, 1079161/200, 9720046/169, 755161/4],
    ![230520/361, 1079161/200, 9720046/169, 755161/4],
    ![961376/1681, 7477884/1681, 1092356/25, 469144/3],
    ![1355575/3362, 7477884/1681, 1092356/25, 469144/3],
    ![1355575/3362, 5469070/1323, 21050998/529, 14055561/98],
    ![1355575/3362, 5474294/1369, 98570521/2601, 47710728/343],
    ![954471/2738, 5474294/1369, 98570521/2601, 47710728/343],
    ![462882/1369, 5474294/1369, 98570521/2601, 47710728/343],
    ![459151/1369, 5474294/1369, 98570521/2601, 47710728/343]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 7, 7, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 22, 24, 0, 3, 26, 28, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 2 51 292947 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4563, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1164⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_6_43_2152
    · exact Checkpoint.EarlyJoinFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_18_76_4276
    · exact Checkpoint.EarlyJoinFreeRows.free_19_106_3476
    · exact Checkpoint.EarlyJoinFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [288651663, 288500443, 287625786, 287872981, 288089042, 287925285, 287671284, 288416897, 160293904, 160264392, 160331186, 160367572, 68797757, 79917065, 55621870, 77797652, 90234597, 90452611, 113805989, 160836401, 225271885], [1248724, 1249498, 1253974, 1252709, 1251603, 1252441, 1253741, 1249926, 2396390, 2396881, 2395770, 2395165, 5835102, 4992997, 7261657, 5139410, 4404716, 4393720, 3446848, 2387368, 1651964],
  ![119578821995700, 1616446346900, 202744696500, 5240751840], 153770323899157429⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.HighQuadraticUpper1

end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinMainPlans8_1f4c98421aa2a161
