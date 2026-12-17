import ProximityPrize.SubmissionLower.FarOdeJet
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.UpperBranch6
import ProximityPrize.SubmissionLower.R6960TerminalReceipts
import ProximityPrize.SubmissionLower.R6966ProofFarChart
import ProximityPrize.SubmissionLower.R6960RetainedSurfaceClass
import ProximityPrize.SubmissionLower.R6960RetainedCrossingLift
import ProximityPrize.SubmissionLower.R6960MarkedProtocol
import ProximityPrize.SubmissionLower.R6960RetainedCompressionPureNodes
import ProximityPrize.SubmissionLower.R6966ProofFarFreeChecks
import ProximityPrize.SubmissionLower.R6960RescueGeometryBills
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
import ProximityPrize.SubmissionLower.R6960MarkedEvaluationLedger
import ProximityPrize.SubmissionLower.R6960TerminalDegrees
import ProximityPrize.SubmissionLower.FarShortBanks
import ProximityPrize.SubmissionLower.Far7000Chart
import ProximityPrize.SubmissionLower.FarShortFactorPrice

import ProximityPrize.SubmissionLower.FarShortTerminal

-- Source: Research6969.FarRetained
section Z6969Source2533
set_option autoImplicit true
set_option Elab.async false

namespace Research7000.FarShortRetained
open Polynomial Finset
open K1 (I K p)
open K1_14 (Equation FX Seeds L atMark atX graphEval liftPoly seedEmbedding)
open KoalaRect (axisDegree axisDegree_le_iff)
open Lower6960
open FarShortTerminal (witness)
open RetainedCompression (MarkedFiber integral_project specialize incl)
open CurvatureSquares (zView Ordinate)
open RetainedShortening (Word)
open Research6969.FarShortFactorPrice (agreement wordDegree rate)
open scoped Polynomial Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

abbrev cap : ℕ := 144066601770154162
def axisCap (e : ℕ) : ℕ := (witness e).order 1-1

private theorem budget (i : Fin 74) :
    (rate (max 3 i.val)+(2*i.val-1))*(p+1)*axisCap i.val+(max 3 i.val-1)*i.val≤cap ∧
      (2*i.val-1)*axisCap i.val<p := by
  fin_cases i <;> decide +kernel

private def determinant (f : Equation) : Seeds := f.resultant f.derivative f.natDegree (f.natDegree-1)

private theorem det_axis (f : Equation) (i : Fin 2) :
    (determinant f).degreeOf i≤(2*f.natDegree-1)*axisDegree f i := by
  have coeffs := (axisDegree_le_iff f i _).mp le_rfl
  have der (j : ℕ) : (f.derivative.coeff j).degreeOf i≤axisDegree f i := by
    rw [coeff_derivative]
    have eq : ((j:Seeds)+1)=MvPolynomial.C ((j:FX)+1) := by simp
    rw [eq]
    apply (MvPolynomial.degreeOf_mul_le ..).trans
    rw [MvPolynomial.degreeOf_C,Nat.add_zero]
    exact coeffs (j+1)
  exact (ThirdPole.resultant_axis f f.derivative _ _ _ _ i coeffs der).trans
    (by rw [←Nat.add_mul]; apply Nat.mul_le_mul_right; omega)

private theorem singular (f : Equation) (sep : (f.map (algebraMap Seeds K1_14_2.SeedField)).Separable)
    (T : Finset K) (label : K→K) (inj : Function.Injective label)
    (small : (2*f.natDegree-1)*axisDegree f 0<p) :
    (T.filter (fun γ=>graphEval (label γ) (determinant f)=0)).card≤
      (2*f.natDegree-1)*(axisDegree f 0+p*axisDegree f 1) := by
  classical
  let B:=T.filter (fun γ=>graphEval (label γ) (determinant f)=0)
  let coord (γ : K) := seedEmbedding (label γ)
  have eq : (B.image coord).card=B.card := card_image_of_injective _ (seedEmbedding.injective.comp inj)
  have nz : determinant f≠0 := resultant_derivative_ne_zero_of_separable_map_fractionField f sep
  have bound := K1_10.frobenius_coefficient_exception_count p _ _ (by decide) _ nz
    (det_axis f 0) small (det_axis f 1) (B.image coord) (by
      intro z hz
      obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hγ).2)
  rw [eq] at bound
  exact bound.trans_eq (by ring)

/-- Every native retained word is paid by the projected factor tariff or
by the single mixed-axis discriminant charge. -/
theorem count {w : I→K} {s : K→K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K→K) (inj : Function.Injective label)
    (f : Equation) (pos : 0<f.natDegree) (small : f.natDegree<74)
    (sep : (f.map (algebraMap Seeds K1_14_2.SeedField)).Separable)
    (axis : ∀ j : Fin 2, axisDegree f j<(witness f.natDegree).order 1)
    (roots : ∀ γ∈T, atMark f (label γ) (s γ)=0) :
    T.card≤cap := by
  classical
  let e := f.natDegree
  let n := max 3 e
  let v := axisDegree f 0+p*axisDegree f 1
  have axis' (j : Fin 2) : axisDegree f j≤axisCap e := by
    have bound := axis j
    change axisDegree f j < (witness e).order 1 at bound
    change axisDegree f j≤(witness e).order 1-1
    omega
  obtain ⟨price, tame⟩ := budget ⟨e,small⟩
  change (rate n+(2*e-1))*(p+1)*axisCap e+(n-1)*e≤cap at price
  change (2*e-1)*axisCap e<p at tame
  have smallAxis := (Nat.mul_le_mul_left (2*e-1) (axis' 0)).trans_lt tame
  have fn : f≠0 := fun z=>by rw [z,natDegree_zero] at pos; omega
  have ep : 1≤2*e-1 := by dsimp only [e];omega
  have fp : axisDegree f 0<p := by
    have z := Nat.mul_le_mul_right (axisDegree f 0) ep
    rw [Nat.one_mul] at z
    exact z.trans_lt smallAxis
  obtain ⟨D,P,dn,pn,degree,seed,calls⟩ := integral_project f fn fp
  let B := T.filter (fun γ=>graphEval (label γ) (determinant f)=0)
  let S := T\B
  have bad : B.card≤(2*e-1)*v := singular f sep T label inj smallAxis
  let z (γ : K) := algebraMap K L (label γ)
  have lift_inj : Function.Injective z := (algebraMap K L).injective.comp inj
  have dnon : incl D≠0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) FX)).mpr dn
  have marks (γ : K) (mem : γ∈S) : MarkedFiber P (z γ) (liftPoly (s γ)) := by
    obtain ⟨tg,good⟩:=mem_sdiff.mp mem
    have safe : graphEval (label γ) (determinant f)≠0 :=
      fun eq=>good (mem_filter.mpr ⟨tg,eq⟩)
    have full := natDegree_map_eq_of_resultant_derivative_padded_ne_zero (graphEval (label γ)) f le_rfl safe
    have separable := separable_map_of_resultant_derivative_padded_ne_zero (graphEval (label γ)) f le_rfl pos safe
    have root : (f.map (graphEval (label γ))).eval (atX (s γ))=0 := by rw [eval_map]; exact roots γ tg
    have eq := calls (label γ)
    have smap : ((specialize P (z γ)).map incl).natDegree=(specialize P (z γ)).natDegree :=
      natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial L) FX) _
    refine ⟨?_,?_,?_⟩
    · rw [← smap,eq,natDegree_C_mul dnon,full,degree]
    · rw [eq]; exact separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr dnon))
    · apply (IsFractionRing.injective (Polynomial L) FX)
      rw [← Polynomial.eval_map_apply,eq,map_zero,eval_mul,eval_C]
      exact mul_eq_zero.mpr (Or.inr root)
  have sub : S⊆T := sdiff_subset
  have wordS : Word agreement wordDegree w s S :=
    ⟨words.distinct.mono sub,fun γ hγ=>words.degree γ (sub hγ),fun γ hγ=>words.hits γ (sub hγ)⟩
  have ord : P.natDegree≤n := degree.trans_le (le_max_right _ _)
  have nsmall : n<74 := max_lt (by decide) small
  have counted := Research6969.FarShortFactorPrice.price wordS z lift_inj P pn n v (le_max_left _ _) nsmall ord seed marks
  have eq : S.card+B.card=T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have axisSum : v≤(p+1)*axisCap e := by
    unfold v
    exact (Nat.add_le_add (axis' 0) (Nat.mul_le_mul_left p (axis' 1))).trans_eq (by ring)
  rw [←eq]
  calc
    _ ≤ rate n*v+(n-1)*e+(2*e-1)*v := Nat.add_le_add (by simpa only [degree] using counted) bad
    _ = (rate n+(2*e-1))*v+(n-1)*e := by rw [Nat.add_mul]; ring
    _ ≤ _ := (Nat.add_le_add_right (Nat.mul_le_mul_left _ axisSum) _).trans
      (by simpa only [Nat.mul_assoc] using price)

end
end Research7000.FarShortRetained
end Z6969Source2533

-- Source: Research6969.FarRescueRates
section Z6969Source2534
set_option autoImplicit true
set_option Elab.async false

section Merged_R6960RescueGeometryTariffs

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.FarShortRescueGeometry
open Finset Polynomial ProximityPrize.Benchmark
open P1 (K I node p)
open K1_14 (Shape FX Seeds)
open K1_14_2 (ODE fixedAt RootSeedSection SeedField)
open K1_14_2_2 (ODECaps)
open K1_14_2_4 (taylorPower ordinateBound)
open P1_7_3 (persistentNodes hits_persistent section_bounds regular_chart persistent_taylor)
open P1_7_4 (ODEGuard)
open P1_7_4_3 (mix mix_eq cast_mixed short_cut)
open K1_13 (Geom Row extend embed)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14_2_5 (clear_equation factor_cover)
open K1_14_3_6 (power totalCap topCap)
open scoped Classical BigOperators

private abbrev agreement : ℕ := 179273
private abbrev blockLength : ℕ := 262144
abbrev endpointDegree : ℕ := 134604

structure FixedWord (w : I → K) (U : Finset K) (s : K → (Polynomial K)) (d : ℕ) : Prop where
  distinct : Set.InjOn s (U : Set K)
  degree : ∀ γ ∈ U, (s γ).natDegree ≤ d
  hits : ∀ γ ∈ U, ∃ B : Finset I, agreement ≤ B.card ∧ ∀ i ∈ B, (s γ).eval (node i) = w i
theorem persistent_card_le {w U s d} (hw : FixedWord w U s d) (hU : 1 < U.card) :
    (persistentNodes w U s).card ≤ d := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hU
  let P := s a - s b
  have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (hw.distinct ha hb eq)
  refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective P hp _ ?_).trans
    ((natDegree_sub_le _ _).trans (max_le (hw.degree a ha) (hw.degree b hb)))
  intro i hi
  change ((s a) - (s b)).eval (node i) = 0
  rw [Polynomial.eval_sub, hits_persistent ha hi, hits_persistent hb hi, sub_self]
theorem section_incidence {w U s d} (hw : FixedWord w U s d) (D : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ U, (s γ).eval (node i) ≠ w i) →
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤ D) :
    (agreement - (persistentNodes w U s).card) * U.card ≤
      (blockLength - (persistentNodes w U s).card) * D := by
  classical
  let sites := persistentNodes w U s
  let nodes : Finset I := univ \ sites
  let hits (γ : K) := nodes.filter fun i => (s γ).eval (node i) = w i
  let occ (i : I) := U.filter fun γ => (s γ).eval (node i) = w i
  have hhit (γ : K) (hγ : γ ∈ U) : agreement - sites.card ≤ (hits γ).card := by
    obtain ⟨B, hB, hvals⟩ := hw.hits γ hγ
    let good : Finset I := univ.filter fun i => (s γ).eval (node i) = w i
    have hgood : agreement ≤ good.card :=
      hB.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hvals i hi⟩)
    have hZG : sites ⊆ good := fun i hi => mem_filter.mpr ⟨mem_univ _, hits_persistent hγ hi⟩
    have heq : hits γ = good \ sites := by
      ext i
      simp only [hits, nodes, good, mem_filter, mem_sdiff, mem_univ, true_and]
      exact and_comm
    rw [heq, card_sdiff_of_subset hZG]
    exact Nat.sub_le_sub_right hgood _
  have hnodes : nodes.card = blockLength - sites.card := by
    rw [card_sdiff_of_subset (subset_univ sites), card_univ, IRSProfile.card_index]
  calc
    _ = ∑ γ ∈ U, (agreement - sites.card) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ γ ∈ U, (hits γ).card := sum_le_sum hhit
    _ = ∑ i ∈ nodes, (occ i).card := by simp only [hits, occ, card_filter]; rw [sum_comm]
    _ ≤ ∑ _i ∈ nodes, D := by
      apply sum_le_sum
      intro i hi
      apply hsection i
      by_contra! h
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ = _ := by rw [sum_const, smul_eq_mul, hnodes]
private def rho (s : ℕ) : ℚ :=
  ((blockLength - s : ℕ) : ℚ) / ((agreement - s : ℕ) : ℚ)
abbrev density : ℚ := (blockLength : ℚ) / agreement
private theorem weights {s d : ℕ} (hs : s ≤ d) (hd : d < agreement)
    (haux : rho d ≤ density * d) :
    rho s ≤ rho d ∧ rho s * (max 1 (d-s) : ℕ) ≤ density * d := by
  have hAN : agreement ≤ blockLength := by decide
  have hsA := hs.trans_lt hd
  have hdN := hd.le.trans hAN
  have hsN := hs.trans hdN
  have hAs : (0 : ℚ) < (agreement : ℚ) - s := sub_pos.mpr (by exact_mod_cast hsA)
  have hAd : (0 : ℚ) < (agreement : ℚ) - d := sub_pos.mpr (by exact_mod_cast hd)
  have hmain : rho s ≤ rho d := by
    unfold rho
    rw [Nat.cast_sub hsN, Nat.cast_sub hsA.le, Nat.cast_sub hdN, Nat.cast_sub hd.le]
    apply (div_le_div_iff₀ hAs hAd).mpr
    have h := mul_nonneg (sub_nonneg.mpr (show (s : ℚ) ≤ d by exact_mod_cast hs))
      (sub_nonneg.mpr (show (agreement : ℚ) ≤ blockLength by exact_mod_cast hAN))
    nlinarith only [h]
  refine ⟨hmain, ?_⟩
  by_cases heq : s = d
  · subst s
    simpa using haux
  have hpos : 1 ≤ d - s := by omega
  rw [max_eq_right hpos]
  have hden : (0 : ℚ) < (agreement : ℚ) := by exact_mod_cast (by decide : 0 < agreement)
  have hfrac : ((d-s : ℕ) : ℚ) / ((agreement-s : ℕ) : ℚ) ≤ (d : ℚ) / agreement := by
    rw [Nat.cast_sub hs, Nat.cast_sub hsA.le]
    apply (div_le_div_iff₀ hAs hden).mpr
    have h := mul_nonneg (Nat.cast_nonneg s : (0 : ℚ) ≤ s) hAd.le
    nlinarith only [h]
  calc
    _ = ((blockLength-s : ℕ) : ℚ) * (((d-s : ℕ) : ℚ) / ((agreement-s : ℕ) : ℚ)) := by
      unfold rho
      ring
    _ ≤ (blockLength : ℚ) * ((d : ℚ) / agreement) :=
      mul_le_mul (by exact_mod_cast Nat.sub_le blockLength s) hfrac (by positivity) (by positivity)
    _ = density * d := by ring
private theorem rho_at_endpoint {d : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 134604) :
    rho d ≤ density * d := by
  have hdA : d < agreement := hh.trans_lt (by decide)
  have hdN : d ≤ blockLength := hh.trans (by decide)
  have hrho : rho d ≤ 17 := by
    unfold rho
    have hp : (0 : ℚ) < ((agreement - d : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hdA
    apply (div_le_iff₀ hp).mpr
    rw [Nat.cast_sub hdN, Nat.cast_sub hdA.le]
    change (262144 : ℚ) - d ≤ 17 * ((179273 : ℚ) - d)
    have hQ : (d : ℚ) ≤ 134604 := by exact_mod_cast hh
    linarith only [hQ]
  have hDensity : 1 ≤ density := by
    apply (le_div_iff₀ (show (0 : ℚ) < (agreement : ℚ) by positivity)).mpr
    rw [one_mul]
    exact_mod_cast (by decide : agreement ≤ blockLength)
  exact hrho.trans (calc
    (17 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 17 ≤ d by omega)
    _ = 1 * (d : ℚ) := (one_mul _).symm
    _ ≤ density * d := mul_le_mul_of_nonneg_right hDensity (Nat.cast_nonneg _))
private theorem taylorPower_cast {g : ℕ} (hg : 0 < g) :
    (taylorPower g : ℚ) = 2 * (g : ℚ) - 1 := by
  unfold taylorPower
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl
private theorem regular_count {n g H d : ℕ} {U : Finset K} {s : K → Polynomial K} {w}
    (A : K1_14_2_4.RegularChart U s g H n) (hw : FixedWord w U s d)
    (hg : 0 < g) (hl : 131071 ≤ d) (hh : d ≤ 134604) :
    (U.card : ℚ) ≤ (2 * density * d * (taylorPower g : ℚ) + rho d) * H + 1 := by
  have hbound : 0 ≤ (2 * density * d * (taylorPower g : ℚ) + rho d) * (H : ℚ) := by
    unfold rho
    positivity
  by_cases hc : U.card ≤ 1
  · have h : (U.card : ℚ) ≤ 1 := by exact_mod_cast hc
    linarith only [h, hbound]
  let sites := persistentNodes w U s
  let t := max 1 (d-sites.card)
  have hd : d < agreement := hh.trans_lt (by decide)
  have hs : sites.card ≤ d := persistent_card_le hw (by omega)
  have ht : 0 < t := (by decide : 0 < 1).trans_le (le_max_left _ _)
  have htp : t < p := (max_le (by omega : 1 ≤ d) (Nat.sub_le _ _)).trans_lt
    (hh.trans_lt (by decide))
  have hdt : d ≤ sites.card + t := by
    have h := le_max_right 1 (d-sites.card)
    omega
  obtain ⟨C, hreconstruct⟩ := persistent_taylor sites w hdt htp hg A.equation A.equation_degree
  let D := taylorPower t * (g * H) + ordinateBound t g * H
  have hsection := section_bounds (w := w) A ht hw.distinct C fun γ hγ =>
    hreconstruct _ _ (hw.degree γ hγ) (fun _ hi => hits_persistent hγ hi) (A.root γ hγ) (A.simple γ hγ)
  have hinc : ((agreement - sites.card : ℕ) : ℚ) * U.card ≤ ((blockLength - sites.card : ℕ) : ℚ) * D := by
    exact_mod_cast section_incidence hw D hsection
  have hden : (0 : ℚ) < ((agreement - sites.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
  have hcard : (U.card : ℚ) ≤ rho sites.card * (D : ℚ) := by
    rw [rho, div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).mpr
    calc
      _ = ((agreement - sites.card : ℕ) : ℚ) * U.card := mul_comm _ _
      _ ≤ _ := hinc
  obtain ⟨hρ, hρt⟩ := weights hs hd (rho_at_endpoint hl hh)
  have hρb : rho sites.card * (taylorPower t : ℚ) ≤ 2 * density * d := by
    have hb : (taylorPower t : ℚ) ≤ 2 * (t : ℚ) := by
      exact_mod_cast (Nat.sub_le (2*t) 1 : taylorPower t ≤ 2*t)
    have hρ0 : 0 ≤ rho sites.card := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h := mul_le_mul_of_nonneg_left hb hρ0
    nlinarith only [h, hρt]
  have hsum : g + (g - 1) = taylorPower g := by unfold taylorPower; omega
  have hD : D = (taylorPower t * taylorPower g + 1) * H := by
    rw [← hsum]
    dsimp [D, ordinateBound]
    ring
  refine hcard.trans (le_add_of_le_of_nonneg ?_ zero_le_one)
  calc
    _ = (rho sites.card * (taylorPower t : ℚ) * (taylorPower g : ℚ) + rho sites.card) * H := by
      rw [hD]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hρb (Nat.cast_nonneg _)) hρ) (Nat.cast_nonneg _)

/-- Degree and agreement at the new upper height, for an arbitrary set
of marks from the actual anchored family. -/
theorem fixed_word {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat≤3533) {T : Finset K} (hT : T⊆Γ) :
    FixedWord M.word T F.scalar endpointDegree where
  distinct := F.distinct.mono hT
  degree := by
    intro γ hγ
    rcases (F.mark γ (hT hγ)).scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar γ).natDegree : ℤ)≤131071+M.overhead at bound
      change (F.scalar γ).natDegree≤134604
      omega
  hits := by
    intro γ hγ
    let A := F.mark γ (hT hγ)
    exact ⟨A.bad.support,A.bad.agreement,A.scalar_hits⟩

def curveUnit (g : ℕ) : ℚ :=
  (2*(g : ℚ)-1)*(1+2*density*endpointDegree)+rho endpointDegree

def CurveTariff {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ) : Prop :=
  ∀ T⊆Γ,∀ J g H,0<g → g≤80 →
    K1_14_2.SmallRootCurve J g H →
    Module.finrank SeedField (RootSeedSection J)<p →
    (∀ γ∈T,K1_14_2.OnRoot J (M.label γ) (F.scalar γ)) →
    (T.card : ℚ)≤curveUnit g*H+g

theorem curve_tariff {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat≤3533) : CurveTariff F := by
  intro T hT J g H hg hgLimit hcurve _ hmarks
  obtain ⟨U,hU,hexc,n,⟨A⟩⟩ := regular_chart T M.label F.scalar J g H hg
    (hgLimit.trans_lt (by decide)) hcurve (label_injective M).injOn hmarks
  have hregular := regular_count A (fixed_word F hi (hU.trans hT)) hg (by decide) (by decide)
  have hgQ : (1 : ℚ)≤g := by exact_mod_cast hg
  have hexcQ : ((T \ U).card : ℚ)≤(taylorPower g : ℚ)*H := by exact_mod_cast hexc
  calc
    (T.card : ℚ) = ((T \ U).card : ℚ)+(U.card : ℚ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card hU).symm
    _ ≤ (taylorPower g : ℚ)*H + ((2*density*endpointDegree*(taylorPower g : ℚ)+rho endpointDegree)*H+1) :=
      add_le_add hexcQ hregular
    _ ≤ (taylorPower g : ℚ)*H + ((2*density*endpointDegree*(taylorPower g : ℚ)+rho endpointDegree)*H+g) :=
      add_le_add le_rfl (add_le_add le_rfl hgQ)
    _ = curveUnit g*H+g := by rw [taylorPower_cast hg]; unfold curveUnit; ring

theorem section_bound {w : I → K} {T : Finset K} {s : K → (Polynomial K)} {d a v : ℕ}
    (hw : FixedWord w T s d) (f : Row 2) (hf : Irreducible f) (hfpos : 0 < f.degreeOf 1)
    (hreg : ∀ γ ∈ T, RegularAt 1 f (extend (s γ))) (ha : 0 < a) (hv : 0 < v)
    (i : I) (hmiss : ∃ γ ∈ T, (s γ).eval (node i) ≠ w i)
    (cut : MvPolynomial (Fin 2) CenterField)
    (hcut : cut ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 a v)
    (heval : ∀ γ ∈ T, MvPolynomial.aeval (marked (extend (s γ))) cut = 0 ↔
      (s γ).eval (node i) = w i) :
    (T.filter fun γ => (s γ).eval (node i) = w i).card ≤
      MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) a v := by
  classical
  let x (γ : K) := marked (extend (s γ))
  have hx : Set.InjOn x (T : Set K) := fun _ ha _ hb heq =>
    hw.distinct ha hb (Polynomial.map_injective _ embed.injective (marked_injective heq))
  have hroot (γ : K) (hγ : γ ∈ T) : MvPolynomial.aeval (x γ) (plane f) = 0 := by
    dsimp only [x]
    rw [aeval_plane, (hreg γ hγ).1, map_zero]
  have hproper : cut ∉ Ideal.span {plane f} := by
    obtain ⟨η, hη, hbad⟩ := hmiss
    intro hmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    exact hbad ((heval η hη).mp (by rw [hq, map_mul, hroot η hη, zero_mul]))
  let hits := T.filter fun γ => (s γ).eval (node i) = w i
  have hplane : plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (f.degreeOf 1) := by
    intro m hm
    have hm' := MvPolynomial.support_map_subset toCenter f hm
    exact ⟨MvPolynomial.le_totalDegree hm', MvPolynomial.monomial_le_degreeOf 1 hm'⟩
  have hc := capped_cut_card ha hv (plane_ne_zero hf.ne_zero) (plane_prime hf hfpos)
    hplane hcut hproper (hits.image x) (by
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hγT, hγi⟩ := Finset.mem_filter.mp hγ
      exact ⟨hroot γ hγT, (heval γ hγT).mpr hγi⟩)
  rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hc

theorem fixed_bound {w T s d B J} (hw : FixedWord w T s d) (guard : ODEGuard B J)
    (G : ODE) (hG : ODECaps G B J) (hroot : ∀ γ ∈ T, fixedAt G (s γ) = 0)
    (a v : ℚ) (hv : 0 ≤ v) (hva : v ≤ a)
    (count : ∀ U ⊆ T, ∀ f : Row 2, Irreducible f → 0 < f.degreeOf 1 →
      f.totalDegree ≤ B → f.degreeOf 1 ≤ J →
      (∀ γ ∈ U, RegularAt 1 f (extend (s γ))) →
      (U.card : ℚ) ≤ mix f.totalDegree (f.degreeOf 1) a v + 1) :
    (T.card : ℚ) ≤ mix B J a v + (B^2 : ℕ) := by
  classical
  obtain ⟨q, hq, hb, hj, hsolve⟩ := clear_equation G hG.1 hG.2.1 hG.2.2
  obtain ⟨A, R, hA, hAb, hAj, hR, hRd, hcover⟩ :=
    factor_cover q hq guard.bmin guard.small hb hj
  let ordinary := T.filter fun γ => R.eval (extend (s γ)) = 0
  let reg (g : Row 2) := T.filter fun γ => RegularAt 1 g (extend (s γ))
  have hord : ordinary.card ≤ B * (B - 1) := by
    let v (γ : K) := extend (s γ)
    have hinj : Set.InjOn v (ordinary : Set K) := fun _ ha _ hb he =>
      hw.distinct (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective he)
    have hcard : (ordinary.image v).card ≤ R.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
      exact (Polynomial.mem_roots hR).mpr (Finset.mem_filter.mp hγ).2
    rw [Finset.card_image_of_injOn hinj] at hcard
    exact hcard.trans hRd
  have htotal : T.card ≤ ordinary.card + ∑ g ∈ A, (reg g).card := by
    have hsub : T ⊆ ordinary ∪ A.biUnion reg := by
      intro γ hγ
      rcases hcover _ (hsolve _ (hroot γ hγ)) with hr | ⟨g, ha, hr⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨g, ha, Finset.mem_filter.mpr ⟨hγ, hr⟩⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hnum : A.card ≤ B := by
    calc
      A.card = ∑ _ ∈ A, 1 := by simp
      _ ≤ ∑ g ∈ A, g.totalDegree := Finset.sum_le_sum fun g hg =>
        (hA g hg).2.trans_le (g.degreeOf_le_totalDegree 1)
      _ ≤ B := hAb
  have hlocal (f : Row 2) (hf : f ∈ A) :
      ((reg f).card : ℚ) ≤ mix f.totalDegree (f.degreeOf 1) a v + 1 :=
    count (reg f) (Finset.filter_subset _ _) f (hA f hf).1 (hA f hf).2
      ((Finset.single_le_sum (fun g _ => Nat.zero_le g.totalDegree) hf).trans hAb)
      ((Finset.single_le_sum (fun g _ => Nat.zero_le (g.degreeOf 1)) hf).trans hAj)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hreg : (∑ g ∈ A, ((reg g).card : ℚ)) ≤ mix B J a v + B := by
    refine (Finset.sum_le_sum hlocal).trans ?_
    simp only [mix_eq (MvPolynomial.degreeOf_le_totalDegree _ _), mix_eq guard.jb,
      Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbt : (∑ g ∈ A, (g.totalDegree : ℚ)) ≤ B := by exact_mod_cast hAb
    have hjt : (∑ g ∈ A, (g.degreeOf 1 : ℚ)) ≤ J := by exact_mod_cast hAj
    have hnr : (A.card : ℚ) ≤ B := by exact_mod_cast hnum
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hbt hv)
      (mul_le_mul_of_nonneg_right hjt (sub_nonneg.mpr hva))) hnr
  have hbox : B * (B-1) + B = B^2 := by
    calc
      _ = B * ((B-1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans guard.bmin), pow_two]
  have hs : (T.card : ℚ) ≤ ordinary.card + ∑ g ∈ A, ((reg g).card : ℚ) := by exact_mod_cast htotal
  have ho : (ordinary.card : ℚ) ≤ (B * (B-1) : ℕ) := by exact_mod_cast hord
  have hboxQ : (↑(B * (B-1) : ℕ) : ℚ) + B = (B^2 : ℕ) := by exact_mod_cast hbox
  linarith only [hs,ho,hreg,hboxQ]



private theorem word_subset {w T s d} (hw : FixedWord w T s d) {U : Finset K}
    (hU : U ⊆ T) : FixedWord w U s d :=
  ⟨hw.distinct.mono hU, fun γ hγ => hw.degree γ (hU hγ), fun γ hγ => hw.hits γ (hU hγ)⟩
def siteRatio (m : ℕ) : ℚ :=
  ((blockLength - m : ℕ) : ℚ) / ((agreement - m : ℕ) : ℚ)
def persistentTotal (d B : ℕ) : ℚ := siteRatio d + 2 * density * d * (B-1 : ℕ)
def persistentTop (d B J : ℕ) : ℚ :=
  min (persistentTotal d B) (density * d * (2*J-1 : ℕ))
private theorem persistentTotal_nonneg (d B : ℕ) : 0 ≤ persistentTotal d B := by
  unfold persistentTotal siteRatio
  positivity
private theorem caps_weighted {d m B J : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 134604)
    (hm : m ≤ d) (hJ : 0 < J) :
    let t := max 1 (d-m)
    siteRatio m * totalCap t B ≤ persistentTotal d B ∧
      siteRatio m * topCap t B J ≤ persistentTop d B J := by
  let t := max 1 (d-m)
  have hd : d < agreement := hh.trans_lt (by decide)
  obtain ⟨hMu, hLambda⟩ := weights hm hd (rho_at_endpoint hl hh)
  change siteRatio m ≤ siteRatio d at hMu
  change siteRatio m * t ≤ density * d at hLambda
  have hRatio : 0 ≤ siteRatio m := by unfold siteRatio; positivity
  have hp : (power t : ℚ) ≤ 2 * (t : ℚ) := by
    exact_mod_cast (Nat.sub_le (2 * t) 3)
  have hpow : siteRatio m * power t ≤ 2 * (density * d) := by
    have h := mul_le_mul_of_nonneg_left hp hRatio
    linarith only [h,hLambda]
  have htot : siteRatio m * totalCap t B ≤ persistentTotal d B := by
    unfold totalCap persistentTotal
    push_cast
    rw [mul_add, mul_one, ← mul_assoc, show 2 * density * (d : ℚ) = 2 * (density * d) from
      mul_assoc _ _ _]
    exact add_le_add hMu (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  refine ⟨htot, ?_⟩
  unfold persistentTop
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast
      (show topCap t B J ≤ totalCap t B from min_le_left _ _)) hRatio).trans htot
  · have hcap : topCap t B J ≤ t * (2*J-1) := by
      apply (min_le_right _ _).trans
      rw [show 2*J-1 = 2*(J-1)+1 by omega, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ (Nat.sub_le (2*t) 3)).trans_eq (by ring)) _
    calc
      _ ≤ siteRatio m * ((t * (2*J-1) : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcap) hRatio
      _ = (siteRatio m * t) * (2*J-1 : ℕ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLambda (Nat.cast_nonneg _)
private theorem persistent_regular {w T s d B J} (hw : FixedWord w T s d)
    (hl : 131071 ≤ d) (hh : d ≤ 134604) (hJ : 0 < J)
    (f : Row 2) (hf : Irreducible f) (hfpos : 0 < f.degreeOf 1)
    (hb : f.totalDegree ≤ B) (hj : f.degreeOf 1 ≤ J)
    (hreg : ∀ γ ∈ T, RegularAt 1 f (extend (s γ))) :
    (T.card : ℚ) ≤
      mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J) + 1 := by
  have hpos : 0 ≤ mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J) := by
    have ha : 0 ≤ persistentTotal d B := persistentTotal_nonneg d B
    have hv : 0 ≤ persistentTop d B J := le_min ha (by positivity)
    unfold mix
    positivity
  by_cases hsmall : T.card ≤ 1
  · exact (show (T.card : ℚ) ≤ 1 from by exact_mod_cast hsmall).trans (by linarith only [hpos])
  let sites := persistentNodes w T s
  let t := max 1 (d-sites.card)
  have hs : sites.card ≤ d := persistent_card_le hw (by omega)
  have ht : t ≤ d := max_le (by omega) (Nat.sub_le _ _)
  have htpos : 0 < t := (Nat.le_max_left _ _)
  have hsum : d ≤ sites.card + t := by
    have h := Nat.le_max_right 1 (d-sites.card)
    omega
  have hd : d < agreement := hh.trans_lt (by decide)
  have hdp := hd.trans (by decide : agreement < p)
  have ha : 0 < totalCap t B := by simp [totalCap]
  have hv : 0 < topCap t B J := lt_min ha ((Nat.le_add_left _ _).trans' htpos)
  let D := MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) (totalCap t B) (topCap t B J)
  have hcount := section_incidence hw D (fun i hi => by
    obtain ⟨cut, hc, he⟩ := short_cut f hdp ht hJ hb hj sites hsum w i
    exact section_bound hw f hf hfpos hreg ha hv i hi cut hc
      (fun γ hγ => he _ (hw.degree γ hγ) (hreg γ hγ) (fun _ hj => hits_persistent hγ hj)))
  have hgap : (0 : ℚ) < ((agreement-sites.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
  have hratio : (T.card : ℚ) ≤ siteRatio sites.card * D := by
    unfold siteRatio
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hgap).mpr
    rw [mul_comm (T.card : ℚ)]
    exact_mod_cast hcount
  have hvle : topCap t B J ≤ totalCap t B := min_le_left _ _
  dsimp only [D] at hratio
  rw [cast_mixed (f.degreeOf_le_totalDegree 1) hvle] at hratio
  obtain ⟨hcapA, hcapV⟩ := caps_weighted (B := B) hl hh hs hJ
  refine hratio.trans ?_
  unfold mix
  calc
    _ = (↑(f.totalDegree - f.degreeOf 1 : ℕ) : ℚ) * (siteRatio sites.card * topCap t B J) +
        f.degreeOf 1 * (siteRatio sites.card * totalCap t B) := by ring
    _ ≤ (↑(f.totalDegree - f.degreeOf 1 : ℕ) : ℚ) * persistentTop d B J +
        f.degreeOf 1 * persistentTotal d B :=
      add_le_add (mul_le_mul_of_nonneg_left hcapV (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hcapA (Nat.cast_nonneg _))
    _ ≤ _ := le_add_of_nonneg_right (by decide)

/-- The explicit persistent ODE tariff on the actual family. -/
def fixedFee (B J : ℕ) : ℕ :=
  (mix B J (persistentTotal endpointDegree B) (persistentTop endpointDegree B J)).ceil.toNat+B^2

theorem fixed_count {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat≤3533) {B J : ℕ} (guard : ODEGuard B J)
    (G : ODE) (caps : ODECaps G B J) {T : Finset K} (hT : T⊆Γ)
    (roots : ∀ γ∈T,fixedAt G (F.scalar γ)=0) :
    T.card≤fixedFee B J := by
  have hw := fixed_word F hi hT
  let a := persistentTotal endpointDegree B
  let v := persistentTop endpointDegree B J
  have ha : 0≤a := persistentTotal_nonneg _ _
  have hv : 0≤v := le_min ha (by positivity)
  have h := fixed_bound hw guard G caps roots a v hv (min_le_left _ _)
    (fun U hU=>persistent_regular (word_subset hw hU) (by decide) (by decide) guard.jpos)
  let r := mix B J a v
  have hceil : r≤(r.ceil.toNat : ℕ) := by
    have hs : (r.ceil : ℚ)≤(r.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat r.ceil
    exact Rat.le_ceil.trans hs
  change T.card≤r.ceil.toNat+B^2
  have bound : (T.card : ℚ)≤(r.ceil.toNat : ℚ)+(B^2 : ℕ) :=
    h.trans (add_le_add hceil le_rfl)
  exact_mod_cast bound


end Lower6960.FarShortRescueGeometry

end
end Merged_R6960RescueGeometryTariffs

section Merged_R6960RescueGeometryRates

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.FarShortRescueGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Seeds graphEval)
open K1_14_2 (Ambient OnJet SeedField RootSeedSection)
open K1_14_2_2 (CutCover CurveGeometry)
open K1_14_2_3 (SeedSlice seedImage rootImage constantCoefficients DefinedOverConstants seedLength yLength)
open K1_14_2_3 (on_root on_seed moving_graph_count seed_graph_count equal_image_degree union_card_le)
open scoped Classical BigOperators

structure RateOK (a h : ℚ) : Prop where
  degree : ((p+1 : ℕ) : ℚ)/81≤a
  height : 0≤h
  interpolation : ∀ g : ℕ,0<g → g≤80 →
    max 0 (1-a*g/((p+1 : ℕ) : ℚ))*curveUnit g≤h

def curveMarks {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ) (C : CutCover) : Finset K :=
  C.curves.biUnion (fun J=>Γ.filter (OnMark F J))

theorem mem_curveMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {C : CutCover} {J : Ideal Ambient} {γ : K} (mark : γ∈Γ)
    (curve : J∈C.curves) (on : OnMark F J γ) : γ∈curveMarks F C :=
  mem_biUnion.mpr ⟨J,curve,mem_filter.mpr ⟨mark,on⟩⟩

private theorem projected_curve : K1_14_2_3.c2 :=
  K1_14_2_3_2.of_children K1_14_2_3_2_1.proof K1_14_2_3_2_2.proof
private theorem seed_slice {I : Ideal Ambient} (h : CurveGeometry I) : SeedSlice I :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
private theorem mark_graph {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {I : Ideal Ambient} {C : Seeds} (hC : seedImage I = Ideal.span {C}) :
    ∀ z ∈ (Γ.filter (OnMark F I)).image M.label, graphEval z C = 0 := by
  intro z hz
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
  apply on_seed (Finset.mem_filter.mp hγ).2
  rw [hC]
  exact Ideal.mem_span_singleton_self C
private theorem translated_card {u del} (M : Model u del) (T : Finset K) :
    (T.image M.label).card = T.card :=
  Finset.card_image_of_injective _ (fun _ _ hab => sub_left_inj.mp hab)
private theorem direct_count {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {I : Ideal Ambient} {C : Seeds} (hC : C ≠ 0) (hI : seedImage I = Ideal.span {C})
    (hp : C.totalDegree < p) :
    (Γ.filter (OnMark F I)).card ≤ (p+1)*C.totalDegree := by
  have h := seed_graph_count C hC hp ((Γ.filter (OnMark F I)).image M.label) (mark_graph F hI)
  rwa [translated_card] at h
private theorem interpolate (g : ℕ) (a h d H T : ℚ) (hg : 0 < g)
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hu : RateOK a h)
    (direct : T ≤ ((p+1 : ℕ) : ℚ)*d)
    (tariff : g ≤ 80 → T ≤ curveUnit g * H + g) :
    T ≤ a*(d*g) + h*H + g := by
  let q : ℚ := (p+1 : ℕ)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.succ_pos p)
  have ha : 0 ≤ a := (show 0 ≤ q/81 by positivity).trans hu.degree
  by_cases large : q ≤ a*g
  · calc
      T ≤ q*d := direct
      _ ≤ (a*g)*d := mul_le_mul_of_nonneg_right large hd
      _ = a*(d*g) := by ring
      _ ≤ _ := by
        have hn := mul_nonneg hu.height hH
        have hgq : (0 : ℚ) ≤ g := Nat.cast_nonneg _
        linarith
  · have hgsmall : g ≤ 80 := by
      by_contra! h
      have hgQ : (81 : ℚ) ≤ g := by exact_mod_cast Nat.succ_le_of_lt h
      have he : q/81*81 = q := by ring
      apply large
      rw [← he]
      exact mul_le_mul hu.degree hgQ (by norm_num) ha
    let θ := a*g/q
    have hθ : 0 ≤ θ := div_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) hq.le
    have hc : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa using (le_of_lt (lt_of_not_ge large))))
    have hh : (1-θ)*curveUnit g ≤ h := by
      have hf := hu.interpolation g hg hgsmall
      rw [max_eq_right hc] at hf
      exact hf
    calc
      T = θ*T+(1-θ)*T := by ring
      _ ≤ θ*(q*d)+(1-θ)*(curveUnit g*H+g) :=
        add_le_add (mul_le_mul_of_nonneg_left direct hθ)
          (mul_le_mul_of_nonneg_left (tariff hgsmall) hc)
      _ = a*(d*g)+((1-θ)*curveUnit g)*H+(1-θ)*g := by
        dsimp only [θ]
        field_simp [hq.ne']; ring
      _ ≤ _ := by
        have hlast : (1-θ)*(g : ℚ) ≤ g := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (sub_le_self 1 hθ) (Nat.cast_nonneg (α := ℚ) g)
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hH)) hlast
private theorem rated_component {u del} {M : Model u del} {Γ} (F : Family M Γ)
    (tariff : CurveTariff F) {a h globalCap localCap : ℚ} (hu : RateOK a h)
    (hmin : min globalCap localCap ≤ a) {I : Ideal Ambient} (geom : CurveGeometry I)
    (hglobal : (seedLength I : ℚ) ≤ globalCap) (hlocal : (seedLength I : ℚ) ≤ localCap)
    (hp : seedLength I < p) :
    ((Γ.filter (OnMark F I)).card : ℚ) ≤
      a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I := by
  let T := Γ.filter (OnMark F I)
  let D := seedLength I
  let H := yLength I
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  have hH : (0 : ℚ) ≤ H := Nat.cast_nonneg _
  have ha : 0 ≤ a := (show (0 : ℚ) ≤ ((p+1 : ℕ) : ℚ)/81 by positivity).trans hu.degree
  obtain ⟨f, hf, he, hpos, hd⟩ := K1_14_2_3_1.proof I (seed_slice geom)
  have hdq : (f.totalDegree : ℚ) ≤ D := by exact_mod_cast hd
  by_cases hconst : DefinedOverConstants (seedImage I)
  · obtain ⟨Q, hQ, heQ⟩ := hconst
    have hdeg : f.totalDegree = Q.totalDegree := equal_image_degree f hf.ne_zero Q (he.symm.trans heQ)
    obtain ⟨g, hg, hroot, hgD⟩ := projected_curve I Q (seed_slice geom) geom.2.2.2.2 hQ heQ
    have hgcap : g ≤ D := (Nat.le_mul_of_pos_left g (hdeg ▸ hpos)).trans hgD
    have hp' : Module.finrank SeedField (RootSeedSection (rootImage I)) < p := by
      obtain ⟨_, Q', hQ', hQ'proj, _, hlen, _, _⟩ := hroot
      have heQ' : seedImage I = Ideal.span {MvPolynomial.map constantCoefficients Q'} := hQ'proj
      have hdeg' := equal_image_degree f hf.ne_zero Q' (he.symm.trans heQ')
      rw [hlen, ← hdeg', hdeg]
      exact hgD.trans_lt hp
    have hdir : (T.card : ℚ) ≤ ((p+1 : ℕ) : ℚ)*(Q.totalDegree : ℚ) := by
      have hcount := direct_count F hf.ne_zero he (hd.trans_lt hp)
      rw [hdeg] at hcount
      exact_mod_cast hcount
    have htar (hgi : g ≤ 80) : (T.card : ℚ) ≤ curveUnit g * H + g :=
      tariff T (Finset.filter_subset _ _) (rootImage I) g H hg hgi hroot hp'
        (fun _ hz => on_root (Finset.mem_filter.mp hz).2)
    have hfirst := interpolate g a h Q.totalDegree H T.card hg hH
      (Nat.cast_nonneg _) hu hdir htar
    have hgDq : (Q.totalDegree : ℚ)*g ≤ D := by exact_mod_cast hgD
    have hgcapq : (g : ℚ) ≤ D := by exact_mod_cast hgcap
    exact hfirst.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgDq ha) le_rfl)
      hgcapq)
  · have hmov := moving_graph_count p f hf (he ▸ hconst)
      (T.image M.label) (mark_graph F he)
    rw [translated_card] at hmov
    have hcard : (T.card : ℚ) ≤ (f.totalDegree : ℚ)^2 := by exact_mod_cast hmov
    have hd0 : (0 : ℚ) ≤ f.totalDegree := Nat.cast_nonneg _
    have har : (f.totalDegree : ℚ) ≤ a :=
      (le_min (hdq.trans hglobal) (hdq.trans hlocal)).trans hmin
    calc
      _ ≤ (f.totalDegree : ℚ)^2 := hcard
      _ ≤ a*D := by rw [pow_two]; exact mul_le_mul har hdq hd0 ha
      _ ≤ _ := by
        have hn := mul_nonneg hu.height hH
        linarith
theorem rated_curve_count {u del} {M : Model u del} {Γ}
    (F : Family M Γ) (tariff : CurveTariff F)
    {a h globalCap : ℚ} (hu : RateOK a h) (C : CutCover)
    (hglobal : (C.cost 0 : ℚ) ≤ globalCap)
    (hdegree : min globalCap (C.cost 0 : ℚ) ≤ a) (hp : C.cost 0 < p) :
    ((curveMarks F C).card : ℚ) ≤ a*(C.cost 0 : ℚ)+h*(C.cost 1 : ℚ)+C.cost 0 := by
  have hsum : ∑ I ∈ C.curves, seedLength I = C.cost 0 := rfl
  have hsumH : ∑ I ∈ C.curves, yLength I = C.cost 1 := rfl
  have hcount (I : Ideal Ambient) (hI : I ∈ C.curves) :
      ((Γ.filter (OnMark F I)).card : ℚ) ≤
        a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I := by
    have hn : seedLength I ≤ C.cost 0 := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hI
    have hq : (seedLength I : ℚ) ≤ (C.cost 0 : ℚ) := by exact_mod_cast hn
    exact rated_component F tariff hu hdegree (C.geometric I hI) (hq.trans hglobal) hq (hn.trans_lt hp)
  calc
    _ ≤ ∑ I ∈ C.curves, ((Γ.filter (OnMark F I)).card : ℚ) := union_card_le _ _
    _ ≤ ∑ I ∈ C.curves, (a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I) :=
      Finset.sum_le_sum hcount
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum, hsumH]

end Lower6960.FarShortRescueGeometry

end
end Merged_R6960RescueGeometryRates
end Z6969Source2534

-- Source: Research6969.FarRescueInvoice
section Z7000FarGeo0
set_option autoImplicit true
set_option Elab.async false


noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

namespace Lower6960.FarShortRescueGeometry
open Finset
open K1 (p)
open P1_7_4 (Mass dotQ weightedBill)
open scoped Classical BigOperators

def degreeRates : List (List ℕ) :=
  [[86967573, 85874933, 75835430, 86604738, 93487988, 99823668, 40261069, 39958295, 56030396, 55337786, 105041654, 170456376, 99016697, 115173257, 128387595, 115173257, 152037587], [94698021, 96459448, 82762883, 94698021, 93857839, 103936848, 41953415, 37166232, 50904493, 51504245, 93926109, 154330624, 115173257, 135587029, 150708626, 118956263, 170456376], [65799976, 68052075, 63949645, 61759589, 58375502, 58375502, 52610022, 42473728, 65656972, 80403986, 89721957, 76246004, 133679236, 116327109, 100964081, 128423899, 162169553], [60028961, 59864688, 61254222, 61345900, 58375502, 62805786, 58375502, 58350051, 57508443, 69859204, 70072466, 76812623, 202924226, 170456376, 202924226, 146945168, 192954028]]

def heightRates : List (List ℕ) :=
  [[4619416, 4685023, 5332577, 4641202, 4286928, 4006474, 10219394, 10299442, 7287906, 7377937, 3792150, 2251707, 4040914, 3436499, 3062967, 3436499, 2561374], [4225226, 4150052, 4871885, 4225226, 4268068, 3830932, 9798517, 11087849, 8042330, 7946926, 4264587, 2522822, 3436499, 2898804, 2583717, 3329564, 2251707], [6173540, 5967164, 6362441, 6589432, 6983321, 6983321, 7771028, 9676303, 6186645, 5013524, 4478965, 5303904, 2941101, 3403883, 3957803, 3061941, 2391030], [6790867, 6809988, 6648254, 6637583, 6983321, 6480998, 6983321, 6986626, 7095935, 5801563, 5784424, 5264333, 1855804, 2251707, 1855804, 2646990, 1977377]]

def degreeRate (rect : Fin 4) (i : ℕ) : ℕ := (degreeRates.getD rect.val []).getD i 0

def heightRate (rect : Fin 4) (i : ℕ) : ℕ := (heightRates.getD rect.val []).getD i 0

private theorem curveUnit_le_nat (g : ℕ) (hg : 0 < g) :
    curveUnit g ≤ (((2 * g - 1) * 393654 + 8 : ℕ) : ℚ) := by
  have h1 : (1 : ℚ) + 2 * density * endpointDegree ≤ (393654 : ℚ) := by
    norm_num [density, endpointDegree]
  have h2 : rho endpointDegree ≤ (8 : ℚ) := by
    norm_num [rho, endpointDegree]
  have hpos : (0 : ℚ) ≤ (2 * (g : ℚ) - 1) := by
    have : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
    linarith
  have hm : (2 * (g : ℚ) - 1) * (1 + 2 * density * endpointDegree) ≤ (2 * (g : ℚ) - 1) * 393654 :=
    mul_le_mul_of_nonneg_left h1 hpos
  have hcast : (((2 * g - 1) * 393654 + 8 : ℕ) : ℚ) = (2 * (g : ℚ) - 1) * 393654 + 8 := by
    have hge : 1 ≤ 2 * g := by omega
    push_cast [Nat.cast_sub hge]
    ring
  rw [hcast]
  unfold curveUnit
  linarith

def heightCheckNat (a r : ℕ) : Bool :=
  (List.range 80).all fun i =>
    let g := i + 1
    decide ((p + 1 - a * g) * ((2 * g - 1) * 393654 + 8) ≤ r * (p + 1))

theorem height_of_checkNat (a r : ℕ) (hc : heightCheckNat a r = true) (g : ℕ) (pos : 0 < g) (small : g ≤ 80) :
    max 0 (1 - (a : ℚ) * g / ((p + 1 : ℕ) : ℚ)) * curveUnit g ≤ (r : ℚ) := by
  have hp_pos : (0 : ℚ) < ((p + 1 : ℕ) : ℚ) := by positivity
  by_cases hle : p + 1 ≤ a * g
  · have hsub : 1 - (a : ℚ) * g / ((p + 1 : ℕ) : ℚ) ≤ 0 := by
      rw [sub_nonpos, one_le_div hp_pos]
      exact_mod_cast hle
    rw [max_eq_left hsub, zero_mul]
    exact Nat.cast_nonneg r
  · have hlt : a * g < p + 1 := by omega
    have hmem : g - 1 ∈ List.range 80 := List.mem_range.mpr (by omega)
    have hnat := of_decide_eq_true (List.all_eq_true.mp hc (g - 1) hmem)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ g)] at hnat
    have h1 : 1 - (a : ℚ) * g / ((p + 1 : ℕ) : ℚ) = ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hlt.le, sub_div, div_self hp_pos.ne']
      push_cast
      rfl
    have hnonneg : (0 : ℚ) ≤ ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by positivity
    rw [h1, max_eq_right hnonneg]
    calc
      ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) * curveUnit g
        ≤ ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) * (((2 * g - 1) * 393654 + 8 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (curveUnit_le_nat g pos) hnonneg
      _ = (((p + 1 - a * g) * ((2 * g - 1) * 393654 + 8) : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by
          push_cast; ring
      _ ≤ ((r * (p + 1) : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hnat) hp_pos.le
      _ = (r : ℚ) := by rw [Nat.cast_mul, mul_div_cancel_right₀ _ hp_pos.ne']


private theorem running_eq_table (v : ℕ → Mass) (T : List Mass)
    (h0 : ∀ k, T.getD 0 (fun _ => 0) k = 0)
    (hstep : ∀ i : ℕ, i + 1 < T.length → ∀ k,
      max (T.getD i (fun _ => 0) k) (v i k) = T.getD (i + 1) (fun _ => 0) k) :
    ∀ i < T.length, ∀ k, P1_7_4.running v i k = T.getD i (fun _ => 0) k := by
  intro i
  induction i with
  | zero => intro _ k; exact (h0 k).symm
  | succ i ih =>
    intro hi k
    change max (P1_7_4.running v i k) (v i k) = T.getD (i + 1) (fun _ => 0) k
    rw [ih (by omega) k]
    exact hstep i hi k

private theorem weightedBill_eq_of_tables (n : ℕ) (v hist : ℕ → Mass) (R H : List Mass)
    (hR : ∀ i ≤ n, ∀ k, P1_7_4.running v i k = R.getD i (fun _ => 0) k)
    (hH : ∀ i < n, ∀ k, hist i k = H.getD i (fun _ => 0) k) :
    weightedBill n v hist =
      ∑ i ∈ range n, dotQ (fun k => R.getD (i + 1) (fun _ => 0) k - R.getD i (fun _ => 0) k)
        (H.getD i (fun _ => 0)) := by
  unfold weightedBill
  refine sum_congr rfl fun i hi => ?_
  have hlt : i < n := mem_range.mp hi
  unfold dotQ
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [hR (i + 1) (by omega) k, hR i (by omega) k, hH i hlt k]

private def rescueHistTables : List (List Mass) := [
  [
    ![762, 29141, 59746, 114452],
    ![(865 : ℚ) / 2, 16813, 34456, 66052],
    ![(865 : ℚ) / 2, (33073 : ℚ) / 2, 33921, 64914],
    ![388, (33073 : ℚ) / 2, 33921, 64914],
    ![(905 : ℚ) / 3, (41425 : ℚ) / 3, (84574 : ℚ) / 3, (163172 : ℚ) / 3],
    ![(997 : ℚ) / 5, (63449 : ℚ) / 5, (128786 : ℚ) / 5, (250996 : ℚ) / 5],
    ![183, (62380 : ℚ) / 7, (127196 : ℚ) / 7, (245936 : ℚ) / 7],
    ![(1378 : ℚ) / 11, (62380 : ℚ) / 7, (127196 : ℚ) / 7, (245936 : ℚ) / 7],
    ![(1219 : ℚ) / 10, (62380 : ℚ) / 7, (127196 : ℚ) / 7, (245936 : ℚ) / 7],
    ![(1434 : ℚ) / 13, (62380 : ℚ) / 7, (127196 : ℚ) / 7, (245936 : ℚ) / 7],
    ![(1756 : ℚ) / 17, (62380 : ℚ) / 7, (127196 : ℚ) / 7, (245936 : ℚ) / 7],
    ![(1190 : ℚ) / 13, (62380 : ℚ) / 7, (127196 : ℚ) / 7, (245936 : ℚ) / 7],
    ![(527 : ℚ) / 6, (62380 : ℚ) / 7, (127196 : ℚ) / 7, (245936 : ℚ) / 7],
    ![(527 : ℚ) / 6, 4748, (265016 : ℚ) / 27, (500224 : ℚ) / 27],
    ![(527 : ℚ) / 6, (159884 : ℚ) / 35, (330132 : ℚ) / 35, (624448 : ℚ) / 35],
    ![(527 : ℚ) / 6, (193741 : ℚ) / 43, (399150 : ℚ) / 43, (758036 : ℚ) / 43],
    ![(527 : ℚ) / 6, (193741 : ℚ) / 43, (399150 : ℚ) / 43, (758036 : ℚ) / 43]
  ],
  [
    ![762, 33835, 96218, 1836042],
    ![(865 : ℚ) / 2, 19431, 55047, 1059318],
    ![(865 : ℚ) / 2, 19339, 55047, 1039974],
    ![388, 19339, 55047, 1039974],
    ![(905 : ℚ) / 3, 15251, 41708, 869154],
    ![(997 : ℚ) / 5, (64914 : ℚ) / 5, (166644 : ℚ) / 5, (3998592 : ℚ) / 5],
    ![183, 9691, 26168, 561210],
    ![(1378 : ℚ) / 11, 9691, 26168, 561210],
    ![(1219 : ℚ) / 10, 9691, 26168, 561210],
    ![(1434 : ℚ) / 13, 9691, 26168, 561210],
    ![(1756 : ℚ) / 17, 9691, 26168, 561210],
    ![(1190 : ℚ) / 13, 9691, 26168, 561210],
    ![(527 : ℚ) / 6, 9691, 26168, 561210],
    ![(527 : ℚ) / 6, (18236 : ℚ) / 3, (165472 : ℚ) / 9, (891748 : ℚ) / 3],
    ![(527 : ℚ) / 6, (40402 : ℚ) / 7, (606118 : ℚ) / 35, (10019568 : ℚ) / 35],
    ![(527 : ℚ) / 6, (238568 : ℚ) / 43, (704662 : ℚ) / 43, (12171432 : ℚ) / 43],
    ![(527 : ℚ) / 6, (238568 : ℚ) / 43, (704662 : ℚ) / 43, (12171432 : ℚ) / 43]
  ],
  [
    ![1062, 28949, 100604, 878390],
    ![(1217 : ℚ) / 2, 16592, 57647, (1007165 : ℚ) / 2],
    ![(1217 : ℚ) / 2, 16592, 57647, 501670],
    ![(1217 : ℚ) / 2, 16592, 57647, 501670],
    ![(1414 : ℚ) / 3, (38068 : ℚ) / 3, (133438 : ℚ) / 3, 375360],
    ![(1728 : ℚ) / 5, (46558 : ℚ) / 5, (163093 : ℚ) / 5, 275621],
    ![(2057 : ℚ) / 7, (55355 : ℚ) / 7, 27725, (1634550 : ℚ) / 7],
    ![(2718 : ℚ) / 11, (72899 : ℚ) / 11, (256159 : ℚ) / 11, (2135965 : ℚ) / 11],
    ![(383 : ℚ) / 2, (64701 : ℚ) / 10, (193901 : ℚ) / 10, (2135965 : ℚ) / 11],
    ![(2195 : ℚ) / 13, (81813 : ℚ) / 13, (229883 : ℚ) / 13, (2135965 : ℚ) / 11],
    ![(2195 : ℚ) / 13, (91275 : ℚ) / 17, (229883 : ℚ) / 13, 182250],
    ![(2195 : ℚ) / 13, (136611 : ℚ) / 26, (229883 : ℚ) / 13, (4040135 : ℚ) / 26],
    ![(2143 : ℚ) / 15, (29495 : ℚ) / 6, 14552, (4040135 : ℚ) / 26],
    ![(2143 : ℚ) / 15, (29495 : ℚ) / 6, 14552, (4040135 : ℚ) / 26],
    ![(2143 : ℚ) / 15, (29495 : ℚ) / 6, 14552, 147458],
    ![(5751 : ℚ) / 43, (208353 : ℚ) / 43, (596378 : ℚ) / 43, 147458],
    ![(5751 : ℚ) / 43, (208353 : ℚ) / 43, (596378 : ℚ) / 43, 147458]
  ],
  [
    ![1422, 22424, 134036, 945984],
    ![(1615 : ℚ) / 2, 12774, 76353, 540072],
    ![(1615 : ℚ) / 2, 12774, 76353, 540072],
    ![(1451 : ℚ) / 2, (24101 : ℚ) / 2, (144995 : ℚ) / 2, 529269],
    ![565, (27611 : ℚ) / 3, (165275 : ℚ) / 3, 397462],
    ![(1872 : ℚ) / 5, (32281 : ℚ) / 5, (194533 : ℚ) / 5, (1453218 : ℚ) / 5],
    ![343, (39577 : ℚ) / 7, 33883, (1724190 : ℚ) / 7],
    ![(2583 : ℚ) / 11, (48602 : ℚ) / 11, (297314 : ℚ) / 11, (2324712 : ℚ) / 11],
    ![(2269 : ℚ) / 10, (48602 : ℚ) / 11, (297314 : ℚ) / 11, (2324712 : ℚ) / 11],
    ![(2689 : ℚ) / 13, (54248 : ℚ) / 13, (334964 : ℚ) / 13, 208020],
    ![(3291 : ℚ) / 17, (65720 : ℚ) / 17, (405440 : ℚ) / 17, (3258372 : ℚ) / 17],
    ![(4455 : ℚ) / 26, (91961 : ℚ) / 26, (570407 : ℚ) / 26, 178773],
    ![(983 : ℚ) / 6, 3488, (108911 : ℚ) / 5, 178773],
    ![(983 : ℚ) / 6, 3488, (108911 : ℚ) / 5, 178773],
    ![(983 : ℚ) / 6, 3488, (108911 : ℚ) / 5, (5951088 : ℚ) / 35],
    ![(983 : ℚ) / 6, 3488, (108911 : ℚ) / 5, (6956430 : ℚ) / 43],
    ![(983 : ℚ) / 6, 3488, (108911 : ℚ) / 5, (6956430 : ℚ) / 43]
  ]
]

private def rescueHistTable (rect : Fin 4) : List Mass := rescueHistTables.getD rect.val []


private theorem rescueHist_zero (rect : Fin 4) (k : Fin 4) :
    history rect 0 k = (rescueHistTable rect).getD 0 (fun _ => 0) k := by
  fin_cases rect <;> fin_cases k <;> decide +kernel

private theorem rescueHist_step (rect : Fin 4) (i : Fin 16) (k : Fin 4) :
    let j : Fin 17 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min ((rescueHistTable rect).getD i.val (fun _ => 0) k)
        ((K1_14_2_2_4.pairCap (primeShape rect) (FarShortRescueSource.bank rect j).shape k : ℚ) /
          (FarShortRescueSource.reserve j + 1)) =
      (rescueHistTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel

private theorem history_eq_table (rect : Fin 4) {i : ℕ} (hi : i < 17) (k : Fin 4) :
    history rect i k = (rescueHistTable rect).getD i (fun _ => 0) k := by
  induction i with
  | zero => exact rescueHist_zero rect k
  | succ i ih =>
    simp only [history, dite_eq_left hi]
    rw [ih (by omega)]
    exact rescueHist_step rect ⟨i, by omega⟩ k

private def seedRunTables : List (List Mass) := [
  [
    ![0, 0, 0, 0],
    ![33026, 565, 150, 0],
    ![33026, 578, 154, 0],
    ![37874, 578, 154, 0],
    ![40793, 589, 158, 0],
    ![62749, 647, 175, 0],
    ![62749, 833, 224, 0],
    ![152444, 896, 241, 0],
    ![231672, 896, 241, 0],
    ![354094, 932, 251, 0],
    ![358837, 1142, 307, 0],
    ![764547, 1550, 415, 0],
    ![1229465, 1723, 456, 0],
    ![1229465, 2941, 785, 0],
    ![1229465, 3534, 943, 0],
    ![1229465, 3975, 1058, 0],
    ![1229465, 3975, 1058, 0],
    ![1229465, 4706, 1214, 0]
  ],
  [
    ![0, 0, 0, 0],
    ![27162, 565, 150, 0],
    ![27162, 578, 154, 0],
    ![31079, 578, 154, 0],
    ![33429, 589, 158, 0],
    ![51264, 647, 175, 0],
    ![51264, 833, 224, 0],
    ![124776, 896, 241, 0],
    ![191006, 896, 241, 0],
    ![289617, 932, 251, 0],
    ![293756, 1142, 307, 0],
    ![626816, 1550, 415, 0],
    ![1011877, 1723, 456, 0],
    ![1011877, 2941, 785, 0],
    ![1011877, 3534, 943, 0],
    ![1011877, 3975, 1058, 0],
    ![1011877, 3975, 1058, 0],
    ![1011877, 4706, 1214, 0]
  ],
  [
    ![0, 0, 0, 0],
    ![11849, 966, 251, 0],
    ![11849, 1019, 265, 0],
    ![11856, 1083, 282, 0],
    ![13248, 1122, 292, 0],
    ![16213, 1371, 357, 0],
    ![19230, 1632, 425, 0],
    ![25129, 2156, 562, 0],
    ![31126, 2156, 562, 0],
    ![43308, 2156, 562, 0],
    ![43308, 2482, 645, 0],
    ![47531, 4020, 1048, 0],
    ![72250, 4020, 1048, 0],
    ![72250, 4596, 1200, 0],
    ![72250, 5284, 1379, 0],
    ![107543, 5284, 1379, 0],
    ![107543, 5819, 1533, 0],
    ![916150, 5819, 1533, 0]
  ],
  [
    ![0, 0, 0, 0],
    ![13848, 565, 150, 0],
    ![13886, 578, 154, 0],
    ![13886, 578, 154, 0],
    ![15287, 589, 158, 0],
    ![18631, 647, 175, 0],
    ![22105, 833, 224, 0],
    ![29804, 896, 241, 0],
    ![29817, 896, 241, 0],
    ![34670, 932, 251, 0],
    ![41774, 1142, 307, 0],
    ![59591, 1550, 415, 0],
    ![69072, 1723, 456, 0],
    ![69072, 2941, 785, 0],
    ![76296, 3534, 943, 0],
    ![89185, 3975, 1058, 0],
    ![89185, 3975, 1058, 0],
    ![916150, 4706, 1214, 0]
  ]
]

private def seedRunTable (rect : Fin 4) : List Mass := seedRunTables.getD rect.val []


private theorem seedRun_zero (rect : Fin 4) (k : Fin 4) :
    (seedRunTable rect).getD 0 (fun _ => 0) k = 0 := by
  fin_cases rect <;> fin_cases k <;> decide +kernel

private theorem seedRun_step (rect : Fin 4) (i : Fin 17) (k : Fin 4) :
    max ((seedRunTable rect).getD i.val (fun _ => 0) k) (cutWeight rect 0 i.val k) =
      (seedRunTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel

private theorem seedRun_len (rect : Fin 4) : (seedRunTable rect).length = 18 := by
  fin_cases rect <;> decide

private def seedLimitVals : List ℚ := [(46123911402142621 : ℚ) / 197567370, (7422786634792693 : ℚ) / 32927895, (1836425311756907 : ℚ) / 7317310, (1805047496368 : ℚ) / 7293]
private def seedLimitVal (rect : Fin 4) : ℚ := seedLimitVals.getD rect.val 0

private theorem seedLimit_eq_val (rect : Fin 4) : seedLimit rect = seedLimitVal rect := by
  have hR : ∀ i ≤ 17, ∀ k, P1_7_4.running (cutWeight rect 0) i k = (seedRunTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    have hlen := seedRun_len rect
    exact running_eq_table (cutWeight rect 0) (seedRunTable rect) (seedRun_zero rect)
      (fun j hj => seedRun_step rect ⟨j, by omega⟩) i (by omega) k
  have hbill := weightedBill_eq_of_tables 17 (cutWeight rect 0) (history rect)
    (seedRunTable rect) (rescueHistTable rect) hR (fun i hi k => history_eq_table rect hi k)
  change weightedBill 17 (cutWeight rect 0) (history rect) = seedLimitVal rect
  rw [hbill]
  fin_cases rect <;> decide +kernel

private theorem checked_rates (rect : Fin 4) (i : Fin 17) :
    p + 1 ≤ 81 * degreeRate rect i.val ∧
    min (seedLimit rect) (dotQ (cutWeight rect 0 i.val) (history rect i.val)) ≤ (degreeRate rect i.val : ℚ) ∧
    heightCheckNat (degreeRate rect i.val) (heightRate rect i.val) = true := by
  have hhist : dotQ (cutWeight rect 0 i.val) (history rect i.val) =
      dotQ (cutWeight rect 0 i.val) ((rescueHistTable rect).getD i.val (fun _ => 0)) := by
    unfold dotQ
    refine sum_congr rfl fun k _ => ?_
    rw [history_eq_table rect i.isLt k]
  rw [seedLimit_eq_val rect, hhist]
  fin_cases rect <;> fin_cases i <;> decide +kernel

theorem rate_spec (rect : Fin 4) {i : ℕ} (hi : i < 17) :
    RateOK (degreeRate rect i) (heightRate rect i) ∧
      min (seedLimit rect) (dotQ (cutWeight rect 0 i) (history rect i)) ≤ degreeRate rect i := by
  obtain ⟨base, degree, height⟩ := checked_rates rect ⟨i, hi⟩
  have hbase : ((p + 1 : ℕ) : ℚ) / 81 ≤ (degreeRate rect i : ℚ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 81)]
    have hq : ((p + 1 : ℕ) : ℚ) ≤ ((81 * degreeRate rect i : ℕ) : ℚ) := by exact_mod_cast base
    push_cast at hq ⊢; linarith
  exact ⟨⟨hbase, Nat.cast_nonneg _, fun g hp hg => height_of_checkNat _ _ height g hp hg⟩, degree⟩

def lambda : ℚ := ((262144 : ℚ)/179273)*endpointDegree

def mu : ℚ := ((262144-endpointDegree : ℕ) : ℚ)/(179273-endpointDegree : ℕ)

def rankB (rect : Fin 4) : ℕ := initialCap rect 2+2

def rankJ (rect : Fin 4) : ℕ := initialCap rect 1+1

def tau : ℚ := 49/100

def pivot (rect : Fin 4) : ℚ := min (47843/5) (tau*rankB rect)

def rankWeight (rect : Fin 4) : Mass :=
  ![0,4*lambda*rankB rect*tau+mu-4*lambda*pivot rect,
    4*lambda*rankJ rect*(1-tau)+rankB rect,0]

def rankRound (rect : Fin 4) : ℚ :=
  rankWeight rect 1+2*rankWeight rect 2+2*lambda*pivot rect^2+1

def lossWeight (rect : Fin 4) (i : ℕ) : Mass :=
  fun k=>(degreeRate rect i : ℚ)*cutWeight rect 0 i k+(heightRate rect i : ℚ)*cutWeight rect 1 i k

def lossLimit (rect : Fin 4) : ℚ :=
  weightedBill 18 (beforeCuts (rankWeight rect) (lossWeight rect))
    (beforeCuts (initialMass rect) (history rect))+seedLimit rect+rankRound rect

def rescueFee (rect : Fin 4) : ℕ :=
  (lossLimit rect).ceil.toNat+(pointLimit rect).ceil.toNat+initialSeedLimit rect+initialCap rect 0

private def lossRunTables : List (List Mass) := [[![0, 0, 0, 0],
![0, (3106310814892744660148 : ℚ) / 200198640925, (52443254533112292 : ℚ) / 4481825, 0],
![2872191065898, 201697511561, 13045135950, 692912400],
![2872191065898, 201697511561, 13224739682, 721493542],
![2872191075820, 240338748878, 13224739682, 721493542],
![3532867077234, 240338748878, 13683548604, 733309916],
![5866277759012, 329487173308, 16360397900, 750212400],
![6137558403312, 329487173308, 22360501632, 897450176],
![6137558403312, 1593959216760, 22360501632, 2462873954],
![9257218119240, 2418019004729, 22360501632, 2462873954],
![19840027041224, 2632824116236, 22360501632, 2462873954],
![19857245114882, 2710672530881, 22360501632, 2462873954],
![80309281440738, 3062091469750, 43592286410, 2462873954],
![209570148318840, 3062091469750, 77728107456, 2462873954],
![209570148318840, 3062091469750, 77728107456, 3172117490],
![209570148318840, 3062091469750, 108608381351, 3240618557],
![209570148318840, 3062091469750, 135834075510, 3240619086],
![209570148318840, 3062091469750, 135834075510, 3240619086],
![209570148318840, 3062091674522, 184573630618, 3240619086]],
[![0, 0, 0, 0],
![0, (1184627047043036431396 : ℚ) / 40039728185, (60890586336102236 : ℚ) / 4481825, 0],
![2572187646402, 168269970477, 14204703150, 633783900],
![2572187646402, 168269970477, 14854754992, 639108008],
![2572187646402, 193291332713, 14854754992, 657704475],
![3165660144009, 197022214323, 14962287318, 667585708],
![4811528258496, 279524259785, 16425121825, 746911900],
![5234779349520, 279524284564, 23281853952, 858128768],
![5234779349520, 1260210017032, 23281853952, 2361442597],
![7098973309392, 2147541505462, 23281853952, 2361442597],
![14742806549181, 2376638475086, 23281853952, 2361442597],
![15129680994220, 2393275041846, 23281853952, 2439706282],
![58874387938944, 2818696833942, 38979335235, 2439706282],
![156163608821248, 2818697222046, 70374764544, 2439706282],
![156163608821248, 2818697222046, 90411006745, 2697651715],
![156163608821248, 2818697222046, 127858568347, 2733572172],
![156163608821248, 2818697222046, 159449726308, 2733572586],
![156163608821248, 2818697222046, 159449726308, 2733572586],
![156163608872400, 2865069073506, 206934040464, 2733572586]],
[![0, 0, 0, 0],
![0, (6261877062028469359796 : ℚ) / 200198640925, (2083916830120046 : ℚ) / 179273, 0],
![779663915624, 136713052276, 16515793976, 1549558540],
![803286693300, 139781468281, 18033799875, 1581298460],
![803286693300, 144690566031, 18033799890, 1794208362],
![818191035072, 156591053994, 18033799988, 1924114144],
![946442013926, 193253396615, 20840054214, 2493045597],
![1122560903460, 229558082094, 24809588350, 2967911425],
![1322037242838, 308705370044, 29566832364, 4367317736],
![1322037257728, 365744673738, 29566832364, 4367317736],
![2843472143376, 382305666884, 29742608316, 4367317736],
![2930725289700, 382305666884, 51860570970, 4367317736],
![4264574338167, 573571952555, 94028610936, 4693955320],
![5508773789000, 642519723604, 94028610936, 4693955320],
![6612309729504, 759868388520, 160415083200, 4693955320],
![7063149404262, 821349411950, 160415083311, 4693955320],
![10857980162983, 886535037794, 160415083311, 4693955320],
![10857980162983, 886535037794, 196873837167, 4693955553],
![148571635980950, 2953712050918, 196873837342, 4693955553]],
[![0, 0, 0, 0],
![0, (8843914625644934878388 : ℚ) / 200198640925, (1614235789653446 : ℚ) / 179273, 0],
![831281051928, 127956289181, (1614235789653446 : ℚ) / 179273, 1018630050],
![831281057568, 129165283032, 9219161952, 1048738152],
![831281057568, 129165283032, 9219161952, 1048738152],
![937794773300, 137601466421, 9692652200, 1048738152],
![1087593977762, 167875203345, 10215712850, 1222081175],
![1388321899530, 195579680528, 14068496064, 1451743552],
![1739823461608, 260435348876, 14068496064, 1682980361],
![1739823470667, 260435348876, 14068496064, 1682980361],
![1993817718810, 299613935326, 14434619193, 1781079685],
![2918298387896, 322133703730, 21446775628, 1781079841],
![4175688321406, 453311932884, 29080073390, 2400535960],
![5305601495856, 495966158405, 35026556088, 2400535960],
![12640961734444, 712405603042, 159295517410, 2400535960],
![13005139663296, 774189070056, 160740362568, 2400535960],
![18097797095810, 972133678090, 214693831108, 2400535960],
![18097797095810, 972133678090, 214693831108, 2400535960],
![176774832752200, 2719615594318, 234246189992, 2400535960]]]

private def lossRunTable (rect : Fin 4) : List Mass := lossRunTables.getD rect.val []

private def pointRunTables : List (List Mass) := [
  [
    ![0, 0, 0, 0],
    ![0, 0, 33026, 715],
    ![0, 0, 33026, 732],
    ![0, 0, 37874, 732],
    ![0, 0, 40793, 747],
    ![0, 0, 62749, 822],
    ![0, 0, 62749, 1057],
    ![0, 0, 152444, 1137],
    ![0, 0, 231672, 1137],
    ![0, 0, 354094, 1183],
    ![0, 0, 358837, 1449],
    ![0, 0, 764547, 1965],
    ![0, 0, 1229465, 2179],
    ![0, 0, 1229465, 3726],
    ![0, 0, 1229465, 4477],
    ![0, 0, 1229465, 5033],
    ![0, 0, 1229465, 5033],
    ![0, 0, 1229465, 5920]
  ],
  [
    ![0, 0, 0, 0],
    ![0, 0, 27162, 715],
    ![0, 0, 27162, 732],
    ![0, 0, 31079, 732],
    ![0, 0, 33429, 747],
    ![0, 0, 51264, 822],
    ![0, 0, 51264, 1057],
    ![0, 0, 124776, 1137],
    ![0, 0, 191006, 1137],
    ![0, 0, 289617, 1183],
    ![0, 0, 293756, 1449],
    ![0, 0, 626816, 1965],
    ![0, 0, 1011877, 2179],
    ![0, 0, 1011877, 3726],
    ![0, 0, 1011877, 4477],
    ![0, 0, 1011877, 5033],
    ![0, 0, 1011877, 5033],
    ![0, 0, 1011877, 5920]
  ],
  [
    ![0, 0, 0, 0],
    ![0, 0, 11849, 1217],
    ![0, 0, 11849, 1284],
    ![0, 0, 11856, 1365],
    ![0, 0, 13248, 1414],
    ![0, 0, 16213, 1728],
    ![0, 0, 19230, 2057],
    ![0, 0, 25129, 2718],
    ![0, 0, 31126, 2718],
    ![0, 0, 43308, 2718],
    ![0, 0, 43308, 3127],
    ![0, 0, 47531, 5068],
    ![0, 0, 72250, 5068],
    ![0, 0, 72250, 5796],
    ![0, 0, 72250, 6663],
    ![0, 0, 107543, 6663],
    ![0, 0, 107543, 7352],
    ![0, 0, 916150, 7352]
  ],
  [
    ![0, 0, 0, 0],
    ![0, 0, 13848, 715],
    ![0, 0, 13886, 732],
    ![0, 0, 13886, 732],
    ![0, 0, 15287, 747],
    ![0, 0, 18631, 822],
    ![0, 0, 22105, 1057],
    ![0, 0, 29804, 1137],
    ![0, 0, 29817, 1137],
    ![0, 0, 34670, 1183],
    ![0, 0, 41774, 1449],
    ![0, 0, 59591, 1965],
    ![0, 0, 69072, 2179],
    ![0, 0, 69072, 3726],
    ![0, 0, 76296, 4477],
    ![0, 0, 89185, 5033],
    ![0, 0, 89185, 5033],
    ![0, 0, 916150, 5920]
  ]
]

private def pointRunTable (rect : Fin 4) : List Mass := pointRunTables.getD rect.val []


private theorem lossRun_zero (rect : Fin 4) (k : Fin 4) :
    (lossRunTable rect).getD 0 (fun _ => 0) k = 0 := by
  fin_cases rect <;> fin_cases k <;> decide +kernel

private theorem lossRun_step (rect : Fin 4) (i : Fin 18) (k : Fin 4) :
    max ((lossRunTable rect).getD i.val (fun _ => 0) k)
      (beforeCuts (rankWeight rect) (lossWeight rect) i.val k) =
      (lossRunTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel

private theorem lossRun_len (rect : Fin 4) : (lossRunTable rect).length = 19 := by
  fin_cases rect <;> decide

private theorem pointRun_zero (rect : Fin 4) (k : Fin 4) :
    (pointRunTable rect).getD 0 (fun _ => 0) k = 0 := by
  fin_cases rect <;> fin_cases k <;> decide +kernel

private theorem pointRun_step (rect : Fin 4) (i : Fin 17) (k : Fin 4) :
    max ((pointRunTable rect).getD i.val (fun _ => 0) k) (cutWeight rect 2 i.val k) =
      (pointRunTable rect).getD (i.val + 1) (fun _ => 0) k := by
  fin_cases rect <;> fin_cases i <;> fin_cases k <;> decide +kernel

private theorem pointRun_len (rect : Fin 4) : (pointRunTable rect).length = 18 := by
  fin_cases rect <;> decide

private theorem lossLimit_eq_fast (rect : Fin 4) :
    lossLimit rect =
      (∑ i ∈ range 18,
        dotQ (fun k => (lossRunTable rect).getD (i + 1) (fun _ => 0) k - (lossRunTable rect).getD i (fun _ => 0) k)
          (((initialMass rect) :: rescueHistTable rect).getD i (fun _ => 0))) +
      seedLimitVal rect + rankRound rect := by
  unfold lossLimit
  have hR : ∀ i ≤ 18, ∀ k,
      P1_7_4.running (beforeCuts (rankWeight rect) (lossWeight rect)) i k =
        (lossRunTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    have hlen := lossRun_len rect
    exact running_eq_table _ (lossRunTable rect) (lossRun_zero rect)
      (fun j hj => lossRun_step rect ⟨j, by omega⟩) i (by omega) k
  have hH : ∀ i < 18, ∀ k,
      beforeCuts (initialMass rect) (history rect) i k =
        ((initialMass rect) :: rescueHistTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    cases i with
    | zero => rfl
    | succ j => exact history_eq_table rect (by omega) k
  rw [weightedBill_eq_of_tables 18 _ _ (lossRunTable rect) ((initialMass rect) :: rescueHistTable rect) hR hH,
      seedLimit_eq_val rect]

private theorem pointLimit_eq_fast (rect : Fin 4) :
    pointLimit rect =
      ∑ i ∈ range 17,
        dotQ (fun k => (pointRunTable rect).getD (i + 1) (fun _ => 0) k - (pointRunTable rect).getD i (fun _ => 0) k)
          (initialMass rect) := by
  unfold pointLimit weightedBill
  have hR : ∀ i ≤ 17, ∀ k,
      P1_7_4.running (cutWeight rect 2) i k = (pointRunTable rect).getD i (fun _ => 0) k := by
    intro i hi k
    have hlen := pointRun_len rect
    exact running_eq_table _ (pointRunTable rect) (pointRun_zero rect)
      (fun j hj => pointRun_step rect ⟨j, by omega⟩) i (by omega) k
  refine sum_congr rfl fun i hi => ?_
  have hlt : i < 17 := mem_range.mp hi
  unfold dotQ
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [hR (i + 1) (by omega) k, hR i (by omega) k]

theorem rescue_fee_bound (rect : Fin 4) : rescueFee rect ≤ 58445927366585691 := by
  unfold rescueFee
  rw [lossLimit_eq_fast rect, pointLimit_eq_fast rect]
  fin_cases rect <;> decide +kernel




theorem rank_guard (rect : Fin 4) :
    rankB rect < p ∧ 0≤rankWeight rect 1 ∧ 0≤rankWeight rect 2 := by
  fin_cases rect <;> decide +kernel


end Lower6960.FarShortRescueGeometry
end
end Z7000FarGeo0

-- Source: Research6969.FarMainInvoice
section Z7000FarGeo1
set_option autoImplicit true
set_option Elab.async false

section Merged_R6960RescueGeometryFee
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarShortRescueGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (Ambient ODE)
open K1_14_2_2 (mass mass_mono ODECaps)
open K1_14_3 (Surface Parent)
open P1_7_4 (ODEGuard Mass massQ dotQ dotQ_mono_mass massQ_mono dotQ_scale_add)
open P1_7_4_3 (mix)
open HighCore82268JointRank (fixed_fee_linear)
open Lower6960.FarShortRescueGeometry (persistentTotal persistentTop siteRatio density)
open scoped Classical BigOperators
def Initial.rankMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) : Finset K :=
  Γ.filter (fun γ=>∃ J∈ini.rankExit,OnMark F J γ)
theorem fixedFee_eq (B J : ℕ) :
    fixedFee B J = (mix B J (mu+2*lambda*(B-1 : ℕ))
      (min (mu+2*lambda*(B-1 : ℕ)) (lambda*(2*J-1 : ℕ)))).ceil.toNat+B^2 := by
  have he : 2*density*(endpointDegree : ℚ)=2*lambda := by unfold lambda density; ring
  have hl : density*(endpointDegree : ℚ)=lambda := rfl
  have hm : siteRatio endpointDegree=mu := rfl
  unfold fixedFee persistentTop persistentTotal
  rw [he,hl,hm]
theorem Initial.rank_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) (hi : M.overhead.toNat≤3533) :
    (ini.rankMarks.card : ℚ)≤dotQ (rankWeight rect) (massQ ini.rankExit)+rankRound rect := by
  let S := ini.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E,caps,roots⟩ := ini.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ initialCap rect k :=
    (mass_mono (subset_union_left : S⊆ini.rankExit∪ini.parents) k).trans (ini.fits k)
  have hBm : B≤mass S 2+2 := max_le (by omega) (by omega)
  have hJm : J≤mass S 1+1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B≤rankB rect := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ : J≤rankJ rect := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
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
  obtain ⟨small,cJ,cB⟩ := rank_guard rect
  have guard : ODEGuard B J := ⟨hB2,hJ1,hJB,hB.trans_lt small⟩
  have count : ini.rankMarks.card≤fixedFee B J :=
    fixed_count F hi guard E ocaps (filter_subset _ _)
      (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := fixed_fee_linear lambda mu tau (pivot rect) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hJB hB hJ
  have fee : (fixedFee B J : ℚ) ≤
      rankWeight rect 1 * J + rankWeight rect 2 * B + 2*lambda*pivot rect^2+1 := by
    rw [fixedFee_eq]
    exact lin
  have hJq : (J : ℚ)≤(mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ)≤(mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ (rankWeight rect) (massQ ini.rankExit) =
      rankWeight rect 1 * (mass S 1 : ℚ)+rankWeight rect 2 * (mass S 2 : ℚ) := by
    simp [dotQ,rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,rankRound]
  linarith only [hjfee,hbfee]
private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ)≤q) : a≤q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem CutBooks.curve_bin_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) (hiM : M.overhead.toNat≤3533) {i : ℕ} (hi : i<17) :
    ((curveMarks F (C.cover i)).card : ℚ)≤
      dotQ (lossWeight R.rect i) (massQ (R.lost i))+((C.cover i).cost 0 : ℚ) := by
  have global : ((C.cover i).cost 0 : ℚ)≤seedLimit R.rect :=
    (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
      (mem_range.mpr hi)).trans C.seed_bill
  have localCap : ((C.cover i).cost 0 : ℚ)≤ dotQ (cutWeight R.rect 0 i) (history R.rect i) :=
    (C.costQ hi 0).trans (dotQ_mono_mass (fun _=>Nat.cast_nonneg _)
      (fun k=>(massQ_mono sdiff_subset k).trans (R.live_history hi k)))
  have prime : (C.cover i).cost 0 < p := by exact_mod_cast global.trans_lt (seed_limit_small R.rect)
  obtain ⟨ok,degree⟩ := rate_spec R.rect hi
  have count := rated_curve_count F (curve_tariff F hiM) ok (C.cover i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  calc
    _ ≤ (degreeRate R.rect i : ℚ)*((C.cover i).cost 0 : ℚ) +
          (heightRate R.rect i : ℚ)*((C.cover i).cost 1 : ℚ)+((C.cover i).cost 0 : ℚ) := count
    _ ≤ (degreeRate R.rect i : ℚ)*dotQ (cutWeight R.rect 0 i) (massQ (R.lost i)) +
          (heightRate R.rect i : ℚ)*dotQ (cutWeight R.rect 1 i) (massQ (R.lost i)) +
          ((C.cover i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.costQ hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (C.costQ hi 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl
def CutBooks.lossMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G} (C : CutBooks R) :
    Finset K := R.initial.rankMarks ∪ (range 17).biUnion (fun i=>curveMarks F (C.cover i))
theorem CutBooks.loss_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) (hi : M.overhead.toNat≤3533) : C.lossMarks.card ≤ (lossLimit R.rect).ceil.toNat := by
  apply card_round
  have cum : (C.lossMarks.card : ℚ) ≤ (R.initial.rankMarks.card : ℚ) +
      ∑ i∈range 17,((curveMarks F (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ R.initial.rankMarks.card +
      ∑ i∈range 17,(curveMarks F (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have sum_cuts := sum_le_sum (fun _ mem=>C.curve_bin_count hi (mem_range.mp mem))
    (s:=range 17)
  rw [sum_add_distrib] at sum_cuts
  have both := add_le_add (R.initial.rank_count hi) sum_cuts
  have joint := R.joint_bill (rankWeight R.rect) (lossWeight R.rect)
  have seed := C.seed_bill
  have total := cum.trans both
  unfold lossLimit
  linarith only [total,joint,seed]
def CutBooks.paid {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G} (C : CutBooks R) :
    Finset K := ((C.lossMarks ∪ C.pointMarks) ∪ R.initial.seedMarks) ∪ R.initial.ordinateMarks
theorem CutBooks.paid_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) (hi : M.overhead.toNat≤3533) : C.paid.card≤rescueFee R.rect := by
  have h1 := card_union_le ((C.lossMarks∪C.pointMarks)∪R.initial.seedMarks) R.initial.ordinateMarks
  have h2 := card_union_le (C.lossMarks∪C.pointMarks) R.initial.seedMarks
  have h3 := card_union_le C.lossMarks C.pointMarks
  have rate := C.loss_count hi
  have points := card_round C.point_bill
  have seeds := R.initial.seed_count
  have ordinates := R.initial.ordinate_count
  unfold rescueFee CutBooks.paid
  omega
theorem exceptional_prefix {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 3477≤M.overhead.toNat) (hi : M.overhead.toNat≤3533)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (common : PrefixRows.Common
      (evaluated Crt (word M) FarShortHelperSource.helperBank.shape (FarShortHelperSource.helperCutoff M.overhead.toNat)) G) :
    ∃ (paid : Finset K) (S : Finset Surface),
      paid.card ≤ 58445927366585691 ∧
      (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0 → γ∈paid ∨ ∃ q∈S,OnSurface F q γ := by
  classical
  by_cases small : K1_14_2_2_2_1.jetDegree G ≤ 1 ∧ K1_14_2_2_2_1.seedDegree G ≤ 21
  · let T := Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ)=0)
    have sub : T ⊆ Γ := Finset.filter_subset _ _
    have words : RetainedShortening.Word 179273 134604 M.word F.scalar T := by
      refine ⟨F.distinct.mono sub,?_,?_⟩
      · intro γ hγ
        rcases (F.mark γ (sub hγ)).scalar_degree with zero|degree
        · simp [zero]
        · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at degree
          omega
      · intro γ hγ
        let mark := F.mark γ (sub hγ)
        exact ⟨mark.bad.support,mark.bad.agreement,mark.scalar_hits⟩
    have ng := (FarShortHelperSource.helper_common_caps Crt (word M) lo hi
      common.1 common.2.2.1 common.2.1 common.2.2.2).1
    have priced := Lower6960.ShortOde.jet_count (a:=179273) (d:=134604) (u:=21)
      (by decide) (by decide) (by decide) words M.label (label_injective M) small.1 ng small.2
      (fun _ hγ => (Finset.mem_filter.mp hγ).2)
    refine ⟨T,∅,priced.trans (by decide +kernel),?_,?_⟩
    · simp
    · intro γ hγ zero
      exact Or.inl (Finset.mem_filter.mpr ⟨hγ,zero⟩)
  obtain ⟨R,C,S,geom,cover⟩ := inventory F Crt lo hi noPole residues common small
  refine ⟨C.paid,S,(C.paid_count hi).trans (rescue_fee_bound R.rect),geom,?_⟩
  intro γ hγ zero
  rcases cover γ hγ zero with seed | ordinate | rank | point | ⟨i,hi,curve,mem,on⟩ | retained
  · exact Or.inl (mem_union_left _ (mem_union_right _ seed))
  · exact Or.inl (mem_union_right _ ordinate)
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hγ,rank⟩)))))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ point)))
  · have cuts : γ∈(range 17).biUnion (fun i=>curveMarks F (C.cover i)) :=
      mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks (F:=F) hγ mem on⟩
    exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ cuts))))
  · exact Or.inr retained
end Lower6960.FarShortRescueGeometry

end
end Merged_R6960RescueGeometryFee

end Z7000FarGeo1
