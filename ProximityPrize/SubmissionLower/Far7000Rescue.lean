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
import ProximityPrize.SubmissionLower.Far7000Banks
import ProximityPrize.SubmissionLower.Far7000Chart
import ProximityPrize.SubmissionLower.Far7000FactorPrice

import ProximityPrize.SubmissionLower.FarTerminal7000

-- Source: Research6969.FarRetained
section Z6969Source2533
set_option autoImplicit true
set_option Elab.async false

namespace Research7000.Far7000Retained
open Polynomial Finset
open K1 (I K p)
open K1_14 (Equation FX Seeds L atMark atX graphEval liftPoly seedEmbedding)
open KoalaRect (axisDegree axisDegree_le_iff)
open Lower6960
open Far7000Terminal (witness)
open RetainedCompression (MarkedFiber integral_project specialize incl)
open CurvatureSquares (zView Ordinate)
open RetainedShortening (Word)
open Research6969.Far7000FactorPrice (agreement wordDegree rate)
open scoped Polynomial Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

abbrev cap : ℕ := 55000000000000000
def axisCap (e : ℕ) : ℕ := (witness e).order 1-1

private theorem budget (i : Fin 57) :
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
    (f : Equation) (pos : 0<f.natDegree) (small : f.natDegree<57)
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
  have nsmall : n<57 := max_lt (by decide) small
  have counted := Research6969.Far7000FactorPrice.price wordS z lift_inj P pn n v (le_max_left _ _) nsmall ord seed marks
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
end Research7000.Far7000Retained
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

namespace Lower6960.Far7000RescueGeometry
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

private abbrev agreement : ℕ := 179332
private abbrev blockLength : ℕ := 262144
abbrev endpointDegree : ℕ := 165622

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
private theorem rho_at_endpoint {d : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 165622) :
    rho d ≤ density * d := by
  have hdA : d < agreement := hh.trans_lt (by decide)
  have hdN : d ≤ blockLength := hh.trans (by decide)
  have hrho : rho d ≤ 17 := by
    unfold rho
    have hp : (0 : ℚ) < ((agreement - d : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hdA
    apply (div_le_iff₀ hp).mpr
    rw [Nat.cast_sub hdN, Nat.cast_sub hdA.le]
    change (262144 : ℚ) - d ≤ 17 * ((179332 : ℚ) - d)
    have hQ : (d : ℚ) ≤ 165622 := by exact_mod_cast hh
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
    (hg : 0 < g) (hl : 131071 ≤ d) (hh : d ≤ 165622) :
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
    (hi : M.overhead.toNat≤34551) {T : Finset K} (hT : T⊆Γ) :
    FixedWord M.word T F.scalar endpointDegree where
  distinct := F.distinct.mono hT
  degree := by
    intro γ hγ
    rcases (F.mark γ (hT hγ)).scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar γ).natDegree : ℤ)≤131071+M.overhead at bound
      change (F.scalar γ).natDegree≤165622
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
    (hi : M.overhead.toNat≤34551) : CurveTariff F := by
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
private theorem caps_weighted {d m B J : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 165622)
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
    (hl : 131071 ≤ d) (hh : d ≤ 165622) (hJ : 0 < J)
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
    (hi : M.overhead.toNat≤34551) {B J : ℕ} (guard : ODEGuard B J)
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


end Lower6960.Far7000RescueGeometry

end
end Merged_R6960RescueGeometryTariffs

section Merged_R6960RescueGeometryRates

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Far7000RescueGeometry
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

end Lower6960.Far7000RescueGeometry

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

namespace Lower6960.Far7000RescueGeometry
open Finset
open K1 (p)
open P1_7_4 (Mass dotQ weightedBill)
open scoped Classical BigOperators

def degreeRates : List (List ℕ) :=
  [[181153899, 180511509, 153310125, 142213028, 142989454, 119252578, 115173269, 98193906, 129133659, 153742603, 108677618, 129558374, 175505105, 196917041, 241751626, 176499677, 213481123], [174939577, 170890088, 148070428, 137140450, 138162685, 115173269, 115173269, 98193906, 129133659, 154269120, 109049802, 130002067, 168284279, 188803997, 234361357, 171104139, 194228481], [178424634, 177791923, 151257471, 138566524, 140835175, 115173269, 129133659, 199192493, 120644636, 149527165, 105697807, 126006038, 154504709, 185542386, 250951732, 183216553, 144236689], [129676896, 120914944, 113262099, 88884495, 82744858, 83193483, 85125689, 81002761, 77373871, 82992303, 194787628, 170544579, 121498220, 250671102, 279493502, 204053641, 225095992]]

def heightRates : List (List ℕ) :=
  [[2609222, 2618857, 3124254, 3384928, 3363755, 4085167, 4227003, 5013645, 3741606, 3115311, 4507471, 3730024, 2693947, 2372797, 1885634, 2679029, 2174738], [2702429, 2763166, 3232611, 3523259, 3495382, 4227003, 4227003, 5013645, 3741606, 3104423, 4491401, 3717924, 2814590, 2494481, 1961210, 2759955, 2413121], [2650158, 2659648, 3166703, 3484369, 3422503, 4227003, 3741606, 2338668, 4036766, 3202486, 4636133, 3850352, 3099551, 2543401, 1792635, 2578285, 3329742], [3726792, 4027367, 4309523, 5561795, 5993905, 5960770, 5818064, 6122570, 6427085, 5975629, 2404735, 2768348, 4007087, 1794420, 1611022, 2271147, 2055961]]

def degreeRate (rect : Fin 4) (i : ℕ) : ℕ := (degreeRates.getD rect.val []).getD i 0

def heightRate (rect : Fin 4) (i : ℕ) : ℕ := (heightRates.getD rect.val []).getD i 0

private theorem curveUnit_le_nat (g : ℕ) (hg : 0 < g) :
    curveUnit g ≤ (((2 * g - 1) * 484207 + 8 : ℕ) : ℚ) := by
  have h1 : (1 : ℚ) + 2 * density * endpointDegree ≤ (484207 : ℚ) := by
    norm_num [density, endpointDegree]
  have h2 : rho endpointDegree ≤ (8 : ℚ) := by
    norm_num [rho, endpointDegree]
  have hpos : (0 : ℚ) ≤ (2 * (g : ℚ) - 1) := by
    have : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
    linarith
  have hm : (2 * (g : ℚ) - 1) * (1 + 2 * density * endpointDegree) ≤ (2 * (g : ℚ) - 1) * 484207 :=
    mul_le_mul_of_nonneg_left h1 hpos
  have hcast : (((2 * g - 1) * 484207 + 8 : ℕ) : ℚ) = (2 * (g : ℚ) - 1) * 484207 + 8 := by
    have hge : 1 ≤ 2 * g := by omega
    push_cast [Nat.cast_sub hge]
    ring
  rw [hcast]
  unfold curveUnit
  linarith

def heightCheckNat (a r : ℕ) : Bool :=
  (List.range 80).all fun i =>
    let g := i + 1
    decide ((p + 1 - a * g) * ((2 * g - 1) * 484207 + 8) ≤ r * (p + 1))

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
        ≤ ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) * (((2 * g - 1) * 484207 + 8 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (curveUnit_le_nat g pos) hnonneg
      _ = (((p + 1 - a * g) * ((2 * g - 1) * 484207 + 8) : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by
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
    ![1257, 67708, 68699, 67442],
    ![(1327 : ℚ) / 2, (72697 : ℚ) / 2, (73743 : ℚ) / 2, 36208],
    ![(1327 : ℚ) / 2, (71823 : ℚ) / 2, 36441, (71541 : ℚ) / 2],
    ![442, (85849 : ℚ) / 3, (86894 : ℚ) / 3, (85568 : ℚ) / 3],
    ![348, 23134, (93637 : ℚ) / 4, (92245 : ℚ) / 4],
    ![(1696 : ℚ) / 5, (99629 : ℚ) / 5, (100969 : ℚ) / 5, (99273 : ℚ) / 5],
    ![(1817 : ℚ) / 7, 17059, (120850 : ℚ) / 7, (119033 : ℚ) / 7],
    ![(2285 : ℚ) / 13, 17059, 17210, (119033 : ℚ) / 7],
    ![(2285 : ℚ) / 13, (181825 : ℚ) / 13, (183940 : ℚ) / 13, (181262 : ℚ) / 13],
    ![140, (181825 : ℚ) / 13, (183940 : ℚ) / 13, (181262 : ℚ) / 13],
    ![140, (181825 : ℚ) / 13, (183940 : ℚ) / 13, (181262 : ℚ) / 13],
    ![140, (181825 : ℚ) / 13, (183940 : ℚ) / 13, (181262 : ℚ) / 13],
    ![140, (86508 : ℚ) / 7, (349397 : ℚ) / 28, (24653 : ℚ) / 2],
    ![(5949 : ℚ) / 47, (86508 : ℚ) / 7, (349397 : ℚ) / 28, (24653 : ℚ) / 2],
    ![(5949 : ℚ) / 47, (650236 : ℚ) / 61, (657505 : ℚ) / 61, (648302 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (650236 : ℚ) / 61, (657505 : ℚ) / 61, (648302 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (650236 : ℚ) / 61, (657505 : ℚ) / 61, (648302 : ℚ) / 61]
  ],
  [
    ![1257, 65545, 71491, 383694],
    ![(1327 : ℚ) / 2, 35167, 38305, 205944],
    ![(1327 : ℚ) / 2, 34780, 37957, 203604],
    ![442, 27597, 29687, 162210],
    ![348, (89315 : ℚ) / 4, (95921 : ℚ) / 4, (262707 : ℚ) / 2],
    ![(1696 : ℚ) / 5, (96336 : ℚ) / 5, (104376 : ℚ) / 5, 113040],
    ![(1817 : ℚ) / 7, 16469, (123905 : ℚ) / 7, (678018 : ℚ) / 7],
    ![(2285 : ℚ) / 13, (212988 : ℚ) / 13, (223818 : ℚ) / 13, (678018 : ℚ) / 7],
    ![(2285 : ℚ) / 13, (175356 : ℚ) / 13, (188046 : ℚ) / 13, (1031868 : ℚ) / 13],
    ![140, (175356 : ℚ) / 13, (188046 : ℚ) / 13, (1031868 : ℚ) / 13],
    ![140, (175356 : ℚ) / 13, (188046 : ℚ) / 13, (1031868 : ℚ) / 13],
    ![140, (175356 : ℚ) / 13, (188046 : ℚ) / 13, (1031868 : ℚ) / 13],
    ![140, (47575 : ℚ) / 4, (353215 : ℚ) / 28, (983055 : ℚ) / 14],
    ![(5949 : ℚ) / 47, (47575 : ℚ) / 4, (353215 : ℚ) / 28, (983055 : ℚ) / 14],
    ![(5949 : ℚ) / 47, (626785 : ℚ) / 61, (670399 : ℚ) / 61, (3691086 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (626785 : ℚ) / 61, (670399 : ℚ) / 61, (3691086 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (626785 : ℚ) / 61, (670399 : ℚ) / 61, (3691086 : ℚ) / 61]
  ],
  [
    ![1257, 69265, 153500, 3965675],
    ![(1327 : ℚ) / 2, (73877 : ℚ) / 2, (162787 : ℚ) / 2, 2124660],
    ![(1327 : ℚ) / 2, (73651 : ℚ) / 2, (162787 : ℚ) / 2, (4222885 : ℚ) / 2],
    ![442, (82856 : ℚ) / 3, 57227, 1670845],
    ![348, (89107 : ℚ) / 4, 45673, 1367905],
    ![(1696 : ℚ) / 5, (99318 : ℚ) / 5, (213218 : ℚ) / 5, 1173986],
    ![(1809 : ℚ) / 7, (119932 : ℚ) / 7, (241397 : ℚ) / 7, (7448720 : ℚ) / 7],
    ![(2285 : ℚ) / 13, (194530 : ℚ) / 13, (347955 : ℚ) / 13, (13067050 : ℚ) / 13],
    ![(2285 : ℚ) / 13, 13367, (347955 : ℚ) / 13, (10702860 : ℚ) / 13],
    ![140, 13367, (347955 : ℚ) / 13, (10702860 : ℚ) / 13],
    ![140, 13367, (347955 : ℚ) / 13, (10702860 : ℚ) / 13],
    ![140, 13367, (347955 : ℚ) / 13, (10702860 : ℚ) / 13],
    ![140, (334717 : ℚ) / 28, (309521 : ℚ) / 14, (22020695 : ℚ) / 28],
    ![(5949 : ℚ) / 47, (334717 : ℚ) / 28, (1010638 : ℚ) / 47, (22020695 : ℚ) / 28],
    ![(5949 : ℚ) / 47, (615198 : ℚ) / 61, (1233063 : ℚ) / 61, (38318680 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (615198 : ℚ) / 61, (1233063 : ℚ) / 61, (38318680 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (615198 : ℚ) / 61, (1233063 : ℚ) / 61, (38318680 : ℚ) / 61]
  ],
  [
    ![2059, 39447, 242043, 1908738],
    ![(2219 : ℚ) / 2, (40041 : ℚ) / 2, (243471 : ℚ) / 2, 931905],
    ![(2219 : ℚ) / 2, (40041 : ℚ) / 2, (243471 : ℚ) / 2, 931905],
    ![(2539 : ℚ) / 3, (45529 : ℚ) / 3, (276427 : ℚ) / 3, 703118],
    ![(3199 : ℚ) / 4, (56013 : ℚ) / 4, (335385 : ℚ) / 4, (1265823 : ℚ) / 2],
    ![(3916 : ℚ) / 5, (66308 : ℚ) / 5, (394424 : ℚ) / 5, (2920944 : ℚ) / 5],
    ![597, (73305 : ℚ) / 7, (438567 : ℚ) / 7, (3314610 : ℚ) / 7],
    ![(5273 : ℚ) / 13, (97824 : ℚ) / 13, (591090 : ℚ) / 13, 353880],
    ![(5273 : ℚ) / 13, (97824 : ℚ) / 13, (591090 : ℚ) / 13, 353880],
    ![(1609 : ℚ) / 5, (100457 : ℚ) / 15, (617321 : ℚ) / 15, (1687114 : ℚ) / 5],
    ![(878 : ℚ) / 3, (122510 : ℚ) / 21, (758978 : ℚ) / 21, 289900],
    ![(878 : ℚ) / 3, (122510 : ℚ) / 21, (758978 : ℚ) / 21, 289900],
    ![(878 : ℚ) / 3, (122510 : ℚ) / 21, (758978 : ℚ) / 21, 289900],
    ![(13731 : ℚ) / 47, (263410 : ℚ) / 47, (1599730 : ℚ) / 47, 269256],
    ![(13731 : ℚ) / 47, (263410 : ℚ) / 47, (1599730 : ℚ) / 47, 269256],
    ![(13731 : ℚ) / 47, (263410 : ℚ) / 47, (1599730 : ℚ) / 47, 269256],
    ![(13731 : ℚ) / 47, (263410 : ℚ) / 47, (1599730 : ℚ) / 47, 269256]
  ]
]

private def rescueHistTable (rect : Fin 4) : List Mass := rescueHistTables.getD rect.val []


private theorem rescueHist_zero (rect : Fin 4) (k : Fin 4) :
    history rect 0 k = (rescueHistTable rect).getD 0 (fun _ => 0) k := by
  fin_cases rect <;> fin_cases k <;> decide +kernel

private theorem rescueHist_step (rect : Fin 4) (i : Fin 16) (k : Fin 4) :
    let j : Fin 17 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min ((rescueHistTable rect).getD i.val (fun _ => 0) k)
        ((K1_14_2_2_4.pairCap (primeShape rect) (Far7000RescueSource.bank rect j).shape k : ℚ) /
          (Far7000RescueSource.reserve j + 1)) =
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
    ![72416, 1046, 281, 0],
    ![72416, 1059, 282, 0],
    ![85568, 1059, 282, 0],
    ![92245, 1101, 291, 0],
    ![99273, 1340, 356, 0],
    ![119033, 1437, 380, 0],
    ![221445, 1805, 480, 0],
    ![221445, 2115, 563, 0],
    ![433376, 2115, 563, 0],
    ![456697, 2688, 750, 0],
    ![456697, 3805, 1061, 0],
    ![456697, 3805, 1061, 0],
    ![727396, 4699, 1250, 0],
    ![727396, 7269, 1934, 0],
    ![727396, 7270, 1934, 0],
    ![727396, 9955, 2649, 0],
    ![727396, 9955, 2649, 0]
  ],
  [
    ![0, 0, 0, 0],
    ![68648, 1046, 281, 0],
    ![68648, 1059, 282, 0],
    ![81105, 1059, 282, 0],
    ![87569, 1101, 291, 0],
    ![94200, 1340, 356, 0],
    ![113003, 1437, 380, 0],
    ![210108, 1805, 480, 0],
    ![210108, 2115, 563, 0],
    ![411413, 2115, 563, 0],
    ![431372, 2688, 750, 0],
    ![431372, 3805, 1061, 0],
    ![431372, 3805, 1061, 0],
    ![690193, 4699, 1250, 0],
    ![690193, 7269, 1934, 0],
    ![690193, 7270, 1934, 0],
    ![690193, 9955, 2649, 0],
    ![690193, 9955, 2649, 0]
  ],
  [
    ![0, 0, 0, 0],
    ![49992, 1046, 281, 0],
    ![49992, 1059, 282, 0],
    ![58971, 1059, 282, 0],
    ![64372, 1101, 291, 0],
    ![69058, 1340, 356, 0],
    ![87632, 1429, 380, 0],
    ![153730, 1805, 480, 0],
    ![153730, 2115, 563, 0],
    ![301875, 2115, 563, 0],
    ![305290, 2688, 750, 0],
    ![305290, 3805, 1061, 0],
    ![305290, 3805, 1061, 0],
    ![504973, 4699, 1250, 0],
    ![504973, 7269, 1934, 0],
    ![504973, 7270, 1934, 0],
    ![504973, 9955, 2649, 0],
    ![598000, 9955, 2649, 0]
  ],
  [
    ![0, 0, 0, 0],
    ![23895, 770, 207, 0],
    ![24427, 825, 222, 0],
    ![27043, 880, 237, 0],
    ![32457, 1085, 302, 0],
    ![37448, 1326, 370, 0],
    ![42495, 1414, 395, 0],
    ![58980, 1787, 498, 0],
    ![61982, 2094, 584, 0],
    ![64889, 2094, 584, 0],
    ![78050, 2156, 584, 0],
    ![78050, 3061, 809, 0],
    ![106483, 3311, 924, 0],
    ![162244, 4652, 1297, 0],
    ![215608, 7196, 2007, 0],
    ![215608, 7197, 2007, 0],
    ![215608, 9855, 2749, 0],
    ![598000, 9855, 2749, 0]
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

private def seedLimitVals : List ℚ := [(1799565219642 : ℚ) / 3965, (48577991744571 : ℚ) / 111020, (2326466207814289 : ℚ) / 5217940, (20409541640727 : ℚ) / 42770]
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

def lambda : ℚ := ((262144 : ℚ)/179332)*endpointDegree

def mu : ℚ := ((262144-endpointDegree : ℕ) : ℚ)/(179332-endpointDegree : ℕ)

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
![0, (11951959243897658771 : ℚ) / 512217025, (37481367132713653 : ℚ) / 1120825, 0],
![13118440749984, 378436398706, 50904245619, 733191382],
![13118440749984, 378517336668, 50904245619, 738517674],
![13118440776000, 427545246897, 50904245619, 877915374],
![13118440776000, 468819227188, 50904245619, 985014048],
![14194992066942, 525535918475, 50904245624, 1197496780],
![14194992117074, 657635638097, 50904245624, 1552363460],
![25504544553705, 1143936429880, 55283169120, 2028961440],
![25504544553705, 1143936429880, 55283169120, 2822682135],
![55963428602784, 1836013249455, 56689676301, 2822682135],
![70213785562291, 1836013304631, 115306952250, 2822682135],
![70213785562291, 1836013304631, 115306952698, 4782426731],
![70213785562291, 1836013304631, 115306952860, 4782426731],
![127661711356580, 2784264760407, 219381381250, 4782426731],
![127661711514382, 2969679011723, 380837557294, 4782426731],
![127661711514382, 2969679011723, 467547644684, 4782426731],
![127661711514382, 2969679011723, 467547644684, 7096747821],
![127661711554000, 2969679011723, 467547644684, 7096747821]],
[![0, 0, 0, 0],
![0, (12630577672844959123 : ℚ) / 512217025, (36284010523275357 : ℚ) / 1120825, 0],
![12009252081896, 368503143534, 49158021137, 759382549],
![12009252081896, 368503153280, 49158021137, 779212812],
![12009252081896, 416914512415, 49158021137, 908363691],
![12009252081896, 459519902821, 49158021137, 1025268369],
![13014924927000, 514402982300, 49185915860, 1244355992],
![13014924927000, 643168007562, 49185915860, 1606261140],
![24198825203052, 1096014896869, 55283169120, 2028961440],
![24198825203052, 1096014896869, 55283169120, 2822682135],
![53127266050167, 1753836356877, 56689676301, 2822682135],
![66547378832640, 1753836552916, 115701840000, 2822682135],
![66547378832640, 1753836552916, 115701840000, 4765376461],
![66547378832640, 1753836552916, 115701840000, 4765376461],
![116148631375847, 2733378142891, 210355348750, 4765376461],
![116148631678457, 2906973570254, 365146930198, 4824326254],
![116148631678457, 2906973570254, 453254864438, 4824326254],
![116148631678457, 2906973570254, 453254864438, 7311120795],
![116148631678457, 2906973570254, 453254864438, 7311120795]],
[![0, 0, 0, 0],
![0, (32563535674112564627 : ℚ) / 512217025, (38343361908543022 : ℚ) / 1120825, 0],
![8919804302928, 319118865900, 50137322154, 744694398],
![8919804302928, 320415618745, 50137322286, 750020736],
![8919804322341, 344807699808, 50137322286, 889843543],
![8919804322341, 376857544192, 50137322286, 1013951379],
![9725795515150, 425070346674, 50137322300, 1218411068],
![10092863909008, 535003328297, 50137322300, 1606261140],
![19851717398070, 808283344875, 61984156320, 1795970880],
![25081521948588, 808283344875, 112145373559, 1795970880],
![36419599492500, 1418989476646, 112145373559, 1795970880],
![45649148202850, 1418989476646, 112145373750, 2401864500],
![45649148202850, 1418989476646, 112145373750, 4918937113],
![45649148202850, 1418989476646, 112145373820, 4918937113],
![78020706417857, 2291207194714, 193130886250, 4918937113],
![83643991947888, 2495293121842, 358838974524, 4918937534],
![83643991947888, 2495293121842, 485340649688, 4918937534],
![83643991947888, 2495293121842, 485340649688, 6829876965],
![86253540022000, 2495293121842, 485340649688, 6829876965]],
[![0, 0, 0, 0],
![0, (10816927160200794807 : ℚ) / 102443405, (21837278675875541 : ℚ) / 1120825, 0],
![3098629429920, 188902904760, 26843117472, 771445944],
![3098629429920, 198131322509, 26843117568, 894075474],
![3098629429920, 216213077609, 26843117568, 1021356951],
![3098629429920, 276958857390, 26843117568, 1679662090],
![3098629442384, 334179436148, 30615597460, 2217744850],
![3535307060085, 370938506112, 32861425785, 2354504150],
![5020713137220, 495269020963, 42392593122, 2897395872],
![5020713137220, 549108915274, 47305612424, 3575580880],
![5020713137220, 549108915274, 47305612424, 3575580880],
![6477549249150, 645329248718, 47305612710, 3575580880],
![12023850701184, 744684411388, 157583191052, 3575580880],
![18160098405657, 859455101153, 157583191052, 3575580880],
![19712357205680, 1215335542668, 157583191340, 5197191839],
![54046694960016, 2190720557352, 503096901714, 5197191839],
![54046694960016, 2254002543290, 560943458514, 5197191839],
![54046694960016, 2440492935312, 560943459109, 6243383103],
![134607403216000, 2440492935312, 560943459109, 6243383103]]]

private def lossRunTable (rect : Fin 4) : List Mass := lossRunTables.getD rect.val []

private def pointRunTables : List (List Mass) := [
  [
    ![0, 0, 0, 0],
    ![0, 0, 72416, 1327],
    ![0, 0, 72416, 1341],
    ![0, 0, 85568, 1341],
    ![0, 0, 92245, 1392],
    ![0, 0, 99273, 1696],
    ![0, 0, 119033, 1817],
    ![0, 0, 221445, 2285],
    ![0, 0, 221445, 2678],
    ![0, 0, 433376, 2678],
    ![0, 0, 456697, 3438],
    ![0, 0, 456697, 4866],
    ![0, 0, 456697, 4866],
    ![0, 0, 727396, 5949],
    ![0, 0, 727396, 9203],
    ![0, 0, 727396, 9204],
    ![0, 0, 727396, 12604],
    ![0, 0, 727396, 12604]
  ],
  [
    ![0, 0, 0, 0],
    ![0, 0, 68648, 1327],
    ![0, 0, 68648, 1341],
    ![0, 0, 81105, 1341],
    ![0, 0, 87569, 1392],
    ![0, 0, 94200, 1696],
    ![0, 0, 113003, 1817],
    ![0, 0, 210108, 2285],
    ![0, 0, 210108, 2678],
    ![0, 0, 411413, 2678],
    ![0, 0, 431372, 3438],
    ![0, 0, 431372, 4866],
    ![0, 0, 431372, 4866],
    ![0, 0, 690193, 5949],
    ![0, 0, 690193, 9203],
    ![0, 0, 690193, 9204],
    ![0, 0, 690193, 12604],
    ![0, 0, 690193, 12604]
  ],
  [
    ![0, 0, 0, 0],
    ![0, 0, 49992, 1327],
    ![0, 0, 49992, 1341],
    ![0, 0, 58971, 1341],
    ![0, 0, 64372, 1392],
    ![0, 0, 69058, 1696],
    ![0, 0, 87632, 1809],
    ![0, 0, 153730, 2285],
    ![0, 0, 153730, 2678],
    ![0, 0, 301875, 2678],
    ![0, 0, 305290, 3438],
    ![0, 0, 305290, 4866],
    ![0, 0, 305290, 4866],
    ![0, 0, 504973, 5949],
    ![0, 0, 504973, 9203],
    ![0, 0, 504973, 9204],
    ![0, 0, 504973, 12604],
    ![0, 0, 598000, 12604]
  ],
  [
    ![0, 0, 0, 0],
    ![0, 0, 23895, 977],
    ![0, 0, 24427, 1047],
    ![0, 0, 27043, 1117],
    ![0, 0, 32457, 1387],
    ![0, 0, 37448, 1696],
    ![0, 0, 42495, 1809],
    ![0, 0, 58980, 2285],
    ![0, 0, 61982, 2678],
    ![0, 0, 64889, 2678],
    ![0, 0, 78050, 2726],
    ![0, 0, 78050, 3870],
    ![0, 0, 106483, 4235],
    ![0, 0, 162244, 5949],
    ![0, 0, 215608, 9203],
    ![0, 0, 215608, 9204],
    ![0, 0, 215608, 12604],
    ![0, 0, 598000, 12604]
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

theorem rescue_fee_bound (rect : Fin 4) : rescueFee rect ≤ 108693551442848456 := by
  unfold rescueFee
  rw [lossLimit_eq_fast rect, pointLimit_eq_fast rect]
  fin_cases rect <;> decide +kernel




theorem rank_guard (rect : Fin 4) :
    rankB rect < p ∧ 0≤rankWeight rect 1 ∧ 0≤rankWeight rect 2 := by
  fin_cases rect <;> decide +kernel


end Lower6960.Far7000RescueGeometry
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
namespace Lower6960.Far7000RescueGeometry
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
open Lower6960.Far7000RescueGeometry (persistentTotal persistentTop siteRatio density)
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
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) (hi : M.overhead.toNat≤34551) :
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
    (C : CutBooks R) (hiM : M.overhead.toNat≤34551) {i : ℕ} (hi : i<17) :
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
    (C : CutBooks R) (hi : M.overhead.toNat≤34551) : C.lossMarks.card ≤ (lossLimit R.rect).ceil.toNat := by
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
    (C : CutBooks R) (hi : M.overhead.toNat≤34551) : C.paid.card≤rescueFee R.rect := by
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
    (lo : 3401≤M.overhead.toNat) (hi : M.overhead.toNat≤34551)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (common : PrefixRows.Common
      (evaluated Crt (word M) Far7000HelperSource.helperBank.shape (Far7000HelperSource.helperCutoff M.overhead.toNat)) G) :
    ∃ (paid : Finset K) (S : Finset Surface),
      paid.card ≤ 108693551442848456 ∧
      (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0 → γ∈paid ∨ ∃ q∈S,OnSurface F q γ := by
  obtain ⟨R,C,S,geom,cover⟩ := inventory F Crt lo hi noPole residues common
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
end Lower6960.Far7000RescueGeometry

end
end Merged_R6960RescueGeometryFee

end Z7000FarGeo1
