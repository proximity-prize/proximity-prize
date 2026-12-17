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

abbrev cap : ℕ := 52000000000000000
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

private abbrev agreement : ℕ := 179273
private abbrev blockLength : ℕ := 262144
abbrev endpointDegree : ℕ := 165740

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
private theorem rho_at_endpoint {d : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 165740) :
    rho d ≤ density * d := by
  have hdA : d < agreement := hh.trans_lt (by decide)
  have hdN : d ≤ blockLength := hh.trans (by decide)
  have hrho : rho d ≤ 17 := by
    unfold rho
    have hp : (0 : ℚ) < ((agreement - d : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hdA
    apply (div_le_iff₀ hp).mpr
    rw [Nat.cast_sub hdN, Nat.cast_sub hdA.le]
    change (262144 : ℚ) - d ≤ 17 * ((179273 : ℚ) - d)
    have hQ : (d : ℚ) ≤ 165740 := by exact_mod_cast hh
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
    (hg : 0 < g) (hl : 131071 ≤ d) (hh : d ≤ 165740) :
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
    (hi : M.overhead.toNat≤34669) {T : Finset K} (hT : T⊆Γ) :
    FixedWord M.word T F.scalar endpointDegree where
  distinct := F.distinct.mono hT
  degree := by
    intro γ hγ
    rcases (F.mark γ (hT hγ)).scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar γ).natDegree : ℤ)≤131071+M.overhead at bound
      change (F.scalar γ).natDegree≤165740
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
    (hi : M.overhead.toNat≤34669) : CurveTariff F := by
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
private theorem caps_weighted {d m B J : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 165740)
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
    (hl : 131071 ≤ d) (hh : d ≤ 165740) (hJ : 0 < J)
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
    (hi : M.overhead.toNat≤34669) {B J : ℕ} (guard : ODEGuard B J)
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
  [[175366671, 170456402, 150020370, 139867620, 138421445, 116500723, 115173269, 98193906, 129133659, 193688989, 136914931, 163221058, 163417740, 185727014, 233518534, 170488805, 217670268], [169454029, 168853128, 144983400, 134961937, 136905768, 115173269, 103936857, 88614017, 129133659, 196871589, 139164648, 165903025, 156812760, 178944230, 226550039, 165401199, 199007859], [174442458, 173823868, 149481062, 137632798, 137691940, 115173269, 115173269, 202924263, 103895004, 153238608, 108321354, 129133659, 145983530, 177704679, 245247935, 179052286, 144845513], [127908215, 119265768, 111717302, 87672187, 80403991, 81968075, 83873468, 79536867, 76592776, 81490404, 191664433, 167810093, 119550136, 277441805, 250671102, 202555730, 204962792]]

def heightRates : List (List ℕ) :=
  [[2698835, 2772559, 3195616, 3452485, 3491964, 4185208, 4231411, 5018874, 3745508, 2423738, 3533090, 2922342, 2918270, 2543282, 1971883, 2772072, 2134122], [2793310, 2805749, 3312831, 3586404, 3533340, 4231411, 4717082, 5584579, 3745508, 2375954, 3471675, 2866821, 3055003, 2645120, 2043220, 2877209, 2343879], [2712711, 2721999, 3206780, 3513493, 3511878, 4231411, 4231411, 2285077, 4719281, 3128993, 4527571, 3745508, 3285529, 2663731, 1851809, 2643498, 3316595], [3788161, 4088968, 4380788, 5643713, 6173225, 6057586, 5916713, 6247790, 6500955, 6092903, 2454136, 2827342, 4079071, 1625770, 1796292, 2290610, 2264209]]

def degreeRate (rect : Fin 4) (i : ℕ) : ℕ := (degreeRates.getD rect.val []).getD i 0

def heightRate (rect : Fin 4) (i : ℕ) : ℕ := (heightRates.getD rect.val []).getD i 0

private theorem curveUnit_le_nat (g : ℕ) (hg : 0 < g) :
    curveUnit g ≤ (((2 * g - 1) * 484712 + 8 : ℕ) : ℚ) := by
  have h1 : (1 : ℚ) + 2 * density * endpointDegree ≤ (484712 : ℚ) := by
    norm_num [density, endpointDegree]
  have h2 : rho endpointDegree ≤ (8 : ℚ) := by
    norm_num [rho, endpointDegree]
  have hpos : (0 : ℚ) ≤ (2 * (g : ℚ) - 1) := by
    have : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
    linarith
  have hm : (2 * (g : ℚ) - 1) * (1 + 2 * density * endpointDegree) ≤ (2 * (g : ℚ) - 1) * 484712 :=
    mul_le_mul_of_nonneg_left h1 hpos
  have hcast : (((2 * g - 1) * 484712 + 8 : ℕ) : ℚ) = (2 * (g : ℚ) - 1) * 484712 + 8 := by
    have hge : 1 ≤ 2 * g := by omega
    push_cast [Nat.cast_sub hge]
    ring
  rw [hcast]
  unfold curveUnit
  linarith

def heightCheckNat (a r : ℕ) : Bool :=
  (List.range 80).all fun i =>
    let g := i + 1
    decide ((p + 1 - a * g) * ((2 * g - 1) * 484712 + 8) ≤ r * (p + 1))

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
        ≤ ((p + 1 - a * g : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) * (((2 * g - 1) * 484712 + 8 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (curveUnit_le_nat g pos) hnonneg
      _ = (((p + 1 - a * g) * ((2 * g - 1) * 484712 + 8) : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) := by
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
    ![(1327 : ℚ) / 2, (68093 : ℚ) / 2, (69139 : ℚ) / 2, 33906],
    ![(1327 : ℚ) / 2, (67447 : ℚ) / 2, 34253, (67165 : ℚ) / 2],
    ![442, (79550 : ℚ) / 3, 26865, 26423],
    ![348, (42657 : ℚ) / 2, (86415 : ℚ) / 4, (85023 : ℚ) / 4],
    ![(1696 : ℚ) / 5, (93697 : ℚ) / 5, (95037 : ℚ) / 5, (93341 : ℚ) / 5],
    ![(1817 : ℚ) / 7, (111284 : ℚ) / 7, 16103, (110904 : ℚ) / 7],
    ![(2285 : ℚ) / 13, (203662 : ℚ) / 13, (205467 : ℚ) / 13, (203182 : ℚ) / 13],
    ![(2285 : ℚ) / 13, (171893 : ℚ) / 13, (174008 : ℚ) / 13, (171330 : ℚ) / 13],
    ![140, (171893 : ℚ) / 13, (174008 : ℚ) / 13, (171330 : ℚ) / 13],
    ![140, (171893 : ℚ) / 13, (174008 : ℚ) / 13, (171330 : ℚ) / 13],
    ![140, (171893 : ℚ) / 13, (174008 : ℚ) / 13, (171330 : ℚ) / 13],
    ![140, (162383 : ℚ) / 14, (328131 : ℚ) / 28, 11567],
    ![(5949 : ℚ) / 47, (162383 : ℚ) / 14, (328131 : ℚ) / 28, 11567],
    ![(5949 : ℚ) / 47, (624105 : ℚ) / 61, (631374 : ℚ) / 61, (622171 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (624105 : ℚ) / 61, (631374 : ℚ) / 61, (622171 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (624105 : ℚ) / 61, (631374 : ℚ) / 61, (622171 : ℚ) / 61]
  ],
  [
    ![1257, 65545, 71491, 383694],
    ![(1327 : ℚ) / 2, 32985, 36123, 192852],
    ![(1327 : ℚ) / 2, (65409 : ℚ) / 2, (71763 : ℚ) / 2, 191151],
    ![442, (76820 : ℚ) / 3, (83090 : ℚ) / 3, 150268],
    ![348, (82459 : ℚ) / 4, (89065 : ℚ) / 4, (242139 : ℚ) / 2],
    ![(1696 : ℚ) / 5, (90708 : ℚ) / 5, (98748 : ℚ) / 5, (531432 : ℚ) / 5],
    ![(1817 : ℚ) / 7, (107565 : ℚ) / 7, (116187 : ℚ) / 7, (631710 : ℚ) / 7],
    ![(2285 : ℚ) / 13, (195662 : ℚ) / 13, 15884, (1156692 : ℚ) / 13],
    ![(2285 : ℚ) / 13, (165933 : ℚ) / 13, (178623 : ℚ) / 13, (975330 : ℚ) / 13],
    ![140, (165933 : ℚ) / 13, (178623 : ℚ) / 13, (975330 : ℚ) / 13],
    ![140, (165933 : ℚ) / 13, (178623 : ℚ) / 13, (975330 : ℚ) / 13],
    ![140, (165933 : ℚ) / 13, (178623 : ℚ) / 13, (975330 : ℚ) / 13],
    ![140, (312833 : ℚ) / 28, (333023 : ℚ) / 28, (922479 : ℚ) / 14],
    ![(5949 : ℚ) / 47, (312833 : ℚ) / 28, (333023 : ℚ) / 28, (922479 : ℚ) / 14],
    ![(5949 : ℚ) / 47, (601993 : ℚ) / 61, (645607 : ℚ) / 61, (3542334 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (601993 : ℚ) / 61, (645607 : ℚ) / 61, (3542334 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (601993 : ℚ) / 61, (645607 : ℚ) / 61, (3542334 : ℚ) / 61]
  ],
  [
    ![1257, 69265, 153500, 3965675],
    ![(1327 : ℚ) / 2, (70709 : ℚ) / 2, (159619 : ℚ) / 2, 1990020],
    ![(1327 : ℚ) / 2, (70627 : ℚ) / 2, (159619 : ℚ) / 2, (3965845 : ℚ) / 2],
    ![442, 26176, (167353 : ℚ) / 3, (4644655 : ℚ) / 3],
    ![348, (42041 : ℚ) / 2, (177667 : ℚ) / 4, (5044495 : ℚ) / 4],
    ![(1696 : ℚ) / 5, 19042, 41822, 1104150],
    ![(1809 : ℚ) / 7, (114043 : ℚ) / 7, 33644, (6948155 : ℚ) / 7],
    ![(2285 : ℚ) / 13, (181887 : ℚ) / 13, (335312 : ℚ) / 13, (11992395 : ℚ) / 13],
    ![(2285 : ℚ) / 13, (166899 : ℚ) / 13, (335312 : ℚ) / 13, (10118740 : ℚ) / 13],
    ![140, (166899 : ℚ) / 13, (335312 : ℚ) / 13, (10118740 : ℚ) / 13],
    ![140, (166899 : ℚ) / 13, (335312 : ℚ) / 13, (10118740 : ℚ) / 13],
    ![140, (166899 : ℚ) / 13, (335312 : ℚ) / 13, (10118740 : ℚ) / 13],
    ![140, (319289 : ℚ) / 28, (301807 : ℚ) / 14, (20709315 : ℚ) / 28],
    ![(5949 : ℚ) / 47, (319289 : ℚ) / 28, (973186 : ℚ) / 47, (20709315 : ℚ) / 28],
    ![(5949 : ℚ) / 47, (597095 : ℚ) / 61, (1214960 : ℚ) / 61, (36779925 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (597095 : ℚ) / 61, (1214960 : ℚ) / 61, (36779925 : ℚ) / 61],
    ![(5949 : ℚ) / 47, (597095 : ℚ) / 61, (1214960 : ℚ) / 61, (36779925 : ℚ) / 61]
  ],
  [
    ![2059, 39447, 242043, 1908738],
    ![(2219 : ℚ) / 2, 19591, 118729, 898404],
    ![(2219 : ℚ) / 2, 19591, 118729, 898404],
    ![(2539 : ℚ) / 3, (44642 : ℚ) / 3, (270218 : ℚ) / 3, 680056],
    ![(3199 : ℚ) / 4, (27633 : ℚ) / 2, 82539, 618345],
    ![(3916 : ℚ) / 5, (65599 : ℚ) / 5, (389461 : ℚ) / 5, (2865642 : ℚ) / 5],
    ![597, (72497 : ℚ) / 7, (432911 : ℚ) / 7, (3251586 : ℚ) / 7],
    ![(5273 : ℚ) / 13, 7442, 44888, 347412],
    ![(5273 : ℚ) / 13, 7442, 44888, 347412],
    ![(1609 : ℚ) / 5, (98974 : ℚ) / 15, (121388 : ℚ) / 3, (1648556 : ℚ) / 5],
    ![(878 : ℚ) / 3, (120403 : ℚ) / 21, (744229 : ℚ) / 21, 282074],
    ![(878 : ℚ) / 3, (120403 : ℚ) / 21, (744229 : ℚ) / 21, 282074],
    ![(878 : ℚ) / 3, (120403 : ℚ) / 21, (744229 : ℚ) / 21, 282074],
    ![(13731 : ℚ) / 47, 5563, (1586087 : ℚ) / 47, (12503010 : ℚ) / 47],
    ![(13731 : ℚ) / 47, 5563, (1586087 : ℚ) / 47, (12503010 : ℚ) / 47],
    ![(13731 : ℚ) / 47, 5563, (1586087 : ℚ) / 47, (12503010 : ℚ) / 47],
    ![(13731 : ℚ) / 47, 5563, (1586087 : ℚ) / 47, (12503010 : ℚ) / 47]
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
    ![67812, 1046, 281, 0],
    ![67812, 1059, 282, 0],
    ![79269, 1059, 282, 0],
    ![85023, 1101, 291, 0],
    ![93341, 1340, 356, 0],
    ![110904, 1437, 380, 0],
    ![203182, 1805, 480, 0],
    ![203182, 2115, 563, 0],
    ![356436, 2115, 563, 0],
    ![424505, 2688, 750, 0],
    ![424505, 3805, 1061, 0],
    ![424505, 3805, 1061, 0],
    ![673331, 4699, 1250, 0],
    ![673331, 7269, 1934, 0],
    ![673331, 7270, 1934, 0],
    ![673331, 9955, 2649, 0],
    ![673331, 9955, 2649, 0]
  ],
  [
    ![0, 0, 0, 0],
    ![64284, 1046, 281, 0],
    ![64284, 1059, 282, 0],
    ![75134, 1059, 282, 0],
    ![80713, 1101, 291, 0],
    ![88572, 1340, 356, 0],
    ![105285, 1437, 380, 0],
    ![192782, 1805, 480, 0],
    ![192782, 2115, 563, 0],
    ![338373, 2115, 563, 0],
    ![400967, 2688, 750, 0],
    ![400967, 3805, 1061, 0],
    ![400967, 3805, 1061, 0],
    ![638897, 4699, 1250, 0],
    ![638897, 7269, 1934, 0],
    ![638897, 7270, 1934, 0],
    ![638897, 9955, 2649, 0],
    ![638897, 9955, 2649, 0]
  ],
  [
    ![0, 0, 0, 0],
    ![46824, 1046, 281, 0],
    ![46824, 1059, 282, 0],
    ![54643, 1059, 282, 0],
    ![59347, 1101, 291, 0],
    ![64950, 1340, 356, 0],
    ![81743, 1429, 380, 0],
    ![141087, 1805, 480, 0],
    ![141087, 2115, 563, 0],
    ![248329, 2115, 563, 0],
    ![283822, 2688, 750, 0],
    ![283822, 3805, 1061, 0],
    ![283822, 3805, 1061, 0],
    ![467521, 4699, 1250, 0],
    ![467521, 7269, 1934, 0],
    ![467521, 7270, 1934, 0],
    ![467521, 9955, 2649, 0],
    ![530867, 9955, 2649, 0]
  ],
  [
    ![0, 0, 0, 0],
    ![23036, 770, 207, 0],
    ![23623, 825, 222, 0],
    ![26156, 880, 237, 0],
    ![31710, 1085, 302, 0],
    ![36739, 1326, 370, 0],
    ![41687, 1414, 395, 0],
    ![57902, 1787, 498, 0],
    ![61059, 2094, 584, 0],
    ![63406, 2094, 584, 0],
    ![75943, 2156, 584, 0],
    ![75943, 3061, 809, 0],
    ![105136, 3311, 924, 0],
    ![160295, 4652, 1297, 0],
    ![213685, 7196, 2007, 0],
    ![213685, 7197, 2007, 0],
    ![213685, 9855, 2749, 0],
    ![530867, 9855, 2749, 0]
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

private def seedLimitVals : List ℚ := [(2376709587440 : ℚ) / 5551, (45869985064889 : ℚ) / 111020, (315892306121627 : ℚ) / 745420, (5545937839251 : ℚ) / 12220]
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
![0, (283345475421317651204 : ℚ) / 12130507545, (30006456993848473 : ℚ) / 896365, 0],
![11891964693852, 366446936886, 49278034551, 758372635],
![11891964693852, 366732254953, 49278034551, 781861638],
![11891964709530, 410084571354, 49278034551, 897968096],
![11891964709530, 447534881775, 49278034551, 1004673135],
![12920396097745, 511428148024, 49278034551, 1243139184],
![12920396183592, 631567846983, 49278034551, 1590379040],
![23401135141958, 1067634300347, 55283169120, 2031077280],
![23401135141958, 1067634300347, 55283169120, 2825626062],
![46027884879324, 1549524897087, 56689676301, 2825626062],
![82221944275445, 1549524902122, 145266741750, 2825626062],
![82221944275445, 1549524902122, 145266741791, 3748608490],
![82221944275445, 1549524902122, 145266741791, 3748608490],
![110034230291940, 2732861617630, 204272175000, 3748608490],
![115553962027394, 2932405969988, 359196045076, 4918707388],
![115553962027394, 2932405969988, 451624844756, 4918707388],
![115553962027394, 2932405969988, 451624844756, 7343218728],
![115553962162356, 2932405969988, 451624844756, 7343218728]],
[![0, 0, 0, 0],
![0, (299433503957500058372 : ℚ) / 12130507545, (29047889243244897 : ℚ) / 896365, 0],
![10893182800236, 356814054374, 47616582149, 784920110],
![10893182800236, 357589371585, 47616582149, 791221218],
![10893182800236, 400413897354, 47616582149, 930905511],
![10893182821081, 438062518689, 47616582149, 1043643564],
![12126017683296, 496408719600, 48738453408, 1257869040],
![12126017683296, 611008094688, 48738453408, 1607936180],
![20037155166174, 1096974529009, 49889691360, 2264199360],
![20037155166174, 1096974529009, 49889691571, 3144117977],
![43695343596807, 1481869786083, 56689676301, 3144117977],
![78939010426563, 1481869978750, 147653691750, 3144117977],
![78939010426563, 1481869978750, 147653691750, 3683447175],
![78939010426563, 1481869978750, 147653692250, 3683447175],
![100187201925720, 2688695410931, 196015950000, 3818753750],
![105646705005470, 2862395359550, 346078140820, 5115662080],
![105646705005470, 2862395359550, 438147775426, 5115662080],
![105646705005470, 2862395359550, 438147776151, 7621726641],
![105646705083753, 2862395359550, 438147776151, 7621726641]],
[![0, 0, 0, 0],
![0, (771984769080631515908 : ℚ) / 12130507545, (30696544048714822 : ℚ) / 896365, 0],
![8168093653392, 309486790932, 49018330698, 762271791],
![8168093653392, 311079783555, 49018330776, 767603718],
![8168093670866, 331435789330, 49018330776, 901105180],
![8168093670866, 360048979669, 49018330776, 1022426463],
![8943091503000, 412603675700, 49018330776, 1250228568],
![9414608527867, 510470830774, 49018330776, 1607936180],
![16249451003403, 804884834302, 55283169120, 2031077280],
![24156915964572, 804884834302, 114246360069, 2031077280],
![25800142448316, 1344503933093, 114246360069, 2071764359],
![43492488199776, 1344503933093, 114928956000, 2346744750],
![43492488199776, 1344503933093, 114928956594, 4803752831],
![43492488199776, 1344503933093, 114928956594, 4803752831],
![68250365929130, 2222030411079, 182479412500, 4803752831],
![76893703126695, 2444345034006, 343680849186, 5151655754],
![76893703126695, 2444345034006, 474309506290, 5151655754],
![76893703126695, 2444345034006, 474309506290, 7002626202],
![76893703126695, 2444345034006, 474309506290, 7002626202]],
[![0, 0, 0, 0],
![0, (256437233950739403316 : ℚ) / 2426101509, (17482269364915001 : ℚ) / 896365, 0],
![2946493640740, 185753402346, 26477000505, 784149327],
![2946493640740, 194987949664, 26477000505, 907750896],
![2946493640740, 212895116688, 26477000574, 1038246756],
![2946493640740, 274086462125, 26477000574, 1704401326],
![2953962225349, 333413805341, 29749476670, 2284093250],
![3417003142525, 368425445632, 32377389625, 2392746470],
![4856441544136, 492471403442, 41768987064, 2946523074],
![4856441562153, 548034009108, 46449530328, 3648709360],
![4856441562153, 548034009108, 46449530328, 3648709360],
![6188625750972, 638406643553, 46449530328, 3648709360],
![11669105674339, 736099991501, 155056526297, 3648709360],
![17642881937648, 852874646435, 155056526297, 3648709360],
![19163289050120, 1210001918617, 155056526392, 5290555087],
![59285152101425, 2343873891230, 556825702635, 5290555087],
![59285152101425, 2343873891230, 556825702635, 5290555087],
![59285152101425, 2427128340890, 556825702635, 6296886890],
![108807982500664, 2427128340890, 556825702635, 6296886890]]]

private def lossRunTable (rect : Fin 4) : List Mass := lossRunTables.getD rect.val []

private def pointRunTables : List (List Mass) := [
  [
    ![0, 0, 0, 0],
    ![0, 0, 67812, 1327],
    ![0, 0, 67812, 1341],
    ![0, 0, 79269, 1341],
    ![0, 0, 85023, 1392],
    ![0, 0, 93341, 1696],
    ![0, 0, 110904, 1817],
    ![0, 0, 203182, 2285],
    ![0, 0, 203182, 2678],
    ![0, 0, 356436, 2678],
    ![0, 0, 424505, 3438],
    ![0, 0, 424505, 4866],
    ![0, 0, 424505, 4866],
    ![0, 0, 673331, 5949],
    ![0, 0, 673331, 9203],
    ![0, 0, 673331, 9204],
    ![0, 0, 673331, 12604],
    ![0, 0, 673331, 12604]
  ],
  [
    ![0, 0, 0, 0],
    ![0, 0, 64284, 1327],
    ![0, 0, 64284, 1341],
    ![0, 0, 75134, 1341],
    ![0, 0, 80713, 1392],
    ![0, 0, 88572, 1696],
    ![0, 0, 105285, 1817],
    ![0, 0, 192782, 2285],
    ![0, 0, 192782, 2678],
    ![0, 0, 338373, 2678],
    ![0, 0, 400967, 3438],
    ![0, 0, 400967, 4866],
    ![0, 0, 400967, 4866],
    ![0, 0, 638897, 5949],
    ![0, 0, 638897, 9203],
    ![0, 0, 638897, 9204],
    ![0, 0, 638897, 12604],
    ![0, 0, 638897, 12604]
  ],
  [
    ![0, 0, 0, 0],
    ![0, 0, 46824, 1327],
    ![0, 0, 46824, 1341],
    ![0, 0, 54643, 1341],
    ![0, 0, 59347, 1392],
    ![0, 0, 64950, 1696],
    ![0, 0, 81743, 1809],
    ![0, 0, 141087, 2285],
    ![0, 0, 141087, 2678],
    ![0, 0, 248329, 2678],
    ![0, 0, 283822, 3438],
    ![0, 0, 283822, 4866],
    ![0, 0, 283822, 4866],
    ![0, 0, 467521, 5949],
    ![0, 0, 467521, 9203],
    ![0, 0, 467521, 9204],
    ![0, 0, 467521, 12604],
    ![0, 0, 530867, 12604]
  ],
  [
    ![0, 0, 0, 0],
    ![0, 0, 23036, 977],
    ![0, 0, 23623, 1047],
    ![0, 0, 26156, 1117],
    ![0, 0, 31710, 1387],
    ![0, 0, 36739, 1696],
    ![0, 0, 41687, 1809],
    ![0, 0, 57902, 2285],
    ![0, 0, 61059, 2678],
    ![0, 0, 63406, 2678],
    ![0, 0, 75943, 2726],
    ![0, 0, 75943, 3870],
    ![0, 0, 105136, 4235],
    ![0, 0, 160295, 5949],
    ![0, 0, 213685, 9203],
    ![0, 0, 213685, 9204],
    ![0, 0, 213685, 12604],
    ![0, 0, 530867, 12604]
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

theorem rescue_fee_bound (rect : Fin 4) : rescueFee rect ≤ 100378632426275975 := by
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
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) (hi : M.overhead.toNat≤34669) :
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
    (C : CutBooks R) (hiM : M.overhead.toNat≤34669) {i : ℕ} (hi : i<17) :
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
    (C : CutBooks R) (hi : M.overhead.toNat≤34669) : C.lossMarks.card ≤ (lossLimit R.rect).ceil.toNat := by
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
    (C : CutBooks R) (hi : M.overhead.toNat≤34669) : C.paid.card≤rescueFee R.rect := by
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
    (lo : 3534≤M.overhead.toNat) (hi : M.overhead.toNat≤34669)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (common : PrefixRows.Common
      (evaluated Crt (word M) Far7000HelperSource.helperBank.shape (Far7000HelperSource.helperCutoff M.overhead.toNat)) G) :
    ∃ (paid : Finset K) (S : Finset Surface),
      paid.card ≤ 100378632426275975 ∧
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
