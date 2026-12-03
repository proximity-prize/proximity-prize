import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.Fast066
import ProximityPrize.SubmissionLower.Fast068
import ProximityPrize.SubmissionLower.Fast071
import Mathlib.FieldTheory.Minpoly.Finite
import ProximityPrize.SubmissionLower.PortHighFinish
import ProximityPrize.SubmissionLower.Fast074
set_option Elab.async false

-- merge9 module CP_LightRows
section Merged_CP_LightRows

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace Checkpoint.LightRows
noncomputable section
open Polynomial Finset
open K1 (I p)
open K1_14 (Jet Shape FX L shapeSum)
open K1_14_1 (CRTLift PoleData evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree jetDegree_mul)
open KoalaRect (rectEvaluated rectDebit area)
open Research6966
open HelperWindowIntervals (cutoff bound positive)
open HelperAvoidance (debitAt rectSlots)
open Lower6960.PrefixRows (Common)
open PadeNativeQuotient (axis)
open scoped Classical BigOperators

abbrev A : ℕ := 179720
def head : Shape := ⟨470,653,143,11243⟩
def box : Fin 2 → ℕ := ![5622,5621]
abbrev first : Fin 4 → ℕ := ![2295,2296,2299,2309]
abbrev last : Fin 4 → ℕ := ![2295,2298,2308,2328]
abbrev weight : ℕ := 386227
abbrev nodes : ℕ := 3167880216576
abbrev pole : ℕ := 5090794644
abbrev top (h : ℕ) := cutoff head A h 10
abbrev widths (i : Fin 3) : Fin 2 → ℕ := ![i.val,2-i.val]
abbrev space {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L) :=
  rectEvaluated crt word head (top h-1) box

theorem rank_nodes : P1_7_1.nodeRows head=nodes := by
  have rank := P1_7_1_2.six_nodeRows head (by decide) (by decide)
  have closed : 262144*P1_7_1_2.sixPerNode (head.m-2*head.J) head.J=6*nodes := by decide +kernel
  omega

theorem rank_poles : P1_7_1.groupedPoleMoment head.B head.J ≤ pole :=
  ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

private theorem receipt (k : Fin 4) (i : Fin 3) :
    area box*nodes+last k*(box 0+box 1+2)*pole+
      bound head A 10 (first k) (last k) 3 2 weight 71 (rectSlots box (widths i)) <
      area box*HelperWindowPrefix.volume (top (last k)) head.B head.J (131071-first k) := by
  fin_cases k <;> fin_cases i <;> decide +kernel

theorem surplus {h : ℕ} (lo : 2295≤h) (hi : h≤2328) (i : Fin 3) :
    rectDebit h nodes pole box+∑ W∈range (top h),debitAt head h (top h) W 3 2 weight (rectSlots box (widths i)) <
      area box*shapeSum head (fun q j => top h+j-q*(131071-h)) := by
  have segment : ∃ k : Fin 4, first k≤h ∧ h≤last k := by
    by_cases b1 : h≤2295
    · exact ⟨0,lo,b1⟩
    by_cases b2 : h≤2298
    · exact ⟨1,by change 2296≤h; omega,b2⟩
    by_cases b3 : h≤2308
    · exact ⟨2,by change 2299≤h; omega,b3⟩
    exact ⟨3,by change 2309≤h; omega,hi⟩
  obtain ⟨k,hk,kh⟩ := segment
  exact positive head A 10 (first k) (last k) h 3 2 weight 71 (area box) (box 0+box 1+2)
    nodes pole _ (by omega) hk kh (by fin_cases k <;> decide)
    (fun n hn => Or.inr (Or.inr (by change 143<n*2; omega))) (receipt k i)

private theorem nonzero_iff_size {F : Jet} (seeded : UsesSeed F) :
    ∃ i : Fin 2, 0<axis F i := by
  classical
  by_contra! no
  obtain ⟨j,y,uses⟩ := seeded
  let c := (F.coeff j).coeff y
  have empty : c.degrees=0 := by
    by_contra ne
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero ne
    have count := Multiset.count_pos.mpr hi
    have zero := (PadeNativeQuotient.axis_le F i 0).mp (no i) j y
    change c.degreeOf i≤0 at zero
    rw [MvPolynomial.degreeOf_def] at zero
    omega
  have bound := c.totalDegree_le_degrees_card
  rw [empty,Multiset.card_zero] at bound
  exact (Nat.not_lt_of_ge bound) uses

private theorem slope_le {F : Jet} (nz : F≠0) : F.natDegree≤jetDegree F := by
  have coef : (F.coeff F.natDegree).coeff F.leadingCoeff.natDegree ≠ 0 := by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have b := (K1_14_2_2_2_1.jetDegree_le F _).1 le_rfl _ _ coef
  omega

/-- On this rectangular source the known light quadratic rules out a
second coprime common prime. Both primes may spend their seed degree on
the same axis, or on opposite axes. -/
theorem no_second {h : ℕ} (lo : 2295≤h) (hi : h≤2328) {D : PoleData h} (crt : CRTLift D)
    (word : I→L) {G H : Jet} (known : Common (space crt word) G)
    (other : Common (space crt word) H) (cop : IsRelPrime G H) (nonlinear : 2≤jetDegree G)
    (linear_slope : G.natDegree=1)
    (phys : HelperPhysicalModel.Model crt G) : False := by
  classical
  obtain ⟨T⟩ := HelperPhysicalModel.exists_model crt other.1 other.2.1
  obtain ⟨i,gi⟩ := nonzero_iff_size known.2.2.1
  obtain ⟨j,hj⟩ := nonzero_iff_size other.2.2.1
  have choose : ∃ k : Fin 3, ∀ z, widths k z ≤ axis (G*H) z := by
    simp_rw [PadeNativeQuotient.axis_mul known.1.ne_zero other.1.ne_zero]
    fin_cases i <;> fin_cases j
    · exact ⟨2,by intro z; fin_cases z <;> simp [widths] at * <;> omega⟩
    · exact ⟨1,by intro z; fin_cases z <;> simp [widths] at * <;> omega⟩
    · exact ⟨1,by intro z; fin_cases z <;> simp [widths] at * <;> omega⟩
    · exact ⟨0,by intro z; fin_cases z <;> simp [widths] at * <;> omega⟩
  obtain ⟨k,axes⟩ := choose
  have raw (J : Jet) (B : HelperPhysicalModel.Model crt J) (nz : J≠0) :
      (131071-h)*jetDegree J ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) B.raw+J.natDegree :=
    HelperWeightCap.weight_lower B nz _ (by omega)
  have wt : weight ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) (phys.mul T).raw := by
    change weight ≤ RawPhysicalDegree.weight _ _ (phys.raw*T.raw)
    rw [RawPhysicalDegree.weight_product _ _ phys.primitive.ne_zero T.primitive.ne_zero]
    have ga := raw G phys known.1.ne_zero
    have ha := raw H T other.1.ne_zero
    have hs := slope_le other.1.ne_zero
    have pos := other.2.1
    rw [linear_slope] at ga
    have gt := (Nat.mul_le_mul_left (131071-h) nonlinear).trans ga
    have hl : 1≤jetDegree H := pos.trans_le hs
    have atLeast := Nat.mul_le_mul_left (131071-h-1) hl
    have eq : (131071-h-1)*jetDegree H + jetDegree H=(131071-h)*jetDegree H := by
      rw [←Nat.succ_mul,show (131071-h-1).succ=131071-h by omega]
    dsimp [weight]
    omega
  have jet : 3 ≤ jetDegree (G*H) := by
    rw [jetDegree_mul known.1.ne_zero other.1.ne_zero]
    have := other.2.1.trans_le (slope_le other.1.ne_zero)
    omega
  have slope : 2 ≤ (G*H).natDegree := by
    rw [natDegree_mul known.1.ne_zero other.1.ne_zero]
    have := known.2.1
    have := other.2.1
    omega
  apply HelperAvoidance.rect_contradiction (by omega) (by omega) crt word head box (widths k)
    (phys.mul T) (mul_ne_zero known.1.ne_zero other.1.ne_zero) jet slope wt axes
    (by decide) (by decide) (by unfold top cutoff head A; dsimp; omega)
    (by unfold top cutoff head A; dsimp; omega) rank_nodes.le rank_poles (surplus lo hi k)
  intro W hw P inside
  apply Lower6960.HelperPrefix.product_power cop
  · exact RectangularHelperShift.common_power (by omega) hw crt word head box known.1 known.2.1
      known.2.2.1 (by decide) known.2.2.2 P inside
  · exact RectangularHelperShift.common_power (by omega) hw crt word head box other.1 other.2.1
      other.2.2.1 (by decide) other.2.2.2 P inside

#print axioms no_second

theorem rect_nonzero {h N : ℕ} (hp : 0<h) (hl : h≤131070) {D : PoleData h}
    (crt : CRTLift D) (word : I→L) (s : Shape) (U : Fin 2→ℕ)
    (fits : U 0+U 1≤s.U) (small : s.B<p) (nz : 0<N) (wide : s.B*(131071-h)≤N)
    {n v : ℕ} (node : P1_7_1.nodeRows s≤n) (poles : P1_7_1.groupedPoleMoment s.B s.J≤v)
    (pos : rectDebit h n v U<area U*shapeSum s (fun q j=>N+j-q*(131071-h))) :
    ∃ P∈rectEvaluated crt word s (N-1) U,P≠0 := by
  have hw : K1_14_1.rawWidthCond h s (N-1) := by
    intro q hq j hj
    rw [Nat.sub_add_cancel nz]
    exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))
  have floor := KoalaRect.rectRankFloor hp hl (hl.trans_lt (by decide)) crt word s (N-1) U
    fits small hw node poles
  rw [Nat.sub_add_cancel nz] at floor
  by_contra! absent
  have zero (W : ℕ) (lt : W<N) : rectEvaluated crt word s W U=⊥ := by
    apply bot_unique
    intro P inside
    exact (Submodule.mem_bot FX).mpr (absent P (RectangularHelperShift.mono crt word s U (by omega) inside))
  have sum : (∑ W∈range N,Module.finrank FX (rectEvaluated crt word s W U))=0 :=
    sum_eq_zero fun W hw => by rw [zero W (mem_range.mp hw),finrank_bot]
  rw [sum,add_zero] at floor
  exact pos.not_ge floor

theorem head_exists {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) : ∃ P∈space crt word,P≠0 := by
  apply rect_nonzero (by omega) (by omega) crt word head box (by decide) (by decide)
    (by unfold top cutoff head A; dsimp; omega) (by unfold top cutoff head A; dsimp; omega)
    rank_nodes.le rank_poles
  exact (Nat.le_add_right _ _).trans_lt (surplus lo hi 0)

/-- The classified quadratic may be selected in a larger outer width with
the same multiplicity, total degree and slope degree as the priced head. -/
def outer : Shape := {head with U:=13300}

theorem prepare {ι : Type*} [Fintype ι] {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) (P : ι→Jet) (s : ι→Shape) (copies : ι→ℕ)
    (np : ∀ i,P i≠0) (caps : ∀ i,K1_14_2_2.RowCaps (P i) (s i))
    {G : Jet} (known : Common (evaluated crt word outer (top h-1)) G)
    (nonlinear : 2≤jetDegree G) (linear_slope : G.natDegree=1) (phys : HelperPhysicalModel.Model crt G) :
    ∃ out : Lower6960.PrefixRows.Prepared P s copies (space crt word) head,
      out.exception=G ∧ ∀ j i,((out.helper.coeff j).coeff i).degreeOf 1 ≤ 5621 := by
  have inc : space crt word ≤ evaluated crt word outer (top h-1) :=
    (KoalaRect.rectEvaluated_le crt word head _ box).trans
      (K1_14_1.evaluated_mono crt word (s:=head) (s':=outer) (W:=top h-1) (W':=top h-1)
        rfl rfl rfl (by decide : head.U≤outer.U) le_rfl)
  have inner := Lower6960.Prefix6969KnownHelper.common_of_le inc known
  obtain ⟨out,eq⟩ := Lower6960.Prefix6969KnownHelper.prepare_known P s copies _ head inner np caps
    (head_exists crt word lo hi)
    (fun Q mem => K1_14_1.evaluated_shape crt word (KoalaRect.rectEvaluated_le crt word head _ box mem))
    (HelperKnownPrime.unique_from_known inner (fun H hc cop =>
      no_second lo hi crt word inner hc cop nonlinear linear_slope phys))
  exact ⟨out,eq,fun j i=>KoalaRect.rectEvaluated_axis crt word out.helper_mem j i 1⟩

#print axioms head_exists
#print axioms prepare
end
end Checkpoint.LightRows

end Merged_CP_LightRows

-- merge9 module CP_AxisBase
section Merged_CP_AxisBase
section PackedImportBoundary
end PackedImportBoundary


section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10

namespace Research6975.AxisProjection

noncomputable section

open K1_14 (FX Seeds)
open K1_14_2 (Ambient SeedField FibreRing generic mapGenericSeed)
open K1_14_2_2_4_5 (Plane)
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial

private abbrev Split := MvPolynomial (Fin 2) Seeds
private abbrev denominators : Submonoid Split :=
  (nonZeroDivisors Seeds).map MvPolynomial.C

private def seedVariables : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  (finSumFinEquiv (m := 2) (n := 2)).symm.trans (Equiv.sumComm (Fin 2) (Fin 2))

private def seedSplit : Ambient ≃+* Split :=
  ((MvPolynomial.renameEquiv FX seedVariables).trans
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv

private theorem generic_eq :
    mapGenericSeed = (algebraMap Split FibreRing).comp seedSplit.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [mapGenericSeed, seedSplit]
    rfl
  · intro i
    rw [RingHom.comp_apply, mapGenericSeed, MvPolynomial.eval₂Hom_X']
    change _ = algebraMap Split FibreRing
      (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
        (MvPolynomial.renameEquiv FX seedVariables (MvPolynomial.X i)))
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.algebraMap_def]
    trans Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (generic j)) (seedVariables i)
    · fin_cases i <;> rfl
    · cases seedVariables i <;> simp [generic]

private def permutation : Ambient ≃+* Ambient :=
  (MvPolynomial.renameEquiv FX (Equiv.swap (1 : Fin 4) 2)).toRingEquiv

/-- The two parameters are the original seed coordinate 0 and ordinate.
The two free coordinates of the plane are original seed coordinate 1 and slope. -/
def axisMap : Ambient →+* FibreRing :=
  mapGenericSeed.comp permutation.toRingHom

private def axisSplit : Ambient ≃+* Split :=
  permutation.trans seedSplit

private theorem axis_eq :
    axisMap = (algebraMap Split FibreRing).comp axisSplit.toRingHom := by
  rw [axisMap, generic_eq]
  rfl

private abbrev axisDenominators : Submonoid Ambient :=
  denominators.map axisSplit.symm

theorem axis_localization :
    letI := axisMap.toAlgebra
    IsLocalization axisDenominators FibreRing := by
  rw [axis_eq]
  exact IsLocalization.isLocalization_of_base_ringEquiv denominators FibreRing axisSplit.symm

theorem axis_flat :
    @Module.Flat Ambient FibreRing _ _ (@Algebra.toModule _ _ _ _ axisMap.toAlgebra) := by
  let : Algebra Ambient FibreRing := axisMap.toAlgebra
  let : IsLocalization axisDenominators FibreRing := axis_localization
  exact IsLocalization.flat FibreRing axisDenominators

theorem axis_prime_over (I : Ideal Ambient) (hI : I.IsPrime) (survives : I.map axisMap ≠ ⊤) :
    (I.map axisMap).IsPrime ∧ (I.map axisMap).comap axisMap = I := by
  let : Algebra Ambient FibreRing := axisMap.toAlgebra
  let : IsLocalization axisDenominators FibreRing := axis_localization
  have disjoint := (IsLocalization.map_algebraMap_ne_top_iff_disjoint
    axisDenominators FibreRing I).mp survives
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint axisDenominators FibreRing I hI disjoint,
    IsLocalization.under_map_of_isPrime_disjoint axisDenominators FibreRing hI disjoint⟩

theorem axis_relPrime {a b : Ambient} (proper : IsRelPrime a b) :
    IsRelPrime (axisMap a) (axisMap b) := by
  apply K1_14_2_2_4_5_2.proof.1.relPrime
  intro d hdA hdB
  have backA : permutation.symm d ∣ a := by simpa using map_dvd permutation.symm hdA
  have backB : permutation.symm d ∣ b := by simpa using map_dvd permutation.symm hdB
  simpa using (proper backA backB).map permutation

theorem axis_injective : Function.Injective axisMap := by
  rw [axis_eq]
  exact (MvPolynomial.map_injective _ (IsFractionRing.injective Seeds SeedField)).comp
    axisSplit.injective

theorem axis_killed_denominator (I : Ideal Ambient) (killed : I.map axisMap = ⊤) :
    ∃ a ∈ I, ∃ c : Seeds, c ≠ 0 ∧
      axisMap a = MvPolynomial.C (algebraMap Seeds SeedField c) := by
  let : Algebra Ambient FibreRing := axisMap.toAlgebra
  let : IsLocalization axisDenominators FibreRing := axis_localization
  have hit : ¬ Disjoint (axisDenominators : Set Ambient) (I : Set Ambient) := by
    intro disjoint
    exact ((IsLocalization.map_algebraMap_ne_top_iff_disjoint
      axisDenominators FibreRing I).mpr disjoint) killed
  obtain ⟨a, ha, hI⟩ := Set.not_disjoint_iff.mp hit
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨c, hc, rfl⟩ := hb
  refine ⟨_, hI, c, nonZeroDivisors.ne_zero hc, ?_⟩
  rw [axis_eq]
  change algebraMap Split FibreRing (axisSplit (axisSplit.symm (MvPolynomial.C c))) = _
  rw [axisSplit.apply_symm_apply]
  exact MvPolynomial.map_C (algebraMap Seeds SeedField) c

theorem axis_constants (a : FX) :
    axisMap (MvPolynomial.C a) = MvPolynomial.C (algebraMap FX SeedField a) := by
  change mapGenericSeed (MvPolynomial.renameEquiv FX (Equiv.swap (1 : Fin 4) 2)
    (MvPolynomial.C a)) = _
  simp [mapGenericSeed]

theorem axis_parameters (i : Fin 4) :
    axisMap (MvPolynomial.X i) =
      (![MvPolynomial.C (generic 0), MvPolynomial.X 0, MvPolynomial.C (generic 1),
        MvPolynomial.X 1] : Fin 4 → FibreRing) i := by
  change mapGenericSeed (MvPolynomial.renameEquiv FX (Equiv.swap (1 : Fin 4) 2)
    (MvPolynomial.X i)) = _
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, mapGenericSeed,
    MvPolynomial.eval₂Hom_X']
  fin_cases i <;> rfl

#print axioms axis_localization
#print axioms axis_prime_over
#print axioms axis_relPrime

end
end Research6975.AxisProjection
end

section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 1500000

namespace Research6975.AxisProjection

noncomputable section

open K1_14 (FX Seeds Jet)
open K1_14_2 (Ambient FibreRing SeedField generic mapGenericSeed toJet toRoot rootSeeds rootIncl)
open Polynomial
open MvPolynomial (weightedTotalDegree weightedTotalDegree_mul_le weightedTotalDegree_pow_le
  restrictWeightedDegree mem_restrictWeightedDegree_iff_weightedTotalDegree_le)
open scoped BigOperators

def RowAxisBound (P : Jet) (u : ℕ) : Prop :=
  ∀ j i, ((P.coeff j).coeff i).degreeOf 1 ≤ u

private def seeds : Seeds →+* FibreRing :=
  axisMap.comp (rootIncl.comp rootSeeds)

private def seedValues : Fin 2 → FibreRing :=
  ![MvPolynomial.C (generic 0), MvPolynomial.X 0]

private theorem seeds_eval :
    seeds = MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField)) seedValues := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [seeds, rootIncl, rootSeeds, axis_constants]
  · intro i
    fin_cases i <;>
      simp [seeds, rootIncl, rootSeeds, axis_parameters, seedValues]

private theorem seed_weight (z : Fin 2) (c : Seeds) :
    weightedTotalDegree (Pi.single z 1) (seeds c) ≤
      if z = 0 then c.degreeOf 1 else 0 := by
  rw [seeds_eval, ← MvPolynomial.eval₂Hom_map_hom (algebraMap FX SeedField)
    seedValues MvPolynomial.C]
  change weightedTotalDegree (Pi.single z 1)
    (MvPolynomial.aeval seedValues (MvPolynomial.map (algebraMap FX SeedField) c)) ≤ _
  let sourceWeight : Fin 2 → ℕ := if z = 0 then Pi.single 1 1 else 0
  refine (MvPolynomial.weightedTotalDegree_aeval_le_of_le sourceWeight (Pi.single z 1) _ _
    ?_).trans ?_
  · intro i
    fin_cases z <;> fin_cases i <;>
      simp [seedValues, sourceWeight, MvPolynomial.degreeOf_X]
  · change (MvPolynomial.map (algebraMap FX SeedField) c).weightedTotalDegree sourceWeight ≤ _
    have drop : (MvPolynomial.map (algebraMap FX SeedField) c).weightedTotalDegree sourceWeight ≤
        c.weightedTotalDegree sourceWeight :=
      Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    refine drop.trans ?_
    fin_cases z
    · simp [sourceWeight]
    · simp [sourceWeight, weightedTotalDegree, Finsupp.weight_apply, Finsupp.sum]

private theorem jet_image (P : Jet) :
    axisMap (toJet P) = ∑ j ∈ P.support, (∑ i ∈ (P.coeff j).support,
      seeds ((P.coeff j).coeff i) * MvPolynomial.C (generic 1) ^ i) * MvPolynomial.X 1 ^ j := by
  have expand (i : Fin 3) : rootIncl (MvPolynomial.X i) =
      MvPolynomial.X (Fin.castLE (by decide) i) := by simp [rootIncl]
  simp only [toJet, toRoot, coe_eval₂RingHom, eval₂_eq_sum, RingHom.comp_apply,
    Polynomial.sum, map_sum, map_mul, map_pow, expand]
  rw [axis_parameters (3 : Fin 4), show Fin.castLE (by decide : 3 ≤ 4) (2 : Fin 3) = (2 : Fin 4) from rfl,
    axis_parameters 2]
  rfl

private theorem jet_bound (P : Jet) (u : ℕ) (cap : RowAxisBound P u) (z : Fin 2) :
    (axisMap (toJet P)).degreeOf z ≤ if z = 0 then u else P.natDegree := by
  classical
  rw [← MvPolynomial.weightedTotalDegree_piSingle, jet_image]
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply Submodule.sum_mem
  intro j hj
  rw [Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  have hseed := seed_weight z ((P.coeff j).coeff i)
  have hj' := Polynomial.le_natDegree_of_mem_supp j hj
  calc
    _ ≤ weightedTotalDegree (Pi.single z 1) (seeds ((P.coeff j).coeff i)) +
        i * weightedTotalDegree (Pi.single z 1) (MvPolynomial.C (generic 1)) +
        j * weightedTotalDegree (Pi.single z 1) (MvPolynomial.X 1 : FibreRing) :=
      (weightedTotalDegree_mul_le _ _ _).trans
        (Nat.add_le_add
          ((weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add_left
            (weightedTotalDegree_pow_le _ _ _) _))
          (weightedTotalDegree_pow_le _ _ _))
    _ ≤ _ := by
      fin_cases z
      · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, MvPolynomial.weightedTotalDegree_C,
          mul_zero, add_zero]
        have x : (MvPolynomial.X 1 : FibreRing).degreeOf 0 = 0 := by simp [MvPolynomial.degreeOf_X]
        simpa [x, MvPolynomial.weightedTotalDegree_piSingle] using hseed.trans (cap j i)
      · have x : (MvPolynomial.X 1 : FibreRing).degreeOf 1 = 1 := by simp
        simp [MvPolynomial.weightedTotalDegree_piSingle, x] at hseed ⊢
        omega

theorem axis_degree_le {P : Jet} {u : ℕ} (cap : RowAxisBound P u) :
    (axisMap (toJet P)).degreeOf 0 ≤ u := jet_bound P u cap 0

theorem slope_degree_le (P : Jet) :
    (axisMap (toJet P)).degreeOf 1 ≤ P.natDegree := by
  let u := P.support.sup fun j => (P.coeff j).support.sup fun i => ((P.coeff j).coeff i).degreeOf 1
  have cap : RowAxisBound P u := by
    intro j i
    by_cases hj : j ∈ P.support
    · by_cases hi : i ∈ (P.coeff j).support
      · exact (Finset.le_sup (f := fun k => ((P.coeff j).coeff k).degreeOf 1) hi).trans
          (Finset.le_sup (f := fun k => (P.coeff k).support.sup fun l => ((P.coeff k).coeff l).degreeOf 1) hj)
      · simp [Polynomial.notMem_support_iff.mp hi]
    · simp [Polynomial.notMem_support_iff.mp hj]
  exact jet_bound P u cap 1

#print axioms axis_degree_le
#print axioms slope_degree_le

end
end Research6975.AxisProjection
end

section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 1500000

namespace Research6975.AxisProjection

noncomputable section

open K1_14 (FX Seeds Equation)
open K1_14_2 (FibreRing SeedField toJet toRoot rootIncl rootSeeds generic)
open K1_14_4 (seedView flatten)
open Polynomial

private abbrev One := Fin 1
private abbrev ParameterPolynomial := Polynomial (Polynomial FX)

private def univariateParameters : Seeds ≃+* ParameterPolynomial :=
  (MvPolynomial.finSuccEquiv FX 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv FX One).toRingEquiv)

private def parameters : MvPolynomial One (Polynomial FX) ≃+* Seeds :=
  (MvPolynomial.uniqueAlgEquiv (Polynomial FX) One).toRingEquiv.trans
    univariateParameters.symm

private def swappedSeeds :
    MvPolynomial (Fin 2) (Polynomial FX) ≃ₐ[Polynomial FX] MvPolynomial (Fin 2) (Polynomial FX) :=
  MvPolynomial.renameEquiv (Polynomial FX) (Equiv.swap (0 : Fin 2) 1)

/-- Write an equation as a univariate polynomial in seed coordinate 1,
with seed coordinate 0 and ordinate as coefficients. -/
def equationSplit : Equation ≃+* Polynomial Seeds :=
  seedView.toRingEquiv.trans (swappedSeeds.toRingEquiv.trans
    ((MvPolynomial.finSuccEquiv (Polynomial FX) 1).toRingEquiv.trans
      (Polynomial.mapEquiv parameters)))

def axisEquation : Equation →+* Polynomial SeedField :=
  (Polynomial.mapRingHom (algebraMap Seeds SeedField)).comp equationSplit.toRingHom

def axisLine : Polynomial SeedField →+* FibreRing :=
  eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

theorem equation_axis_degree (f : Equation) :
    (axisEquation f).natDegree = KoalaRect.axisDegree f 1 := by
  change (((Polynomial.mapEquiv parameters)
    (MvPolynomial.finSuccEquiv (Polynomial FX) 1 (swappedSeeds (seedView f)))).map
      (algebraMap Seeds SeedField)).natDegree = _
  rw [Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective Seeds SeedField) _]
  change ((MvPolynomial.finSuccEquiv (Polynomial FX) 1 (swappedSeeds (seedView f))).map
    parameters.toRingHom).natDegree = _
  rw [Polynomial.natDegree_map_eq_of_injective parameters.injective _,
    MvPolynomial.natDegree_finSuccEquiv]
  change MvPolynomial.degreeOf 0 (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
    (seedView f)) = _
  exact MvPolynomial.degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective 1

private theorem params_C_C (a : FX) :
    parameters (MvPolynomial.C (Polynomial.C a)) = MvPolynomial.C a := by
  apply univariateParameters.injective
  simp only [parameters, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  change (MvPolynomial.uniqueAlgEquiv (Polynomial FX) One) (MvPolynomial.C (Polynomial.C a)) =
    univariateParameters (MvPolynomial.C a)
  simp [univariateParameters, MvPolynomial.finSuccEquiv_apply]

private theorem params_C_X :
    parameters (MvPolynomial.C (Polynomial.X : Polynomial FX)) = MvPolynomial.X 1 := by
  apply univariateParameters.injective
  simp only [parameters, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  change (MvPolynomial.uniqueAlgEquiv (Polynomial FX) One) (MvPolynomial.C Polynomial.X) =
    univariateParameters (MvPolynomial.X 1)
  change (MvPolynomial.uniqueAlgEquiv (Polynomial FX) One) (MvPolynomial.C Polynomial.X) =
    (MvPolynomial.finSuccEquiv FX 1 (MvPolynomial.X (0 : One).succ)).map
      (MvPolynomial.uniqueAlgEquiv FX One).toRingHom
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv]

private theorem params_X : parameters (MvPolynomial.X (0 : One)) = MvPolynomial.X 0 := by
  apply univariateParameters.injective
  simp only [parameters, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  change (MvPolynomial.uniqueAlgEquiv (Polynomial FX) One) (MvPolynomial.X 0) =
    univariateParameters (MvPolynomial.X 0)
  simp [univariateParameters, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.uniqueAlgEquiv]

private theorem equation_C_C (a : FX) :
    equationSplit (Polynomial.C (MvPolynomial.C a)) = Polynomial.C (MvPolynomial.C a) := by
  change Polynomial.mapEquiv parameters
    (MvPolynomial.finSuccEquiv (Polynomial FX) 1
      (swappedSeeds (MvPolynomial.optionEquivRight FX (Fin 2) (flatten (Polynomial.C (MvPolynomial.C a)))))) = _
  rw [K1_14_4.flatten, MvPolynomial.optionEquivLeft_symm_C_C, MvPolynomial.optionEquivRight_C]
  simp [swappedSeeds, MvPolynomial.finSuccEquiv_apply, params_C_C]

private theorem equation_C_X0 :
    equationSplit (Polynomial.C (MvPolynomial.X 0)) = Polynomial.C (MvPolynomial.X 0) := by
  change Polynomial.mapEquiv parameters
    (MvPolynomial.finSuccEquiv (Polynomial FX) 1
      (swappedSeeds (MvPolynomial.optionEquivRight FX (Fin 2) (flatten (Polynomial.C (MvPolynomial.X 0)))))) = _
  rw [K1_14_4.flatten, MvPolynomial.optionEquivLeft_symm_C_X, MvPolynomial.optionEquivRight_X_some]
  have swap : swappedSeeds (MvPolynomial.X 0) = MvPolynomial.X (0 : One).succ := by
    simp [swappedSeeds]
  rw [swap, MvPolynomial.finSuccEquiv_X_succ]
  simp [params_X]

private theorem equation_C_X1 :
    equationSplit (Polynomial.C (MvPolynomial.X 1)) = Polynomial.X := by
  change Polynomial.mapEquiv parameters
    (MvPolynomial.finSuccEquiv (Polynomial FX) 1
      (swappedSeeds (MvPolynomial.optionEquivRight FX (Fin 2) (flatten (Polynomial.C (MvPolynomial.X 1)))))) = _
  rw [K1_14_4.flatten, MvPolynomial.optionEquivLeft_symm_C_X, MvPolynomial.optionEquivRight_X_some]
  have swap : swappedSeeds (MvPolynomial.X 1) = MvPolynomial.X 0 := by
    simp [swappedSeeds]
  rw [swap, MvPolynomial.finSuccEquiv_X_zero]
  simp

private theorem equation_X :
    equationSplit (Polynomial.X : Equation) = Polynomial.C (MvPolynomial.X 1) := by
  change Polynomial.mapEquiv parameters
    (MvPolynomial.finSuccEquiv (Polynomial FX) 1
      (swappedSeeds (MvPolynomial.optionEquivRight FX (Fin 2) (flatten Polynomial.X)))) = _
  rw [K1_14_4.flatten, MvPolynomial.optionEquivLeft_symm_X, MvPolynomial.optionEquivRight_X_none]
  simp [swappedSeeds, MvPolynomial.finSuccEquiv_apply, params_C_X]

theorem equation_eval (f : Equation) :
    axisLine (axisEquation f) = axisMap (toJet (Polynomial.C f)) := by
  let lhs := axisLine.comp axisEquation
  let rhs := (axisMap.comp toJet).comp Polynomial.C
  have hom : lhs = rhs := by
    apply Polynomial.ringHom_ext
    · intro a
      have comp : lhs.comp Polynomial.C = rhs.comp Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [lhs, rhs, axisEquation, axisLine, equation_C_C, toJet, toRoot, rootIncl, rootSeeds,
            axis_constants]
          exact (IsScalarTower.algebraMap_apply FX Seeds SeedField c).symm
        · intro i
          fin_cases i <;>
            simp [lhs, rhs, axisEquation, axisLine, equation_C_X0, equation_C_X1, toJet, toRoot,
              rootIncl, rootSeeds, axis_parameters, generic]
      exact RingHom.congr_fun comp a
    · simp [lhs, rhs, axisEquation, axisLine, equation_X, toJet, toRoot, rootIncl, axis_parameters,
        generic]
  exact DFunLike.congr_fun hom f

#print axioms equation_axis_degree
#print axioms equation_eval

end
end Research6975.AxisProjection
end

section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 1500000

namespace Research6975.AxisProjection

noncomputable section

open K1_14 (Jet)
open K1_14_2 (Ambient toJet SeedField FibreRing)
open K1_14_2_2 (Active dual orderOn)
open K1_14_2_2_4_5 (PlaneSection PlaneIntersection RowIdeal)
open K1_14_3_4_4 (localColength)
open scoped BigOperators

private theorem minimal_after_slice {J I : Ideal Ambient}
    [Module.Finite SeedField (PlaneSection axisMap J)] (prime : I.IsPrime)
    (contains : J ≤ I) (survives : I.map axisMap ≠ ⊤) : I ∈ J.minimalPrimes := by
  refine ⟨⟨prime, contains⟩, ?_⟩
  intro H hH hHI
  have mapped : H.map axisMap ≤ I.map axisMap := Ideal.map_mono hHI
  have survivesH := ne_top_of_le_ne_top survives mapped
  obtain ⟨primeH, contractH⟩ := axis_prime_over H hH.1 survivesH
  have contractI := (axis_prime_over I prime survives).2
  have leJ : J.map axisMap ≤ H.map axisMap := Ideal.map_mono hH.2
  let : Module.Finite SeedField (PlaneSection axisMap H) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ SeedField leJ).toLinearMap
      (Ideal.Quotient.factor_surjective leJ)
  let : (H.map axisMap).IsPrime := primeH
  let : IsArtinianRing (PlaneSection axisMap H) := IsArtinianRing.of_finite SeedField _
  have maximal : (H.map axisMap).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have eq := maximal.eq_of_le survives mapped
  exact ((contractI.symm.trans (congrArg (Ideal.comap axisMap) eq.symm)).trans contractH).le

/-- The retained dual parent contributions in the axis plane fit within the
bidegree bound of the proper plane intersection. -/
theorem slice_mass {P Q : Jet}
    (proper : IsRelPrime (toJet P) (toJet Q))
    (S : Finset (PrimeSpectrum Ambient)) (m uP jP uQ jQ : ℕ) (positive : 0 < m)
    (capP : (axisMap (toJet P)).degreeOf 0 ≤ uP) (slopeP : (axisMap (toJet P)).degreeOf 1 ≤ jP)
    (capQ : (axisMap (toJet Q)).degreeOf 0 ≤ uQ) (slopeQ : (axisMap (toJet Q)).degreeOf 1 ≤ jQ)
    (on : ∀ I ∈ S, Active I.asIdeal ∧ dual I.asIdeal ∧ I.asIdeal.map axisMap ≠ ⊤ ∧
      orderOn I.asIdeal P m ∧ orderOn I.asIdeal Q m) :
    m^2 * (∑ I ∈ S, Module.finrank SeedField (PlaneSection axisMap I.asIdeal)) ≤
      uP*jQ + uQ*jP := by
  let J := RowIdeal P Q
  let ambientAlgebra : Algebra Ambient FibreRing := axisMap.toAlgebra
  let : Algebra Ambient FibreRing := ambientAlgebra
  let : Module Ambient FibreRing := @Algebra.toModule _ _ _ _ ambientAlgebra
  let : Module.Flat Ambient FibreRing := axis_flat
  obtain ⟨finite, bound⟩ := K1_14_2_2_4_5_4.proof SeedField _ _ uP jP uQ jQ
    (axis_relPrime proper) capP slopeP capQ slopeQ
  have mapJ : J.map axisMap = Ideal.span {axisMap (toJet P), axisMap (toJet Q)} := by
    change (Ideal.span {toJet P, toJet Q}).map axisMap = _
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  let : Module.Finite SeedField (PlaneSection axisMap J) := by
    change Module.Finite SeedField (FibreRing ⧸ J.map axisMap)
    rw [mapJ]
    exact finite
  have length_ge (I : PrimeSpectrum Ambient) (hI : I ∈ S) :
      ((m^2 : ℕ) : ℕ∞) ≤ localColength I J := by
    obtain ⟨a, d, _, p, q⟩ := on I hI
    have bound := K1_14_2_2_4_4.proof P Q I.asIdeal a m positive p q
    rw [ite_eq_left d] at bound
    exact bound
  have contains (I : PrimeSpectrum Ambient) (hI : I ∈ S) : J ≤ I.asIdeal := by
    by_contra absent
    have h := length_ge I hI
    rw [K1_14_3_4_4.localColength_eq_zero_of_not_le absent] at h
    exact (Nat.pow_pos positive).not_ge (ENat.natCast_le_natCast.mp
      (show ((m^2 : ℕ) : ℕ∞) ≤ (0 : ℕ) from h))
  have minimal (I : PrimeSpectrum Ambient) (hI : I ∈ S) : I.asIdeal ∈ J.minimalPrimes :=
    minimal_after_slice I.isPrime (contains I hI) (on I hI).2.2.1
  have weighted := K1_14_3_4_4.weighted_lengths (S := FibreRing) (k := SeedField)
    J S minimal J le_rfl
  change (∑ I ∈ S, localColength I J * Module.length SeedField (PlaneSection axisMap I.asIdeal)) ≤
    Module.length SeedField (PlaneSection axisMap J) at weighted
  rw [Module.length_eq_finrank] at weighted
  have lower : (∑ I ∈ S, ((m^2 : ℕ) : ℕ∞) *
      (Module.finrank SeedField (PlaneSection axisMap I.asIdeal) : ℕ∞)) ≤
      (Module.finrank SeedField (PlaneSection axisMap J) : ℕ∞) := by
    refine (Finset.sum_le_sum fun I hI => ?_).trans weighted
    have leI := Ideal.map_mono (f := axisMap) (contains I hI)
    let : Module.Finite SeedField (PlaneSection axisMap I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.factorₐ SeedField leI).toLinearMap
        (Ideal.Quotient.factor_surjective leI)
    rw [Module.length_eq_finrank]
    exact mul_le_mul_left (length_ge I hI) _
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_mul] at lower
  refine (ENat.natCast_le_natCast.mp lower).trans ?_
  change Module.finrank SeedField (FibreRing ⧸ J.map axisMap) ≤ _
  rw [mapJ]
  exact bound

#print axioms slice_mass

end
end Research6975.AxisProjection
end

section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Research6975.AxisProjection

open K1_14 (Equation Jet)
open K1_14_3 (ProjectedProduct Surface)

private theorem projected_divides_of_member {S : Finset Surface} {H D : Equation}
    (product : ProjectedProduct S H) (vanishes : ∀ q ∈ S, Polynomial.C D ∈ q.asIdeal) :
    H ∣ D := by
  by_cases zero : D = 0
  · simp [zero]
  have order : ∀ q ∈ S, K1_14_3.OrderAt q (Polynomial.C D) 1 := by
    intro q hq y v point
    have mem := vanishes q hq
    rw [← point, RingHom.mem_ker] at mem
    have root : (D.map K1_14_3.seedGeneric).eval y = 0 := by
      simpa only [K1_14_3.seedFibreEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval_map] using mem
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr root
    simp only [K1_14_3.fibreRow, Polynomial.map_C, Polynomial.coe_mapRingHom]
    rw [pow_one (K1_14_3.fibrePoint y v), hg, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have divides := product.divides_leading (Polynomial.C D) 1 (Polynomial.C_ne_zero.mpr zero) order
  simpa only [Polynomial.natDegree_C, Nat.sub_zero, pow_one, Polynomial.leadingCoeff_C] using divides

/-- Every nonunit factor of the actual projected product belongs to the
prime ideal of at least one retained parent. -/
theorem factor_has_parent {S : Finset Surface} {f g : Equation}
    (product : ProjectedProduct S f) (divides : g ∣ f) (nonunit : ¬ IsUnit g) :
    ∃ q ∈ S, (Polynomial.C g : Jet) ∈ q.asIdeal := by
  classical
  by_contra absent
  obtain ⟨d, eq⟩ := divides
  have d_mem : ∀ q ∈ S, (Polynomial.C d : Jet) ∈ q.asIdeal := by
    intro q hq
    have h := product.vanishes q hq
    rw [eq, map_mul] at h
    exact (q.isPrime.mem_or_mem h).resolve_left (fun hg => absent ⟨q, hq, hg⟩)
  obtain ⟨e, he⟩ := projected_divides_of_member product d_mem
  have nd : d ≠ 0 := by
    intro zero
    exact product.primitive.ne_zero (by simpa [zero] using eq)
  have cancel : d * 1 = d * (g * e) := by
    calc
      d * 1 = d := mul_one d
      _ = f * e := he
      _ = d * (g * e) := by rw [eq, mul_comm g d, mul_assoc]
  have inverse : g * e = 1 := (mul_left_cancel₀ nd cancel).symm
  exact nonunit ⟨⟨g, e, inverse, by rw [mul_comm, inverse]⟩, rfl⟩

#print axioms factor_has_parent

end Research6975.AxisProjection
end

section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 2000000

namespace Research6975.AxisProjection

noncomputable section

open K1_14 (Equation Jet Seeds)
open K1_14_2 (Ambient FibreRing SeedField toJet)
open K1_14_2_2 (Active dual orderOn)
open K1_14_2_2_4_1 (ambientToJet toJet_equiv)
open K1_14_2_2_4_5 (PlaneSection RowIdeal)
open K1_14_3 (ProjectedProduct Surface)
open Polynomial
open scoped BigOperators nonZeroDivisors

def ambientPoint : Surface ↪ PrimeSpectrum Ambient :=
  ⟨PrimeSpectrum.comap ambientToJet.toRingHom,
    PrimeSpectrum.comap_injective_of_surjective _ ambientToJet.surjective⟩

theorem ambient_mem (q : Surface) (R : Jet) :
    toJet R ∈ (ambientPoint q).asIdeal ↔ R ∈ q.asIdeal := by
  change ambientToJet (toJet R) ∈ q.asIdeal ↔ _
  rw [toJet_equiv]
  exact Iff.of_eq (congrArg (fun x => x ∈ q.asIdeal) (ambientToJet.apply_symm_apply R))

private theorem line_eval (I : Ideal Ambient) (g : Polynomial SeedField) :
    Ideal.Quotient.mk (I.map axisMap) (axisLine g) =
      aeval (Ideal.Quotient.mk (I.map axisMap) (MvPolynomial.X 0)) g := by
  let ev := (Ideal.Quotient.mk (I.map axisMap)).comp axisLine
  let target := (aeval (R := SeedField)
    (Ideal.Quotient.mk (I.map axisMap) (MvPolynomial.X 0))).toRingHom
  have eq : ev = target := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ev, target, axisLine]
      rfl
    · simp [ev, target, axisLine]
  exact DFunLike.congr_fun eq g

private theorem surviving_relation (I : Ideal Ambient) (prime : I.IsPrime)
    (survives : I.map axisMap ≠ ⊤) (finite : Module.Finite SeedField (PlaneSection axisMap I)) :
    ∃ d : Equation, d ≠ 0 ∧ toJet (C d) ∈ I ∧
      KoalaRect.axisDegree d 1 ≤ Module.finrank SeedField (PlaneSection axisMap I) := by
  let : Module.Finite SeedField (PlaneSection axisMap I) := finite
  let x : PlaneSection axisMap I := Ideal.Quotient.mk (I.map axisMap) (MvPolynomial.X 0)
  let g : Polynomial SeedField := minpoly SeedField x
  let d : Equation := equationSplit.symm (IsLocalization.integerNormalization
    (nonZeroDivisors Seeds) g)
  obtain ⟨a, ha, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Seeds) g
  have rep : axisEquation d = C (algebraMap Seeds SeedField a) * g := by
    change (equationSplit (equationSplit.symm _)).map _ = _
    rw [RingEquiv.apply_symm_apply]
    simpa only [Algebra.smul_def, Polynomial.algebraMap_apply] using e
  have a_ne : algebraMap Seeds SeedField a ≠ 0 := fun zero =>
    nonZeroDivisors.ne_zero ha
      (IsFractionRing.injective Seeds SeedField (zero.trans (map_zero _).symm))
  have g_ne : g ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite SeedField x)
  have nd : d ≠ 0 := fun zero => (mul_ne_zero (C_ne_zero.mpr a_ne) g_ne) (by
    rw [← rep, zero, map_zero])
  refine ⟨d, nd, ?_, ?_⟩
  · have mapped : axisMap (toJet (C d)) ∈ I.map axisMap := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← equation_eval, rep, line_eval, map_mul]
      change _ * aeval x g = 0
      rw [minpoly.aeval, mul_zero]
    rw [← (axis_prime_over I prime survives).2, Ideal.mem_comap]
    exact mapped
  · rw [← equation_axis_degree, rep, Polynomial.natDegree_C_mul a_ne]
    exact minpoly.natDegree_le x

private theorem killed_relation (I : Ideal Ambient) (killed : I.map axisMap = ⊤) :
    ∃ d : Equation, d ≠ 0 ∧ toJet (C d) ∈ I ∧ KoalaRect.axisDegree d 1 = 0 := by
  obtain ⟨a, ha, c, nc, image⟩ := axis_killed_denominator I killed
  let d : Equation := equationSplit.symm (C c)
  have rep : axisEquation d = C (algebraMap Seeds SeedField c) := by
    change (equationSplit (equationSplit.symm _)).map _ = _
    rw [RingEquiv.apply_symm_apply, Polynomial.map_C]
  have eq : toJet (C d) = a := by
    apply axis_injective
    rw [← equation_eval, rep, image]
    simp [axisLine]
  have nd : d ≠ 0 := by
    intro h
    have h' := congrArg equationSplit h
    change equationSplit (equationSplit.symm (C c)) = equationSplit 0 at h'
    rw [RingEquiv.apply_symm_apply, map_zero] at h'
    exact nc (Polynomial.C_eq_zero.mp h')
  refine ⟨d, nd, eq.symm ▸ ha, ?_⟩
  rw [← equation_axis_degree, rep, natDegree_C]

private theorem parent_relation (q : Surface)
    (finite : Module.Finite SeedField (PlaneSection axisMap (ambientPoint q).asIdeal)) :
    ∃ d : Equation, d ≠ 0 ∧ C d ∈ q.asIdeal ∧ KoalaRect.axisDegree d 1 ≤
      Module.finrank SeedField (PlaneSection axisMap (ambientPoint q).asIdeal) := by
  let I := (ambientPoint q).asIdeal
  by_cases top : I.map axisMap = ⊤
  · obtain ⟨d, nd, hd, zero⟩ := killed_relation I top
    exact ⟨d, nd, (ambient_mem q (C d)).mp hd, zero ▸ Nat.zero_le _⟩
  · obtain ⟨d, nd, hd, deg⟩ := surviving_relation I (ambientPoint q).isPrime top finite
    exact ⟨d, nd, (ambient_mem q (C d)).mp hd, deg⟩

/-- The actual projected product divides the product of the lifted
annihilating polynomials. Killed parents contribute a parameter-only factor. -/
theorem projected_degree_le_slice {S : Finset Surface} {f : Equation}
    (projected : ProjectedProduct S f)
    (finite : ∀ q ∈ S, Module.Finite SeedField (PlaneSection axisMap (ambientPoint q).asIdeal)) :
    KoalaRect.axisDegree f 1 ≤
      ∑ q ∈ S, Module.finrank SeedField (PlaneSection axisMap (ambientPoint q).asIdeal) := by
  classical
  choose d nd own cap using fun q : ↥S => parent_relation q.val (finite q.val q.property)
  let h : Equation := ∏ q ∈ S.attach, d q
  have nh : h ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => nd q)
  have divides : f ∣ h := by
    apply projected_divides_of_member projected
    intro q hq
    let q' : ↥S := ⟨q, hq⟩
    have div : d q' ∣ h := Finset.dvd_prod_of_mem d (Finset.mem_attach _ q')
    obtain ⟨a, ha⟩ := div
    rw [ha, map_mul, mul_comm]
    exact q.asIdeal.mul_mem_left _ (own q')
  rw [← equation_axis_degree]
  have nt : axisEquation h ≠ 0 := by
    change (equationSplit h).map (algebraMap Seeds SeedField) ≠ 0
    apply (Polynomial.map_ne_zero_iff (IsFractionRing.injective Seeds SeedField)).mpr
    intro zero
    exact nh (equationSplit.injective (zero.trans (map_zero equationSplit).symm))
  refine (natDegree_le_of_dvd (map_dvd axisEquation divides) nt).trans ?_
  rw [show h = ∏ q ∈ S.attach, d q from rfl, map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [← Finset.sum_attach S (fun q => Module.finrank SeedField (PlaneSection axisMap
    (ambientPoint q).asIdeal))]
  exact Finset.sum_le_sum fun q _ => (equation_axis_degree _).trans_le (cap q)

private theorem product_axis_relation {S : Finset Surface}
    (finite : ∀ q ∈ S, Module.Finite SeedField (PlaneSection axisMap (ambientPoint q).asIdeal)) :
    ∃ h : Equation, h ≠ 0 ∧ (∀ q ∈ S, Polynomial.C h ∈ q.asIdeal) ∧
      KoalaRect.axisDegree h 1 ≤
        ∑ q ∈ S, Module.finrank SeedField (PlaneSection axisMap (ambientPoint q).asIdeal) := by
  classical
  choose d nd own cap using fun q : ↥S => parent_relation q.val (finite q.val q.property)
  let h : Equation := ∏ q ∈ S.attach, d q
  have nh : h ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => nd q)
  refine ⟨h, nh, ?_, ?_⟩
  · intro q hq
    let q' : ↥S := ⟨q, hq⟩
    have div : d q' ∣ h := Finset.dvd_prod_of_mem d (Finset.mem_attach _ q')
    obtain ⟨a, ha⟩ := div
    rw [ha, map_mul, mul_comm]
    exact q.asIdeal.mul_mem_left _ (own q')
  rw [← equation_axis_degree]
  rw [show h = ∏ q ∈ S.attach, d q from rfl, map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [← Finset.sum_attach S (fun q => Module.finrank SeedField (PlaneSection axisMap
    (ambientPoint q).asIdeal))]
  exact Finset.sum_le_sum fun q _ => (equation_axis_degree _).trans_le (cap q)

private theorem rowIdeal_le {P Q : Jet} {I : PrimeSpectrum Ambient} {m : ℕ} (positive : 0 < m)
    (a : Active I.asIdeal) (d : dual I.asIdeal) (p : orderOn I.asIdeal P m)
    (q : orderOn I.asIdeal Q m) : RowIdeal P Q ≤ I.asIdeal := by
  by_contra absent
  have h := K1_14_2_2_4_4.proof P Q I.asIdeal a m positive p q
  rw [ite_eq_left d] at h
  have h' : ((m^2 : ℕ) : ℕ∞) ≤ K1_14_3_4_4.localColength I (RowIdeal P Q) := h
  rw [K1_14_3_4_4.localColength_eq_zero_of_not_le absent] at h'
  exact (Nat.pow_pos positive).not_ge (ENat.natCast_le_natCast.mp
    (show ((m^2 : ℕ) : ℕ∞) ≤ (0 : ℕ) from h'))

/-- A common equation for the dual parents of two coprime rows, with the
degree in seed coordinate 1 controlled by the sliced intersection. -/
theorem exists_axis_relation {S : Finset Surface} {P Q : Jet}
    (rel : IsRelPrime (toJet P) (toJet Q))
    (m uP jP uQ jQ : ℕ) (positive : 0 < m)
    (aP : (axisMap (toJet P)).degreeOf 0 ≤ uP) (sP : (axisMap (toJet P)).degreeOf 1 ≤ jP)
    (aQ : (axisMap (toJet Q)).degreeOf 0 ≤ uQ) (sQ : (axisMap (toJet Q)).degreeOf 1 ≤ jQ)
    (on : ∀ q ∈ S, Active (ambientPoint q).asIdeal ∧ dual (ambientPoint q).asIdeal ∧
      orderOn (ambientPoint q).asIdeal P m ∧ orderOn (ambientPoint q).asIdeal Q m) :
    ∃ d : Equation, d ≠ 0 ∧ (∀ q ∈ S, Polynomial.C d ∈ q.asIdeal) ∧
      m^2 * KoalaRect.axisDegree d 1 ≤ uP*jQ + uQ*jP := by
  classical
  have finite := (K1_14_2_2_4_5_4.proof SeedField _ _ uP jP uQ jQ (axis_relPrime rel)
    aP sP aQ sQ).1
  let J := RowIdeal P Q
  let : Module.Finite SeedField (PlaneSection axisMap J) := by
    change Module.Finite SeedField (FibreRing ⧸ (Ideal.span {toJet P, toJet Q}).map axisMap)
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    exact finite
  have parentFinite (q : Surface) (hq : q ∈ S) :
      Module.Finite SeedField (PlaneSection axisMap (ambientPoint q).asIdeal) := by
    obtain ⟨a,d,p,qord⟩ := on q hq
    have le := Ideal.map_mono (f := axisMap) (rowIdeal_le positive a d p qord)
    exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ SeedField le).toLinearMap
      (Ideal.Quotient.factor_surjective le)
  let T := S.filter fun q => (ambientPoint q).asIdeal.map axisMap ≠ ⊤
  have sum_eq :
      (∑ q ∈ T, Module.finrank SeedField (PlaneSection axisMap (ambientPoint q).asIdeal)) =
        ∑ q ∈ S, Module.finrank SeedField (PlaneSection axisMap (ambientPoint q).asIdeal) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs with live
    · rfl
    · let : Subsingleton (PlaneSection axisMap (ambientPoint q).asIdeal) :=
        Ideal.Quotient.subsingleton_iff.mpr (not_not.mp live)
      exact (Module.finrank_eq_zero_of_subsingleton SeedField _).symm
  have invoice := slice_mass rel (T.map ambientPoint) m uP jP uQ jQ positive aP sP aQ sQ (by
    intro I hI
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hI
    obtain ⟨hS, live⟩ := Finset.mem_filter.mp hq
    obtain ⟨a,d,p,qord⟩ := on q hS
    exact ⟨a,d,live,p,qord⟩)
  rw [Finset.sum_map, sum_eq] at invoice
  obtain ⟨d, nd, vanishes, cap⟩ := product_axis_relation parentFinite
  exact ⟨d, nd, vanishes, (Nat.mul_le_mul_left _ cap).trans invoice⟩

#print axioms projected_degree_le_slice
#print axioms exists_axis_relation

end
end Research6975.AxisProjection
end

end Merged_CP_AxisBase

-- merge9 module CP_SharedAxis
section Merged_CP_SharedAxis

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Checkpoint.SharedAxis
noncomputable section
open Finset Polynomial
open K1_14 (Jet Seeds Equation Shape)
open K1_14_2 (toJet)
open K1_14_2_2 (Active dual orderOn fixedIncl fixedOn FixedPart RowCaps)
open K1_14_2_2_4 (HighOn cancel_fixed)
open K1_14_3 (Surface ProjectedProduct fibreRow fibrePoint OnSeedFibre OrderAt)
open Research6975.AxisProjection
open scoped Classical

private abbrev plane := axisMap.comp toJet

private theorem plane_inj : Function.Injective plane := by
  apply axis_injective.comp
  rw [K1_14_2_2_4_1.toJet_equiv]
  exact K1_14_2_2_4_1.ambientToJet.symm.injective

private theorem plane_ne {P : Jet} (nz : P≠0) : plane P≠0 :=
  (map_ne_zero_iff plane plane_inj).mpr nz

private theorem line_degree (g : Polynomial K1_14_2.SeedField) :
    (axisLine g).degreeOf 0 = g.natDegree := by
  let eq := MvPolynomial.finSuccEquiv K1_14_2.SeedField 1
  have comp : eq.toRingEquiv.toRingHom.comp axisLine = Polynomial.mapRingHom MvPolynomial.C := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [eq, axisLine,MvPolynomial.finSuccEquiv_apply]
    · simp [eq, axisLine, MvPolynomial.finSuccEquiv_X_zero]
  rw [←MvPolynomial.natDegree_finSuccEquiv]
  change ((eq.toRingEquiv.toRingHom.comp axisLine) g).natDegree = _
  rw [comp]
  exact Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _) g

private theorem ordinary_degree (H : Equation) :
    (plane (C H)).degreeOf 0 = KoalaRect.axisDegree H 1 := by
  change (axisMap (toJet (C H))).degreeOf 0 = _
  rw [←equation_eval,line_degree,equation_axis_degree]

/-- Dividing out the ordinary gcd spends its full degree in seed 1 on
each row. Other factors can only decrease the residual's degree. -/
private theorem residual_degree {P A R : Jet} {H : Equation} (nz : P≠0)
    (eq : P=A*(C H*R)) {u : ℕ} (bound : (plane P).degreeOf 0 ≤ u) :
    KoalaRect.axisDegree H 1 + (plane R).degreeOf 0 ≤ u := by
  have all := eq ▸ nz
  have hn := right_ne_zero_of_mul all
  have ha := plane_ne (left_ne_zero_of_mul all)
  have hh := plane_ne (left_ne_zero_of_mul hn)
  have hr := plane_ne (right_ne_zero_of_mul hn)
  rw [eq,map_mul,map_mul,MvPolynomial.degreeOf_mul_eq ha (mul_ne_zero hh hr),
      MvPolynomial.degreeOf_mul_eq hh hr,ordinary_degree] at bound
  omega

private theorem fibre_member {q : Surface} {g : Equation} (mem : C g ∈ q.asIdeal)
    {y v} (point : OnSeedFibre q y v) : fibreRow (C g) ∈ fibrePoint y v := by
  rw [K1_14_3_4_3.fibrePoint_eq_ker,RingHom.mem_ker]
  rw [←point,RingHom.mem_ker] at mem
  simpa [K1_14_3_4_3.fibreEvaluation,K1_14_3.seedFibreEval,fibreRow,Polynomial.eval_map] using mem

private theorem power_factor_mem {R : Type*} [CommRing R] {I : Ideal R} {g y : R} {r : ℕ}
    (hg : g∈I) (factor : g^r∣y) : y∈I^r := by
  obtain ⟨a,rfl⟩ := factor
  exact (I^r).mul_mem_right _ (Ideal.pow_mem_pow hg r)

private theorem order_from_power {q : Surface} {g D : Equation} {r : ℕ}
    (mem : C g ∈ q.asIdeal) (dvd : g^r ∣ D) : OrderAt q (C D) r := by
  obtain ⟨a,rfl⟩ := dvd
  intro y v point
  apply power_factor_mem (fibre_member mem point)
  exact ⟨fibreRow (C a), by simp only [fibreRow,map_mul,map_pow,Polynomial.map_mul,Polynomial.map_pow]⟩

/-- A single relation on the low-order parents accounts for all parents
after multiplication by the original gcd. The high-order parents consume
only its axis degree divided by the threshold. -/
theorem divides_across_orders {S : Finset Surface} {f H d : Equation} {r : ℕ}
    (prod : ProjectedProduct S f) (hn : H≠0) (dn : d≠0)
    (low : ∀ q∈S, ¬HighOn H r (ambientPoint q).asIdeal → C d∈q.asIdeal) :
    f^r ∣ H*d^r := by
  let D := H*d^r
  have nz : D ≠ 0 := mul_ne_zero hn (pow_ne_zero _ dn)
  have cover (q : Surface) (hq : q∈S) : OrderAt q (C D) r := by
    by_cases above : HighOn H r (ambientPoint q).asIdeal
    · obtain ⟨g,_,_,power,mem⟩ := above
      apply order_from_power ((ambient_mem q (C g)).mp mem)
      exact power.trans (dvd_mul_right _ _)
    · exact order_from_power (low q hq above) (dvd_mul_left _ _)
  simpa only [natDegree_C,Nat.sub_zero,leadingCoeff_C] using
    prod.divides_leading (C D) r (C_ne_zero.mpr nz) cover

private theorem axis_le_of_dvd {a b : Equation} (nz : b≠0) (ab : a∣b) :
    KoalaRect.axisDegree a 1 ≤ KoalaRect.axisDegree b 1 := by
  obtain ⟨c,eq⟩ := ab
  have live := eq ▸ nz
  rw [eq,KoalaRect.axisDegree_mul (left_ne_zero_of_mul live) (right_ne_zero_of_mul live)]
  omega

/-- Directional projection for the actual no-moving-common stage, including
nonconstant ordinary gcds. A fixed part has already been identified for each
row, and the surviving parents are exactly the clean, dual population. -/
theorem projected_bound {S : Finset Surface} {f : Equation} {P Q : Jet} {s t : Shape}
    (prod : ProjectedProduct S f) (pn : P≠0) (qn : Q≠0)
    (rp : RowCaps P s) (rq : RowCaps Q t) (noMoving : K1_14_3.NoMovingCommon P Q)
    (A : FixedPart P s) (B : FixedPart Q t)
    (charU : s.U<K1.p) (charB : s.B<K1.p) {u v m r : ℕ}
    (pAxis : (axisMap (toJet P)).degreeOf 0 ≤ u)
    (qAxis : (axisMap (toJet Q)).degreeOf 0 ≤ v) (hr : 0<r) (hm : r≤m)
    (on : ∀ q∈S, let I := (ambientPoint q).asIdeal
      Active I ∧ dual I ∧ ¬fixedOn A.equation I ∧ ¬fixedOn B.equation I ∧
      orderOn I P m ∧ orderOn I Q m)
    (slope_room : (m+1-r)^2 ≤ r*(s.J+t.J)) :
    (m+1-r)^2*KoalaRect.axisDegree f 1 ≤ u*t.J+v*s.J := by
  obtain ⟨G⟩ := P0_10R_2.sharedGcd A B pn qn rp rq noMoving
  let n := m+1-r
  let x := KoalaRect.axisDegree G.ordinary 1
  have hp := residual_degree pn G.left_factor pAxis
  have hq := residual_degree qn G.right_factor qAxis
  change x+(plane G.left).degreeOf 0 ≤ u at hp
  change x+(plane G.right).degreeOf 0 ≤ v at hq
  have leading (z : Jet) (live : z≠0) :
      (z.coeff z.natDegree).coeff z.leadingCoeff.natDegree ≠ 0 := by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr live)
  have jleft : (plane G.left).degreeOf 1 ≤ s.J := by
    apply (slope_degree_le G.left).trans
    have cap := G.left_caps G.left.natDegree G.left.leadingCoeff.natDegree
      (leading G.left G.left_ne)
    exact cap.2.1.trans (min_le_left ..)
  have jright : (plane G.right).degreeOf 1 ≤ t.J := by
    apply (slope_degree_le G.right).trans
    have cap := G.right_caps G.right.natDegree G.right.leadingCoeff.natDegree
      (leading G.right G.right_ne)
    exact cap.2.1.trans (min_le_left ..)
  let L := S.filter fun q => ¬HighOn G.ordinary r (ambientPoint q).asIdeal
  have cancel : K1_14_2_2_4.c3 :=
    K1_14_2_2_4_3.of_children K1_14_2_2_4_3_1.proof K1_14_2_2_4_3_2.proof
  have low (q : Surface) (hl : q∈L) :
      let I := (ambientPoint q).asIdeal
      Active I ∧ dual I ∧ orderOn I G.left n ∧ orderOn I G.right n := by
    obtain ⟨hq,miss⟩ := mem_filter.mp hl
    obtain ⟨active,dualI,cf,cg,op,oq⟩ := on q hq
    rw [G.left_factor] at op
    rw [G.right_factor] at oq
    have applyCancel := cancel G.ordinary
    exact ⟨active,dualI,
      applyCancel G.left _ m r G.ordinary_ne (G.seed_le.trans_lt charU)
        (G.ordinate_le.trans_lt charB) active hr hm miss (cancel_fixed active.prime _ _ m cf op),
      applyCancel G.right _ m r G.ordinary_ne (G.seed_le.trans_lt charU)
        (G.ordinate_le.trans_lt charB) active hr hm miss (cancel_fixed active.prime _ _ m cg oq)⟩
  have positive : 0<n := by dsimp [n]; omega
  obtain ⟨d,dn,vanish,price⟩ := exists_axis_relation G.relativelyPrime n (u-x) s.J (v-x) t.J
    positive (by change (plane G.left).degreeOf 0 ≤ u-x; omega) jleft
    (by change (plane G.right).degreeOf 0 ≤ v-x; omega) jright low
  have div := divides_across_orders prod G.ordinary_ne dn
    (fun q hS hx => vanish q (mem_filter.mpr ⟨hS,hx⟩))
  have degrees := axis_le_of_dvd (mul_ne_zero G.ordinary_ne (pow_ne_zero r dn)) div
  rw [KoalaRect.axisDegree_pow prod.primitive.ne_zero,
      KoalaRect.axisDegree_mul G.ordinary_ne (pow_ne_zero r dn),KoalaRect.axisDegree_pow dn] at degrees
  change r*KoalaRect.axisDegree f 1 ≤ x+r*KoalaRect.axisDegree d 1 at degrees
  have hu : u-x+x=u := Nat.sub_add_cancel (by omega)
  have hv : v-x+x=v := Nat.sub_add_cancel (by omega)
  change n^2 ≤ r*(s.J+t.J) at slope_room
  change n^2*KoalaRect.axisDegree f 1 ≤ _
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    r*(n^2*KoalaRect.axisDegree f 1) = n^2*(r*KoalaRect.axisDegree f 1) := by ring
    _ ≤ n^2*(x+r*KoalaRect.axisDegree d 1) := Nat.mul_le_mul_left _ degrees
    _ = n^2*x + r*(n^2*KoalaRect.axisDegree d 1) := by ring
    _ ≤ (r*(s.J+t.J))*x + r*((u-x)*t.J+(v-x)*s.J) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ slope_room) (Nat.mul_le_mul_left _ price)
    _ = r*(u*t.J+v*s.J) := by
      conv_rhs => rw [←hu,←hv]
      ring

#print axioms divides_across_orders
#print axioms projected_bound

/-- The reserve-65 stage uses a free row with slope degree at most 240
and six copies of a helper with slope degree at most 143. Both raw rows
may be restricted to rectangles before the free row is stripped. -/
theorem stage_3217 {S : Finset Surface} {f : Equation} {raw head P : Jet} {s t : Shape}
    (projected : ProjectedProduct S f) (free_ne : raw≠0) (head_ne : head≠0)
    (from_free : P∣raw) (free_axis : RowAxisBound raw 5448) (head_axis : RowAxisBound head 5621)
    (free_caps : RowCaps P s) (head_caps : RowCaps (head^6) t)
    (free_slope : s.J=240) (head_slope : t.J=858)
    (noMoving : K1_14_3.NoMovingCommon P (head^6))
    (A : FixedPart P s) (B : FixedPart (head^6) t) (charU : s.U<K1.p) (charB : s.B<K1.p)
    (survives : ∀ q∈S, let I := (ambientPoint q).asIdeal
      Active I ∧ dual I ∧ ¬fixedOn A.equation I ∧ ¬fixedOn B.equation I ∧
      orderOn I P 66 ∧ orderOn I (head^6) 66) :
    KoalaRect.axisDegree f 1 ≤ 3217 := by
  obtain ⟨k,eq⟩ := from_free
  have nz := eq ▸ free_ne
  have pn := left_ne_zero_of_mul nz
  have width := axis_degree_le free_axis
  change (plane raw).degreeOf 0 ≤ 5448 at width
  rw [eq,map_mul,MvPolynomial.degreeOf_mul_eq (plane_ne pn) (plane_ne (right_ne_zero_of_mul nz))] at width
  have wp : (plane P).degreeOf 0 ≤ 5448 := by omega
  have wh : (plane (head^6)).degreeOf 0 ≤ 33726 := by
    rw [map_pow,MvPolynomial.degreeOf_pow_eq _ _ _ (plane_ne head_ne)]
    have := axis_degree_le head_axis
    change (plane head).degreeOf 0 ≤ 5621 at this
    omega
  have invoice := projected_bound (m:=66) (r:=4) projected pn (pow_ne_zero _ head_ne)
    free_caps head_caps noMoving A B charU charB wp wh (by decide) (by decide) survives
    (by rw [free_slope,head_slope]; decide)
  rw [free_slope,head_slope] at invoice
  omega

#print axioms stage_3217
end
end Checkpoint.SharedAxis

end Merged_CP_SharedAxis

-- merge9 module CP_Batch_CubicHelperFree_1e15e2c3575bdc46
section Merged_CP_Batch_CubicHelperFree_1e15e2c3575bdc46

/- Transported from Checkpoint.CubicHelperFree. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
namespace Checkpoint.CubicHelperFree
noncomputable section
open K1 (I p)
open K1_14 (Shape Jet L Equation)
open K1_14_1 (CRTLift PoleData evaluated)
open K1_14_2_2 (Active dual orderOn fixedOn FixedPart RowCaps)
open K1_14_2_2_2_1 (jetDegree)
open K1_14_3 (Surface ProjectedProduct)
open Research6966
open Research6975.AxisProjection (ambientPoint RowAxisBound)
open Lower6960.PrefixRows (Common Prepared)
open HelperWindowIntervals (cutoff)
open scoped Classical

structure FreeRow where
  shape : Shape
  reserve : ℕ
  nodes : ℕ
  moment : ℕ

def bank : Fin 24 → FreeRow := ![
  ⟨⟨110,152,34,1590⟩,0,42443735040,15833621⟩,
  ⟨⟨121,168,37,1715⟩,1,55834050560,23234370⟩,
  ⟨⟨134,186,41,1808⟩,2,75585814528,34768135⟩,
  ⟨⟨140,194,43,2037⟩,3,86317203456,41244492⟩,
  ⟨⟨155,215,48,2076⟩,4,117480882176,62302656⟩,
  ⟨⟨163,226,50,2275⟩,5,135467106304,75401397⟩,
  ⟨⟨179,248,55,2667⟩,7,179170181120,109182131⟩,
  ⟨⟨207,287,64,3155⟩,10,277400780800,195767582⟩,
  ⟨⟨252,350,78,4045⟩,15,498909577216,430562752⟩,
  ⟨⟨278,386,86,6871⟩,21,668383313920,635434987⟩,
  ⟨⟨292,405,91,3310⟩,15,778203299840,774338701⟩,
  ⟨⟨322,445,100,18955⟩,30,1039283781632,1126677677⟩,
  ⟨⟨355,493,110,3506⟩,18,1388458803200,1684934180⟩,
  ⟨⟨391,543,121,3876⟩,21,1851125137408,2473390298⟩,
  ⟨⟨391,543,121,31896⟩,40,1851125137408,2473390298⟩,
  ⟨⟨431,597,134,5618⟩,30,2485282406400,3629263779⟩,
  ⟨⟨453,628,140,5333⟩,30,2871145529344,4417512442⟩,
  ⟨⟨578,801,179,59054⟩,65,5960061419520,11680096855⟩,
  ⟨⟨578,802,179,6481⟩,40,5960061419520,11727065005⟩,
  ⟨⟨738,1025,235,5933⟩,40,12646860980224,31873482306⟩,
  ⟨⟨775,1076,240,10896⟩,65,14337321205760,37877579900⟩,
  ⟨⟨813,1129,259,10199⟩,65,16903794851840,46902113082⟩,
  ⟨⟨897,1246,286,11916⟩,75,22705645813760,69563286858⟩,
  ⟨⟨941,1307,292,11282⟩,75,25676594544640,82450421965⟩]

def box (i : Fin 24) : Fin 2→ℕ := ![(bank i).shape.U-(bank i).shape.U/2,(bank i).shape.U/2]
abbrev top (i : Fin 24) (h : ℕ) := cutoff (bank i).shape 179720 h (bank i).reserve
def copies (i : Fin 24) := ((bank i).reserve+11)/11

private theorem ranks (i : Fin 24) : P1_7_1.nodeRows (bank i).shape=(bank i).nodes ∧
    P1_7_1.groupedPoleMoment (bank i).shape.B (bank i).shape.J≤(bank i).moment := by
  constructor
  · have calcRank := P1_7_1_2.six_nodeRows (bank i).shape (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have ar : 262144*P1_7_1_2.sixPerNode ((bank i).shape.m-2*(bank i).shape.J) (bank i).shape.J =
        6*(bank i).nodes := by fin_cases i <;> decide +kernel
    omega
  · apply ZPoleFast.certified_of_fast <;> fin_cases i <;> decide +kernel

private def ready (i : Fin 24) (h : ℕ) : Prop :=
  let s := (bank i).shape
  s.B*(131071-h)<top i h ∧ KoalaRect.rectDebit h (bank i).nodes (bank i).moment (box i) <
    KoalaRect.area (box i)*HelperWindowPrefix.volume (top i h) s.B s.J (131071-h)
private instance (i : Fin 24) (h : ℕ) : Decidable (ready i h) := by unfold ready; infer_instance

private theorem covered (i : Fin 24) (h : ℕ) (lo : 2295≤h) (hi : h≤2328) : ready i h := by
  have all : ∀ i : Fin 24, ∀ k : Fin 34, ready i (2295+k.val) := by decide +kernel
  simpa only [Nat.add_sub_of_le lo] using all i ⟨h-2295,by omega⟩

theorem free_exists {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) (i : Fin 24) :
    ∃ P ∈ KoalaRect.rectEvaluated crt word (bank i).shape (top i h-1) (box i),P≠0 := by
  obtain ⟨wide,pos⟩ := covered i h lo hi
  have narrow : (bank i).shape.J < 131071-h := by
    have b : (bank i).shape.J≤292 := by fin_cases i <;> decide
    omega
  rw [HelperWindowPrefix.volume_eq_shapeSum _ _ _ narrow] at pos
  exact LightRows.rect_nonzero (by omega) (by omega) crt word _ _ (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (Nat.zero_lt_of_lt wide) wide.le (ranks i).1.le (ranks i).2
    (by simpa only [Nat.mul_comm (131071-h)] using pos)


#print axioms free_exists
end
end Checkpoint.CubicHelperFree

end PackedOriginalSource

/- Transported from Checkpoint.StageSources. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace Checkpoint.StageSources
noncomputable section
open K1 (I p)
open K1_14 (Shape Jet L Equation)
open K1_14_1 (CRTLift PoleData evaluated)
open K1_14_2_2 (Active dual orderOn fixedOn FixedPart RowCaps)
open K1_14_2_2_2_1 (jetDegree)
open K1_14_3 (Surface ProjectedProduct)
open Research6966
open Research6975.AxisProjection (ambientPoint RowAxisBound)
open Lower6960.PrefixRows (Common Prepared)
open HelperWindowIntervals (cutoff)
open scoped Classical

structure FreeRow where
  shape : Shape
  reserve : ℕ
  nodes : ℕ
  moment : ℕ

def bank : Fin 18 → FreeRow := ![
  ⟨⟨110,152,34,1590⟩,0,42443735040,15833621⟩,
  ⟨⟨121,168,37,1715⟩,1,55834050560,23234370⟩,
  ⟨⟨127,176,39,1961⟩,2,64644710400,28054113⟩,
  ⟨⟨140,194,43,2037⟩,3,86317203456,41244492⟩,
  ⟨⟨147,204,45,2269⟩,4,99519823872,50141266⟩,
  ⟨⟨155,215,47,2512⟩,5,115657932800,61311840⟩,
  ⟨⟨179,248,55,2667⟩,7,179170181120,109182131⟩,
  ⟨⟨207,287,64,3155⟩,10,277400780800,195767582⟩,
  ⟨⟨252,350,78,4045⟩,15,498909577216,430562752⟩,
  ⟨⟨278,386,86,6871⟩,21,668383313920,635434987⟩,
  ⟨⟨322,447,100,3121⟩,15,1039283781632,1143025436⟩,
  ⟨⟨355,493,110,8958⟩,30,1388458803200,1684934180⟩,
  ⟨⟨499,692,155,4965⟩,30,3848646164480,6528648067⟩,
  ⟨⟨550,763,171,6775⟩,40,5152541507584,9642832736⟩,
  ⟨⟨738,1025,235,5933⟩,40,12646860980224,31873482306⟩,
  ⟨⟨453,629,140,36479⟩,48,2871145529344,4440165737⟩,
  ⟨⟨775,1076,240,10896⟩,65,14337321205760,37877579900⟩,
  ⟨⟨578,801,179,59054⟩,65,5960061419520,11680096855⟩]

def box (i : Fin 18) : Fin 2→ℕ := ![(bank i).shape.U-(bank i).shape.U/2,(bank i).shape.U/2]
abbrev top (i : Fin 18) (h : ℕ) := cutoff (bank i).shape 179720 h (bank i).reserve
def copies (i : Fin 18) := ((bank i).reserve+11)/11

private theorem ranks (i : Fin 18) : P1_7_1.nodeRows (bank i).shape=(bank i).nodes ∧
    P1_7_1.groupedPoleMoment (bank i).shape.B (bank i).shape.J≤(bank i).moment := by
  constructor
  · have calcRank := P1_7_1_2.six_nodeRows (bank i).shape (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have ar : 262144*P1_7_1_2.sixPerNode ((bank i).shape.m-2*(bank i).shape.J) (bank i).shape.J =
        6*(bank i).nodes := by fin_cases i <;> decide +kernel
    omega
  · apply ZPoleFast.certified_of_fast <;> fin_cases i <;> decide +kernel

private def ready (i : Fin 18) (h : ℕ) : Prop :=
  let s := (bank i).shape
  s.B*(131071-h)<top i h ∧ KoalaRect.rectDebit h (bank i).nodes (bank i).moment (box i) <
    KoalaRect.area (box i)*HelperWindowPrefix.volume (top i h) s.B s.J (131071-h)
private instance (i : Fin 18) (h : ℕ) : Decidable (ready i h) := by unfold ready; infer_instance

private theorem covered (i : Fin 18) (h : ℕ) (lo : 2295≤h) (hi : h≤2328) : ready i h := by
  have all : ∀ i : Fin 18, ∀ k : Fin 34, ready i (2295+k.val) := by decide +kernel
  simpa only [Nat.add_sub_of_le lo] using all i ⟨h-2295,by omega⟩

theorem free_exists {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) (i : Fin 18) :
    ∃ P ∈ KoalaRect.rectEvaluated crt word (bank i).shape (top i h-1) (box i),P≠0 := by
  obtain ⟨wide,pos⟩ := covered i h lo hi
  have narrow : (bank i).shape.J < 131071-h := by
    have b : (bank i).shape.J≤240 := by fin_cases i <;> decide
    omega
  rw [HelperWindowPrefix.volume_eq_shapeSum _ _ _ narrow] at pos
  exact LightRows.rect_nonzero (by omega) (by omega) crt word _ _ (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (Nat.zero_lt_of_lt wide) wide.le (ranks i).1.le (ranks i).2
    (by simpa only [Nat.mul_comm (131071-h)] using pos)

abbrev headSpace {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L) :=
  evaluated crt word LightRows.head (LightRows.top h-1)

/-- All inputs to the priced prefix, including the axis of the chosen helper. -/
def Preparation {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L) (G : Jet) : Prop :=
  ∃ V : Submodule K1_14.FX Jet, V≤headSpace crt word ∧
  ∃ rows : Fin 18→Jet, ∃ out : Prepared rows (fun i=>(bank i).shape) copies
    V LightRows.head,
    out.exception=G ∧ (∀ i,rows i∈KoalaRect.rectEvaluated crt word (bank i).shape (top i h-1) (box i)) ∧
    (∀ i,rows i≠0) ∧ RowAxisBound out.helper 5621

theorem unique_prepared {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328)
    (unique : ∀ G H, Common (LightRows.space crt word) G → Common (LightRows.space crt word) H → IsRelPrime G H → False) :
    ∃ G, (G=1 ∨ Common (LightRows.space crt word) G) ∧ Preparation crt word G := by
  classical
  choose R mem nz using free_exists crt word lo hi
  have caps i : RowCaps (R i) (bank i).shape := K1_14_1.evaluated_shape crt word
    (KoalaRect.rectEvaluated_le crt word _ _ _ (mem i))
  obtain ⟨out⟩ := Lower6960.PrefixRows.prepare R (fun i=>(bank i).shape) copies
    (LightRows.space crt word) LightRows.head nz caps (LightRows.head_exists crt word lo hi)
    (fun Q hQ=>K1_14_1.evaluated_shape crt word (KoalaRect.rectEvaluated_le crt word _ _ _ hQ))
    unique
  exact ⟨out.exception,out.kind,LightRows.space crt word,KoalaRect.rectEvaluated_le crt word _ _ _,
    R,out,rfl,mem,nz,fun j k=>KoalaRect.rectEvaluated_axis crt word out.helper_mem j k 1⟩

theorem unit_prepared {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) (none : ∀ G, ¬Common (LightRows.space crt word) G) :
    Preparation crt word 1 := by
  obtain ⟨G,kind,ready⟩ := unique_prepared crt word lo hi (fun G _ g _ _=>none G g)
  exact (kind.resolve_right (none G)) ▸ ready

/-- All eighteen free sources and the head on the same light-quadratic branch.
The returned package has the ordinary triangular interface used by the prefix. -/
theorem prepared {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) {G : Jet} (known : Common
      (evaluated crt word LightRows.outer (LightRows.top h-1)) G)
    (nonlinear : 2≤jetDegree G) (linear_slope : G.natDegree=1) (phys : HelperPhysicalModel.Model crt G) :
    ∃ rows : Fin 18→Jet, ∃ out : Prepared rows (fun i=>(bank i).shape) copies
      (headSpace crt word) LightRows.head,
      out.exception=G ∧ (∀ i,rows i∈KoalaRect.rectEvaluated crt word (bank i).shape (top i h-1) (box i)) ∧
      (∀ i,rows i≠0) ∧ RowAxisBound out.helper 5621 := by
  choose R mem nz using free_exists crt word lo hi
  have caps i : RowCaps (R i) (bank i).shape := K1_14_1.evaluated_shape crt word
    (KoalaRect.rectEvaluated_le crt word _ _ _ (mem i))
  obtain ⟨out,eq,cap⟩ := LightRows.prepare crt word lo hi R _ copies nz caps known nonlinear linear_slope phys
  have embed := KoalaRect.rectEvaluated_le crt word LightRows.head (LightRows.top h-1) LightRows.box
  have incl := K1_14_1.evaluated_mono crt word (s:=LightRows.head) (s':=LightRows.outer)
    (W:=LightRows.top h-1) (W':=LightRows.top h-1) rfl rfl rfl
    (by decide : LightRows.head.U≤LightRows.outer.U) le_rfl
  let actual : Prepared R (fun i=>(bank i).shape) copies (headSpace crt word) LightRows.head :=
    { out with
      kind := Or.inr (eq ▸ Lower6960.Prefix6969KnownHelper.common_of_le incl known)
      helper_mem := embed out.helper_mem
      contacts := fun i J prime away r a ok row all =>
        out.contacts i J prime away r a ok row (fun H hH=>all H (embed hH)) }
  exact ⟨R,actual,eq,mem,nz,cap⟩

/-- Apply the shared-gcd estimate to parents surviving the certified
reserve-65 pair. The second axis of the stripped free row inherits its bound
from the original rectangle. -/
theorem retained_axis {h : ℕ} {D : PoleData h} {crt : CRTLift D} {word : I→L}
    {R : Fin 18→Jet} {V : Submodule K1_14.FX Jet} (out : Prepared R (fun i=>(bank i).shape) copies V LightRows.head)
    (raw : R 16∈KoalaRect.rectEvaluated crt word (bank 16).shape (top 16 h-1) (box 16))
    (nz : R 16≠0) (hw : RowAxisBound out.helper 5621)
    {S : Finset Surface} {f : Equation} (prod : ProjectedProduct S f)
    (A : FixedPart (out.free 16) (bank 16).shape)
    (B : FixedPart (out.helper^copies 16) (Lower6960.HelperPrefix.timesShape (copies 16) LightRows.head))
    (on : ∀ q∈S, let I := (ambientPoint q).asIdeal
      Active I ∧ dual I ∧ ¬fixedOn A.equation I ∧ ¬fixedOn B.equation I ∧
      orderOn I (out.free 16) 66 ∧ orderOn I (out.helper^copies 16) 66) :
    KoalaRect.axisDegree f 1 ≤ 3217 := by
  obtain ⟨k,hk⟩ := out.stripped 16
  have dvd : out.free 16∣R 16 := hk ▸ dvd_mul_left _ _
  apply SharedAxis.stage_3217 prod nz out.helper_ne dvd _ hw
    (out.free_caps 16) (out.moving_caps 16) (by decide) (by decide) (out.no_moving 16)
    A B (by decide) (by decide) on
  exact fun j i => KoalaRect.rectEvaluated_axis crt word raw j i 1

#print axioms free_exists
#print axioms prepared
#print axioms retained_axis
end
end Checkpoint.StageSources

end PackedOriginalSource

/- Transported from Checkpoint.NeckFree. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace Checkpoint.NeckFree
noncomputable section
open K1 (I p)
open K1_14 (Shape Jet L Equation)
open K1_14_1 (CRTLift PoleData evaluated)
open K1_14_2_2 (Active dual orderOn fixedOn FixedPart RowCaps)
open K1_14_2_2_2_1 (jetDegree)
open K1_14_3 (Surface ProjectedProduct)
open Research6966
open Research6975.AxisProjection (ambientPoint RowAxisBound)
open Lower6960.PrefixRows (Common Prepared)
open HelperWindowIntervals (cutoff)
open scoped Classical

structure FreeRow where
  shape : Shape
  reserve : ℕ
  nodes : ℕ
  moment : ℕ

def bank : Fin 18 → FreeRow := ![
  ⟨⟨110,152,34,1406⟩,0,42443735040,15833621⟩,
  ⟨⟨121,168,37,1526⟩,1,55834050560,23234370⟩,
  ⟨⟨127,176,39,1729⟩,2,64644710400,28054113⟩,
  ⟨⟨140,194,43,1812⟩,3,86317203456,41244492⟩,
  ⟨⟨147,204,45,2009⟩,4,99519823872,50141266⟩,
  ⟨⟨155,215,47,2214⟩,5,115657932800,61311840⟩,
  ⟨⟨179,248,55,2380⟩,7,179170181120,109182131⟩,
  ⟨⟨207,287,64,2816⟩,10,277400780800,195767582⟩,
  ⟨⟨252,350,78,3602⟩,15,498909577216,430562752⟩,
  ⟨⟨278,386,86,5785⟩,21,668383313920,635434987⟩,
  ⟨⟨322,447,100,2912⟩,15,1039283781632,1143025436⟩,
  ⟨⟨355,493,110,7551⟩,30,1388458803200,1684934180⟩,
  ⟨⟨499,692,155,4635⟩,30,3848646164480,6528648067⟩,
  ⟨⟨550,763,171,6229⟩,40,5152541507584,9642832736⟩,
  ⟨⟨738,1025,235,5617⟩,40,12646860980224,31873482306⟩,
  ⟨⟨453,629,140,23059⟩,48,2871145529344,4440165737⟩,
  ⟨⟨775,1076,240,9924⟩,65,14337321205760,37877579900⟩,
  ⟨⟨578,801,179,34196⟩,65,5960061419520,11680096855⟩]

def box (i : Fin 18) : Fin 2→ℕ := ![(bank i).shape.U-(bank i).shape.U/2,(bank i).shape.U/2]
abbrev top (i : Fin 18) (h : ℕ) := cutoff (bank i).shape 179720 h (bank i).reserve
def copies (i : Fin 18) := ((bank i).reserve+11)/11

private theorem ranks (i : Fin 18) : P1_7_1.nodeRows (bank i).shape=(bank i).nodes ∧
    P1_7_1.groupedPoleMoment (bank i).shape.B (bank i).shape.J≤(bank i).moment := by
  constructor
  · have calcRank := P1_7_1_2.six_nodeRows (bank i).shape (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have ar : 262144*P1_7_1_2.sixPerNode ((bank i).shape.m-2*(bank i).shape.J) (bank i).shape.J =
        6*(bank i).nodes := by fin_cases i <;> decide +kernel
    omega
  · apply ZPoleFast.certified_of_fast <;> fin_cases i <;> decide +kernel

private def ready (i : Fin 18) (h : ℕ) : Prop :=
  let s := (bank i).shape
  s.B*(131071-h)<top i h ∧ KoalaRect.rectDebit h (bank i).nodes (bank i).moment (box i) <
    KoalaRect.area (box i)*HelperWindowPrefix.volume (top i h) s.B s.J (131071-h)
private instance (i : Fin 18) (h : ℕ) : Decidable (ready i h) := by unfold ready; infer_instance

private theorem covered (i : Fin 18) (h : ℕ) (lo : 2329≤h) (hi : h≤2333) : ready i h := by
  have all : ∀ i : Fin 18, ∀ k : Fin 5, ready i (2329+k.val) := by decide +kernel
  simpa only [Nat.add_sub_of_le lo] using all i ⟨h-2329,by omega⟩

theorem free_exists {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2329≤h) (hi : h≤2333) (i : Fin 18) :
    ∃ P ∈ KoalaRect.rectEvaluated crt word (bank i).shape (top i h-1) (box i),P≠0 := by
  obtain ⟨wide,pos⟩ := covered i h lo hi
  have narrow : (bank i).shape.J < 131071-h := by
    have b : (bank i).shape.J≤240 := by fin_cases i <;> decide
    omega
  rw [HelperWindowPrefix.volume_eq_shapeSum _ _ _ narrow] at pos
  exact LightRows.rect_nonzero (by omega) (by omega) crt word _ _ (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (Nat.zero_lt_of_lt wide) wide.le (ranks i).1.le (ranks i).2
    (by simpa only [Nat.mul_comm (131071-h)] using pos)


#print axioms free_exists
end
end Checkpoint.NeckFree

end PackedOriginalSource

end Merged_CP_Batch_CubicHelperFree_1e15e2c3575bdc46
