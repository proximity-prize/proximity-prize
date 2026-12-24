-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.High027

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDonor71 -/
section
set_option maxHeartbeats 3450000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
/- Dimension form of the two-pole estimate, adapted from the 70.59
two_donor argument. All coefficients of every section of the layer
contribute. No positivity assumption on the lower bound is required. -/
def balance (h S T k D w t u g f A B : ℕ) : ℤ :=
  ((A + 1 : ℤ) * (B + 1 : ℤ) *
        (((S : ℤ) * T) * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      (B + 1 : ℤ) * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) +
      (A + 1 : ℤ) * (h : ℤ) * ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f))
def impose {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (word : I → L) (S D w g f : ℕ) :=
  physical2 word S ⊓ singleBlockPoleSliceSpace Crt 0 (D+w) g ⊓
    singleBlockPoleSliceSpace Crt 1 (D+w) f
set_option maxSynthPendingDepth 16 in
theorem physical_rank
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w t u g f A B : ℕ) :
    balance h S T k D w t u g f A B ≤
      (Module.finrank L ↥(TriWeightedAmbient D w t u A B k (S*T+2*h*(D+w)) ⊓
          impose Crt word S D w g f) : ℤ) := by
  let Amb := TriWeightedAmbient D w t u A B k (S * T + 2 * h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A B k (S * T + 2 * h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb ⊓ physical2 word S
  have hcodim1 := triPhysical_codim_le (S := S) (triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w))) word
  have : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ TriRectAmbient D w t u A B :=
    inf_le_left.trans (triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w)))
  have hcodim2 := singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A B hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  have : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ TriRectAmbient D w t u A B := inf_le_left.trans hU1_le
  have hcodim3 := singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D + w) D w t u f A B hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let U3 : Submodule L Source2 := U2 ⊓ singleBlockPoleSliceSpace Crt 1 (D + w) f
  have hsub (A g : ℕ) : (((A + 1) * (D + w) * triCount D w t u - ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      have := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    change ((M0 - (P0 - G0) : ℕ) : ℤ) ≤ _
    have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
    have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
    rw [← hP0, ← hM0]; omega
  have hc1 : (Module.finrank L Amb : ℤ) ≤
      (Fintype.card I : ℤ) * (((A + 1 : ℤ) * (B + 1 : ℤ)) * triRank S D w t u) + (Module.finrank L U1 : ℤ) := by
    exact_mod_cast hcodim1
  have hc2 : (Module.finrank L U1 : ℤ) ≤
      ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
        ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
      (Module.finrank L U2 : ℤ) := by
    exact_mod_cast hcodim2
  have hc3 : (Module.finrank L U2 : ℤ) ≤
      ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
        ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) +
      (Module.finrank L U3 : ℤ) := by
    exact_mod_cast hcodim3
  have h2 : ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
        ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
      ((B + 1 : ℤ) * (h : ℤ)) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
        ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
    mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
  have h3 : ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
        ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) ≤
      ((A + 1 : ℤ) * (h : ℤ)) * ((B + 1 : ℤ) * (D + w) * triCount D w t u -
        ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f)) :=
    mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
  have hdim_Amb' : ((A + 1 : ℤ) * (B + 1 : ℤ)) *
      (((S : ℤ) * T + 2 * (h : ℤ) * (D + w)) * triCount D w t u -
        (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u) ≤ (Module.finrank L Amb : ℤ) := by
    push_cast at hdim_Amb
    exact hdim_Amb
  unfold balance impose
  rw [← inf_assoc,← inf_assoc]
  change _ ≤ (Module.finrank L U3 : ℤ)
  linarith
end
end Atlas71.Physical
end

/- AtlasTally71 -/
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 38000
namespace Atlas71.Physical
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker
theorem counts : table 11000 3608 =
    ⟨29964055925,381890651456600,140598861337220,11278843698072453888⟩ := by
  decide +kernel
theorem grid : nodeFee 11000 3608 8070 = 831289543833552 := by
  decide +kernel
end Atlas71.Physical
end

/- AtlasNumbers71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
def horizon (h : ℕ) := 8070*178469+2*h*(11000+3608)
def mass (h : ℕ) : ℤ := 1486532328215021681619476 * h -274832263084193830115014564
def denominator : ℕ := 1568084912615860663752
theorem count : (triCount 11000 3608 3608 (3608/2) : ℤ) = 29964055925 := by
  rw [← table_count, counts]
theorem degree : (triDegreeSum 11000 3608 3608 (3608/2) : ℤ) = 190945325728300 := by
  have h := table_degree (D:=11000) (w:=3608) (by decide)
  rw [counts] at h
  dsimp only at h
  omega
theorem income : (triIndexSum 11000 3608 3608 (3608/2) : ℤ) = 70299430668610 := by
  have h := table_income 11000 3608
  rw [counts] at h
  dsimp only at h
  omega
theorem rank : (triRank 8070 11000 3608 3608 (3608/2) : ℤ) = 69274128652796 := by
  have h := table_rank (D:=11000) (w:=3608) (S:=8070) (by decide) (by decide)
  rw [grid] at h
  omega
theorem loss : (pluckerG 11000 3608 3608 (3608/2) (11000+3608) 0 : ℤ) ≤ 469951820753018912 := by
  have h := table_loss (D:=11000) (w:=3608) (by decide)
  rw [counts] at h
  dsimp only at h
  omega
theorem budget (h : ℕ) :
    mass h ≤ balance h 8070 178469 (131071+h) 11000 3608 3608 (3608/2) 0 0 352000 24750 := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold balance mass
  rw [units,count,degree,income,rank,hc]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left loss (Int.natCast_nonneg h)]
def allowed {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (word : I → L) : Submodule L Source2 :=
  impose Crt word 8070 11000 3608 0 0
def layer (U : Submodule L Source2) (h i : ℕ) : Submodule L Source2 :=
  TriWeightedAmbient 11000 3608 3608 (3608/2) 352000 24750 (131071+h) (horizon h - i) ⊓ U
theorem layer_rank {h : ℕ} (lo : 880 ≤ h) (hi : h ≤ 5209)
    {Dpole : PoleData h} (Crt : CRTLift Dpole) (word : I → L) :
    mass h ≤ (Module.finrank L (layer (allowed Crt word) h 0) : ℤ) := by
  exact (budget h).trans (physical_rank (by omega) (by change h < 2130706433;omega)
    Dpole Crt word 8070 178469 _ 11000 3608 3608 (3608/2) 0 0 352000 24750)
theorem small_height {h : ℕ} (hi : h ≤ 5209) : horizon h < K1.p := by
  unfold horizon
  change _ < 2130706433
  omega
theorem level880 {h N : ℕ} (lo : 880 ≤ h) (hn : mass h ≤ N) :
    (13611000:ℕ)*denominator*(3*h*11003) ≤ 100000000*6*N := by
  unfold mass at hn
  unfold denominator
  omega
theorem level1080 {h N : ℕ} (lo : 1080 ≤ h) (hn : mass h ≤ N) :
    (14281000:ℕ)*denominator*(3*h*11003) ≤ 100000000*6*N := by
  unfold mass at hn
  unfold denominator
  omega
end Atlas71.Physical
end
end

/- AtlasTop71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 hasseZ5)
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}
variable {D w S A B τ v W k r i j l t : ℕ}
open Koala7000.StaticSurface (embedL4 zvCoeff4)
open Koala7000.StaticDiff (zCoeff)
open Koala7000.FloorBeforeFrob (Poly5 coeff_zCoeff zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
abbrev Index := Fin 3 →₀ ℕ
abbrev Tag := Fin 2 →₀ ℕ
abbrev Slice := MvPolynomial (Fin 4) L
abbrev Amb (D w A B k W : ℕ) := TriWeightedAmbient D w w (w/2) A B k W
def slice (P : Source2) (i j : ℕ) := zCoeff i ((sourceToPoly5 P).coeff j)
def part (x : Index) (a : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2) +
    Finsupp.single 3 a
lemma read (P : Source2) (x : Index) (a : ℕ) (u : Tag) :
    (zvCoeff4 P (u 0) (u 1)).coeff (part x a) = coeffAt2 P x a u := by
  rw [coeff_zvCoeff4]
  have he_eq : jetMon3 (part x a 0) (part x a 1) (part x a 2) = x := by
    ext k; fin_cases k <;> simp [part, jetMon3]
  have hm3 : part x a 3 = a := by simp [part]
  have hu_eq : Finsupp.single (0 : Fin 2) (u 0) + Finsupp.single 1 (u 1) = u := by
    ext k; fin_cases k <;> simp
  rw [he_eq,hm3,hu_eq]
lemma down_amb (h : W ≤ v) : Amb D w A B k W ≤ Amb D w A B k v := by
  intro P hP x a u hn
  exact hP x a u (fun hx => hn ⟨hx.1,hx.2.1,hx.2.2.trans_le (Nat.add_le_add_right h _)⟩)
lemma empty_amb (hk : 2 ≤ k) (h : P ∈ Amb D w A B k 0) : P = 0 := by
  ext x a u
  apply h
  intro hc
  have hu := Nat.mul_le_mul_left (grade2 x) hk
  have hv := hc.2.2
  unfold grade2 jetOrder2 at *
  omega
lemma tag_right {x : Index} {u : Tag} (h : P ∈ Amb D w A B k (W+1))
    (ha : coeffAt2 P x a u ≠ 0) (hb : ¬triWeightedEligible D w w (w/2) A B k W x a u) :
    u 0 ≤ A ∧ u 1 ≤ B ∧ a + grade2 x * k = W + jetOrder2 x := by
  have hh : triWeightedEligible D w w (w/2) A B k (W+1) x a u := by
    by_contra hn
    exact ha (h _ _ _ hn)
  have hn : ¬ a+grade2 x*k < W+jetOrder2 x := fun he => hb ⟨hh.1,hh.2.1,he⟩
  have hd := hh.2.2
  exact ⟨hh.2.1.1,hh.2.1.2,by omega⟩
def multi (b : Polynomial L) (r : ℕ) : Slice :=
 ∑ l ∈ range (r+1), MvPolynomial.monomial (Finsupp.single 3 l) (b.coeff l)
lemma multi_eq (b : Polynomial L) (hr : b.natDegree ≤ r) :
    embedL4 (multi b r) = MvPolynomial.C (algebraMap (Polynomial L) BaseField b) := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' b (Nat.lt_succ_of_le hr)
  unfold multi
  rw [map_sum]
  conv => rhs; rw [hh, map_sum, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Koala7000.FloorBeforeFrob.embedL4_monomial,Polynomial.C_mul_X_pow_eq_monomial]
  simp [MvPolynomial.monomial_zero']
lemma part_add (x : Index) (a : ℕ) (hl : l ≤ r) :
    part x (a+r) = part x (a+(r-l)) + Finsupp.single 3 l := by
  unfold part
  conv => rhs; rw [add_assoc, ←Finsupp.single_add, show a+(r-l)+l=a+r by omega]
lemma high_eq (x : Index) (a : ℕ) (u : Tag) (b : Polynomial L) (r : ℕ)
    (hn : ∀ t : ℕ, a < t → coeffAt2 P x t u = 0) :
    (zvCoeff4 P (u 0) (u 1) * multi b r).coeff (part x (a+r)) =
      b.coeff r * coeffAt2 P x a u := by
  rw [multi, mul_sum, MvPolynomial.coeff_sum]
  rw [sum_eq_single_of_mem r (by simp)]
  · rw [part_add x a (le_refl r), MvPolynomial.coeff_mul_monomial,read,
        Nat.sub_self, Nat.add_zero,mul_comm]
  · intro l hl hd
    replace hl := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [part_add x a hl, MvPolynomial.coeff_mul_monomial,read, hn _ (by omega), zero_mul]
lemma read_sum (T : Finset ι) (c : ι → L) (f : ι → Source2) (x : Index) (a : ℕ) (u : Tag) :
    coeffAt2 (∑ i ∈ T, c i • f i) x a u = ∑ i ∈ T, c i * coeffAt2 (f i) x a u := by
  induction T using Finset.induction_on with
  | empty => simp [Koala6971.Order2.coeffAt2_zero]
  | insert i s h ih =>
    rw [sum_insert h,sum_insert h,Koala6971.Order2.coeffAt2_add,
      Koala6971.Order2.coeffAt2_smul,ih]
variable [Fintype ι] {f : ι → Source2}
lemma relation (hf : ∀ i, f i ∈ Amb D w A B k (W+1)) (b : ι → Polynomial L)
    (hb : ∀ i, (b i).natDegree ≤ r)
    (hz : ∀ j l : ℕ, ∑ i, algebraMap (Polynomial L) BaseField (b i) • slice (f i) j l = 0) :
    (∑ i, (b i).coeff r • f i) ∈ Amb D w A B k W := by
  intro x a u hn
  rw [read_sum]
  by_cases hc : ∀ i, coeffAt2 (f i) x a u = 0
  · simp [hc]
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  obtain ⟨_ha,_hj,he⟩ := tag_right (hf i) hi hn
  have hu : ∀ i t, a < t → coeffAt2 (f i) x t u = 0 := by
    intro i t h
    apply hf i
    intro hq
    have hv := hq.2.2
    omega
  have hz' : ∑ i, zvCoeff4 (f i) (u 0) (u 1) * multi (b i) r = 0 := by
    apply embedL4_injective
    rw [map_sum, map_zero embedL4, ←hz (u 0) (u 1)]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, multi_eq _ (hb i), slice, zCoeff_coeff_sourceToPoly5,
        MvPolynomial.smul_eq_C_mul, mul_comm]
  have hn' := congrArg (fun q : Slice => q.coeff (part x (a+r))) hz'
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hn'
  refine Eq.trans ?_ hn'
  exact sum_congr rfl fun i _ => (high_eq x a u (b i) r (hu i)).symm
lemma free_layer (hf : ∀ i, f i ∈ Amb D w A B k (W+1))
    (ht : ∀ c : ι → L, (∑ i, c i • f i) ∈ Amb D w A B k W → ∀ i, c i = 0) :
    LinearIndependent BaseField (fun i (j l : ℕ) => slice (f i) j l) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  by_contra hk
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial L)) c
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS,Algebra.smul_def] at hd
  choose b hb using hd
  have hd0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  have hbk : b k ≠ 0 := by
    intro h
    have h' := hb k
    rw [h,map_zero] at h'
    exact mul_ne_zero hd0 hk h'.symm
  let S := univ.filter fun i => b i ≠ 0
  have hS : S.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _,hbk⟩⟩
  let r := S.sup fun i => (b i).natDegree
  obtain ⟨i,hi,hr⟩ := exists_mem_eq_sup S hS fun i => (b i).natDegree
  have hu : ∀ l, (b l).natDegree ≤ r := by
    intro l
    by_cases h : b l = 0
    · simp [h]
    exact le_sup (f := fun i => (b i).natDegree) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hz : ∀ j l : ℕ, ∑ i, algebraMap (Polynomial L) BaseField (b i) • slice (f i) j l = 0 := by
    intro j l
    have h' := congrFun (congrFun hc j) l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h'
    simp_rw [hb,mul_smul]
    rw [← Finset.smul_sum,h',smul_zero]
  have he := ht _ (relation hf b hu hz) i
  change r = _ at hr
  rw [hr, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at he
  exact (mem_filter.mp hi).2 he
end
end Atlas71.Physical
end

/- AtlasLayers71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable {h i j : ℕ} {U : Submodule L Source2}
instance finite_layer (U : Submodule L Source2) (h i : ℕ) : Module.Finite L (layer U h i) := by
  unfold layer
  have hf : Module.Finite L (TriWeightedAmbient 11000 3608 3608 (3608/2) 352000
    24750 (131071+h) (horizon h - i)) := (triWeightedAmbient_finite_and_finrank 11000 3608 3608 (3608/2) 352000
    24750 (131071+h) (horizon h - i)).1
  exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
    (S₂:=TriWeightedAmbient 11000 3608 3608 (3608/2) 352000 24750 (131071+h) (horizon h-i)) inf_le_left
theorem layer_le (hij : i ≤ j) : layer U h j ≤ layer U h i := by
  exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish (U : Submodule L Source2) (h : ℕ) : layer U h (horizon h) = ⊥ := by
  apply le_bot_iff.mp
  intro P hp
  apply (Submodule.mem_bot _).mpr
  have ht := hp.1
  rw [Nat.sub_self] at ht
  exact empty_amb (by omega) ht
def drop (U : Submodule L Source2) (h i : ℕ) :=
  finrank L (layer U h i) - finrank L (layer U h (i+1))
theorem drops (U : Submodule L Source2) (h n : ℕ) :
    (∑ i ∈ range n, drop U h i) + finrank L (layer U h n) = finrank L (layer U h 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
    exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum (U : Submodule L Source2) (h : ℕ) :
    ∑ i ∈ range (horizon h), drop U h i = finrank L (layer U h 0) := by
  have hx := drops U h (horizon h)
  rw [vanish, finrank_bot,add_zero] at hx
  exact hx
theorem split_basis {E M : Type} [Field E] [AddCommGroup M] [Module E M]
    (V W : Submodule E M) [Module.Finite E V] :
    ∃ (n : ℕ) (f : Fin n → M),
      finrank E V = finrank E ↥(V ⊓ W) + n ∧
      (∀ i, f i ∈ V) ∧ ∀ c : Fin n → E, (∑ i, c i • f i) ∈ W → ∀ i, c i = 0 := by
  let T := W.comap V.subtype
  obtain ⟨C,hc⟩ := T.exists_isCompl
  have hz := (Submodule.equivMapOfInjective V.subtype V.subtype_injective T).finrank_eq
  dsimp only [T] at hz
  rw [Submodule.map_comap_subtype] at hz
  let b := finBasis E C
  let f := fun i => V.subtype (C.subtype (b i))
  have hf : ∀ i, f i ∈ V := fun _ => Subtype.property _
  refine ⟨finrank E C,f,?_,hf,?_⟩
  · rw [← hz]
    exact (Submodule.finrank_add_eq_of_isCompl hc).symm
  intro c he
  apply Fintype.linearIndependent_iff.mp b.linearIndependent c
  apply C.subtype_injective
  rw [map_zero]
  apply Submodule.disjoint_def.mp hc.disjoint _ _ (Subtype.property _)
  change V.subtype (C.subtype _) ∈ W
  simp only [map_sum,map_smul]
  exact he
theorem choose_layer (hi : i < horizon h) :
    ∃ f : Fin (drop U h i) → Source2, (∀ a, f a ∈ layer U h i) ∧
      LinearIndependent BaseField (fun a (j l : ℕ) => slice (f a) j l) := by
  let W := horizon h - (i+1)
  let T := Amb 11000 3608 352000 24750 (131071+h)
  have le : layer U h i ≤ T (W+1) := by
    rw [show W+1 = horizon h-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2) (layer U h i) (T W)
  have li := free_layer (fun a => le (hf a)) ht
  have eq : layer U h i ⊓ T W = layer U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show drop U h i = n by unfold drop; omega]
  exact ⟨f,hf,li⟩
end Atlas71.Physical
end
end

/- AtlasCap71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable {h i j : ℕ} {U : Submodule L Source2}
open Koala6971.Order2 (grade2 jetOrder2 coeffAt2)
open Koala7000.TriNodeRank (triCount)
open scoped Classical
theorem raw_bound {D w A B k W n : ℕ} {f : Fin n → Source2}
    (hf : ∀ a, f a ∈ Amb D w A B k (W+1))
    (ht : ∀ c : Fin n → L, (∑ i, c i • f i) ∈ Amb D w A B k W → ∀ i, c i = 0) :
    n ≤ triCount D w w (w/2) * ((A+1)*(B+1)) := by
  let E := triSupportFinset D w w (w/2)
  let G : Fin n → (↥E × Fin (A+1) × Fin (B+1)) → L := fun a x =>
    coeffAt2 (f a) x.1.val (W + jetOrder2 x.1.val - grade2 x.1.val*k)
      (Finsupp.single 0 x.2.1.val + Finsupp.single 1 x.2.2.val)
  have li : LinearIndependent L G := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply ht
    intro x j u hn
    rw [read_sum]
    by_cases hall : ∀ a, coeffAt2 (f a) x j u = 0
    · simp [hall]
    push Not at hall
    obtain ⟨a,ha⟩ := hall
    obtain ⟨h₀,h₁,hj⟩ := tag_right (hf a) ha hn
    have he : triWeightedEligible D w w (w/2) A B k (W+1) x j u :=
      by by_contra h; exact ha (hf a _ _ _ h)
    have hx : x ∈ E := mem_triSupportFinset.mpr he.1
    have hu : Finsupp.single (0:Fin 2) (u 0) + Finsupp.single 1 (u 1) = u := by
      ext i; fin_cases i <;> simp
    have hi := congrFun hc (⟨x,hx⟩,⟨u 0,by omega⟩,⟨u 1,by omega⟩)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,G,hu,smul_eq_mul,
      show W + jetOrder2 x - grade2 x*k = j by omega] at hi
    exact hi
  simpa only [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,E,
    card_triSupportFinset] using li.fintype_card_le_finrank
theorem drop_cap (hi : i < horizon h) : 6 * drop U h i ≤ denominator := by
  let W := horizon h - (i+1)
  let T := Amb 11000 3608 352000 24750 (131071+h)
  have le : layer U h i ≤ T (W+1) := by
    rw [show W+1 = horizon h-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2) (layer U h i) (T W)
  have li := raw_bound (fun a => le (hf a)) ht
  have eq : layer U h i ⊓ T W = layer U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show drop U h i = n by unfold drop; omega]
  have he : triCount 11000 3608 3608 (3608/2) = 29964055925 := by
    exact_mod_cast count
  rw [he] at li
  unfold denominator
  omega
end Atlas71.Physical
end
end

/- AtlasSupply71 -/
section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (two_order specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h : ℕ} {w : K} {U : Submodule L Source2}
structure Supply (g : Decoders) (w : K) (t : Finset K) (h : ℕ) (U : Submodule L Source2) : Prop where
  lo : 880 ≤ h
  hi : h ≤ 5209
  rank : mass h ≤ (finrank L (layer U h 0) : ℤ)
  contact : ∀ i < horizon h, ∀ P ∈ layer U h i, ∀ z ∈ t,
    ∀ a b m : ℕ, (47400+h)*m + 3*h*(a+b) ≤ i →
      OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)
theorem obtain_supply (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (lo : a+880 ≤ B.natDegree) (hi : B.natDegree ≤ a+5209) :
    ∃ U, Supply g w t (B.natDegree-a) U := by
  let h := B.natDegree-a
  have hlo : 880 ≤ h := by unfold h; omega
  have hhi : h ≤ 5209 := by unfold h; omega
  obtain ⟨Dpole,⟨Crt⟩,hnode,hres⟩ := Dual71.charts c (c:=h) (Nat.sub_le _ _)
  let word : I → L := fun i => algebraMap K L (r i)
  refine ⟨allowed Crt word,hlo,hhi,layer_rank hlo hhi Crt word,?_⟩
  intro i hi P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    unfold h
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,he]
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  apply two_order (τ:=47400+h) (a:=u) (b:=v) (v:=i) (r:=0) (l:=0) ha
    (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz) hit (hres z hz)
    hnode h₀ h₁ le_rfl le_rfl
  · omega
  · exact (Nat.sub_add_cancel hi.le).le
  · exact hm
def levelRank (U : Submodule L Source2) (h i : ℕ) : ℚ :=
  6 * (drop U h i : ℚ) / denominator
def Supply.layers (s : Supply g w t h U) (M : ℕ)
    (hl : M*denominator*(3*h*11003) ≤ 100000000*6*finrank L (layer U h 0)) :
    Iris71.Layers (M/100000000 : ℚ) where
  n := horizon h
  scale := (3*h*11003 : ℕ)
  R := levelRank U h
  pos := by
    exact_mod_cast (show 0 < 3*h*11003 by have := s.lo; omega)
  lower := fun i _ => by unfold levelRank; positivity
  upper := by
    intro i hi
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    apply (div_le_iff₀ hd).mpr
    rw [one_mul]
    exact_mod_cast drop_cap (U:=U) hi
  total := by
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    unfold levelRank
    rw [← Finset.sum_div,← Finset.mul_sum,← Nat.cast_sum,full_sum]
    apply (le_div_iff₀ hd).mpr
    have hq := (Nat.cast_le (α:=ℚ)).mpr hl
    push_cast at hq ⊢
    linarith only [hq]
def Supply.first (s : Supply g w t h U) : Iris71.Layers (13611000/100000000 : ℚ) :=
  s.layers 13611000 (level880 s.lo s.rank)
def Supply.second (s : Supply g w t h U) (h' : 1080 ≤ h) :
    Iris71.Layers (14281000/100000000 : ℚ) :=
  s.layers 14281000 (level1080 h' s.rank)
end Atlas71.Physical
end
end

/- AtlasPack71 -/
section
/- Transport lemmas adapted from FiveBase7044, LiftPack7049 and LiftHasse7049. -/
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 hasseZ4 coeff_hasseZ5 coeff_hasseZ4
  hasseZ4_zero hasseZ5_add)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4)
open scoped Classical
abbrev Jets5 := MvPolynomial (Fin 5) BaseField
variable {d t u w a b : ℕ} {F : Poly5}
def pack (K : Type*) [Field K] :
    Polynomial (MvPolynomial (Fin 4) K) ≃ₐ[K] MvPolynomial (Fin 5) K :=
  let j : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 5) K := MvPolynomial.rename Fin.castSucc
  AlgEquiv.ofAlgHom
    (Polynomial.eval₂AlgHom j (MvPolynomial.X 4) (fun _ => Commute.all _ _))
    (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3), Polynomial.X])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j])
    (by
      apply Polynomial.algHom_ext'
      · apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j]
      · simp)
lemma pack_C {K : Type*} [Field K] (p : MvPolynomial (Fin 4) K) :
    pack K (Polynomial.C p) = MvPolynomial.rename Fin.castSucc p := by simp [pack]
lemma pack_X {K : Type*} [Field K] :
    pack K Polynomial.X = MvPolynomial.X 4 := by simp [pack]
lemma box5 (hf : F.natDegree ≤ b ∧ ∀ i, HasCap4 (F.coeff i) ((d,t,u,w),a)) {r : Fin 5 →₀ ℕ}
    (hr : r ∈ (pack BaseField F).support) :
    r 0 + r 1 + r 2 ≤ d ∧ r 2 ≤ u ∧ r 1 + 2*r 2 ≤ w ∧ r 3 ≤ a ∧ r 4 ≤ b := by
  rw [F.as_sum_range_C_mul_X_pow,map_sum] at hr
  obtain ⟨i,hi,hr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hr)
  rw [map_mul,map_pow,pack_C,pack_X,MvPolynomial.X_pow_eq_monomial] at hr
  obtain ⟨s,hs,l,hl,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hr)
  have he : l = Finsupp.single (4 : Fin 5) i := by
    simpa [MvPolynomial.support_monomial] using hl
  subst l
  have hd : i ≤ b := Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hf.1
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
  have h := hf.2 i _ hk
  have hh : ∀ j : Fin 4, (emb45Exp k + Finsupp.single (4 : Fin 5) i) j.castSucc = k j := by
    intro j
    rw [Finsupp.add_apply,emb45Exp_apply_castSucc,Finsupp.single_eq_of_ne (show j.castSucc ≠ (4:Fin 5) from Fin.castSucc_ne_last j),add_zero]
  have hj : (emb45Exp k + Finsupp.single (4 : Fin 5) i) 4 = i := by
    rw [Finsupp.add_apply,emb45Exp_apply_last,Finsupp.single_eq_same,zero_add]
  let x := emb45Exp k + Finsupp.single (4 : Fin 5) i
  change x (0:Fin 4).castSucc + x (1:Fin 4).castSucc + x (2:Fin 4).castSucc ≤ d ∧
    x (2:Fin 4).castSucc ≤ u ∧ x (1:Fin 4).castSucc + 2*x (2:Fin 4).castSucc ≤ w ∧
    x (3:Fin 4).castSucc ≤ a ∧ x 4 ≤ b
  dsimp only [x]
  simp only [hh,hj]
  exact ⟨h.2.2.2.2,h.2.1,h.2.2.2.1,h.1,hd⟩
lemma pd_last (f : Poly4) : pderiv 4 (rename Fin.castSucc f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf =>
    rw [map_mul,rename_X,Derivation.leibniz,hf,pderiv_X_of_ne (show i.castSucc ≠ (4:Fin 5) from Fin.castSucc_ne_last i)]
    simp
lemma pack_v (F : Poly5) :
    pderiv 4 (pack BaseField F) = pack BaseField (Polynomial.derivative F) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | monomial n a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
      pd_last,pderiv_pow,pderiv_X_self]
    simp [pack_C,pack_X]
lemma zstep (i : ℕ) (q : Poly4) :
    pderiv 3 (hasseZ4 i q) = (↑(i+1 : ℕ) : Poly4) * hasseZ4 (i+1) q := by
  ext m
  rw [coeff_pderiv,coeff_hasseZ4,← map_natCast (MvPolynomial.C : BaseField →+* Poly4),
    coeff_C_mul,coeff_hasseZ4,add_assoc,← Finsupp.single_add,add_comm 1 i,
    Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,add_comm 1 i,← add_assoc]
  have he : (m 3 + 1) * (m 3 + i + 1).choose i =
      (m 3 + i + 1).choose (i+1) * (i+1) := by
    have h1 := Nat.add_one_mul_choose_eq (m 3+i) i
    have h2 := Nat.choose_mul_succ_eq (m 3+i) i
    rw [show m 3 + i + 1 - i = m 3 + 1 by omega] at h2
    rw [← h1, mul_comm, ← h2,mul_comm]
  have he' := congrArg (fun n : ℕ => (n : BaseField)) he
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he'
  rw [Nat.cast_add,Nat.cast_one]
  linear_combination (q.coeff (m + Finsupp.single 3 (i+1))) * he'
lemma slice_mono (a : Poly4) (n i : ℕ) :
    hasseZ5 i (Polynomial.monomial n a) = Polynomial.monomial n (hasseZ4 i a) := by
  apply Polynomial.ext
  intro k
  rw [coeff_hasseZ5,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
  simp only [Finsupp.single_apply]; split <;> simp
lemma pack_z (i : ℕ) (H : Poly5) : pderiv 3 (pack BaseField (hasseZ5 i H)) =
    (i+1) • pack BaseField (hasseZ5 (i+1) H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg => rw [hasseZ5_add,map_add,map_add,hf,hg,hasseZ5_add,map_add]; simp only [nsmul_eq_mul,mul_add]
  | monomial n a =>
    rw [slice_mono,slice_mono,←Polynomial.C_mul_X_pow_eq_monomial,
      ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
      pderiv_pow,pderiv_X_of_ne (by decide : (4:Fin 5) ≠ 3)]
    have h := pderiv_rename (Fin.castSucc_injective 4) 3 (hasseZ4 i a)
    change pderiv 3 (rename Fin.castSucc (hasseZ4 i a)) = _ at h
    rw [h,zstep,map_mul,map_natCast,map_mul,map_pow,pack_C,pack_X,nsmul_eq_mul]
    simp only [smul_eq_mul]
    ring
lemma pack_z_iter (i : ℕ) (H : Poly5) : (pderiv 3)^[i] (pack BaseField H) =
    i.factorial • pack BaseField (hasseZ5 i H) := by
  induction i with
  | zero =>
    have h : hasseZ5 0 H = H := by ext j; rw [coeff_hasseZ5,hasseZ4_zero]
    simp [h]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,map_nsmul,pack_z,smul_smul,Nat.factorial_succ,mul_comm]
lemma pack_v_iter (j : ℕ) (H : Poly5) : (pderiv 4)^[j] (pack BaseField H) =
    j.factorial • pack BaseField (Polynomial.hasseDeriv j H) := by
  have h : (pderiv 4)^[j] (pack BaseField H) = pack BaseField ((Polynomial.derivative)^[j] H) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,pack_v,Function.iterate_succ_apply']
  rw [h,←Polynomial.factorial_smul_hasseDeriv]
  change pack BaseField (j.factorial • Polynomial.hasseDeriv j H) = _
  rw [map_nsmul]
end Atlas71.Physical
end
end

/- AtlasEntry71 -/
section
/- Physical derivative transport adapted from FullDecay7054 and FullTransport7054. -/
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
open Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 hasseZ5)
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}
private def shiftMap (S:Polynomial Geom):Row 3 →+* Row 3:=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i))
private theorem shift_partial (S:Polynomial Geom) (i:Fin 3) (P:Row 3) :
    shiftJet (MvPolynomial.pderiv i P) S = MvPolynomial.pderiv i (shiftJet P S):=by
  classical
  change shiftMap S (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (shiftMap S P)
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftMap]
  | add P Q hP hQ => simp [map_add,hP,hQ]
  | mul_X P j ih =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,
      MvPolynomial.pderiv_mul]
    by_cases hj:j = i
    · subst j
      simp [shiftMap,map_add]
    · simp [shiftMap,map_add,MvPolynomial.pderiv_X_of_ne hj]
private theorem atJet_eq_shift_constant (P : Row 3) (S : (Polynomial Geom)) :
    atJet P S = (shiftJet P S).coeff 0 := by
  let f := MvPolynomial.C (σ := Fin 3) (R := (Polynomial Geom))
  let g : Fin 3 → Row 3 := fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)
  change (MvPolynomial.eval (jet S)) P =
    (MvPolynomial.constantCoeff.comp (MvPolynomial.eval₂Hom f g)) P
  congr 1
  ext <;> simp [f, g]
theorem orderAt_vanishes {P : Row 3} {S : (Polynomial Geom)} {l : ℕ}
    (hl : 0 < l) (h : OrderAt P S l) : atJet P S = 0 := by
  rw [atJet_eq_shift_constant]
  by_contra he
  have h0 := h 0 (MvPolynomial.mem_support_iff.mpr he)
  simp at h0
  omega
lemma step_vanish (i : Fin 3) {T : Row 3} {S : Polynomial Geom}
    (h : OrderAt T S (m+1)) : OrderAt (MvPolynomial.pderiv i T) S m := by
  intro t ht
  rw [shift_partial,MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at ht
  have ht' : (shiftJet T S).coeff (t + Finsupp.single i 1) ≠ 0 :=
    fun hz => ht (by simp [hz])
  have hl := h _ (MvPolynomial.mem_support_iff.mpr ht')
  rw [Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at hl
  omega
lemma row_partial (P : Source2) (i : Fin 3) (z : K) :
    specialize (MvPolynomial.pderiv i P) z = MvPolynomial.pderiv i (specialize P z) := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f j ih =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,MvPolynomial.pderiv_mul]
    by_cases hj : j = i
    · subst j; simp
    · simp [MvPolynomial.pderiv_X_of_ne hj]
lemma zero_at (P : Source2) (z : K) (σ : Polynomial K)
    (h : OrderAt (specialize P z) (liftPoly σ) 1) : evalAt2 P z σ = 0 := by
  have h0 := orderAt_vanishes (by decide) h
  rwa [atJet_eq] at h0
abbrev entry (P : Source2) : Jets5 := pack BaseField (sourceToPoly5 P)
lemma label_z (P : Source2) :
    MvPolynomial.pderiv 3 (entry P) = entry (src 0 P) := by
  have h := pack_z_iter 1 (sourceToPoly5 P)
  rw [← sourceToPoly5_hasseZ,hasse_seed] at h
  simpa [entry] using h
lemma label_v (P : Source2) :
    MvPolynomial.pderiv 4 (entry P) = entry (src 1 P) := by
  have h := pack_v_iter 1 (sourceToPoly5 P)
  rw [← sourceToPoly5_hasseV,hasse_seed] at h
  simpa [entry] using h
def head3 (i : Fin 3) : Fin 5 := i.castSucc.castSucc
lemma on_seed (i : Fin 3) (u : SeedPoly) :
    MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 u)) = 0 := by
  induction u using MvPolynomial.induction_on with
  | C c => simp [seedToPoly5,pack_C]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_zero]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 (MvPolynomial.X j))) = 0 := by
      fin_cases j <;> fin_cases i <;>
        simp [seedToPoly5,pack_X,pack_C,head3,MvPolynomial.pderiv_X]
    rw [map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he]
    simp
lemma on_coefficient (i : Fin 3) (v : Polynomial SeedPoly) :
    MvPolynomial.pderiv (head3 i) (pack BaseField (polySeedToPoly5 v)) = 0 := by
  induction v using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_zero]
  | monomial m r =>
    have hc : polySeedToPoly5 (Polynomial.C r) = seedToPoly5 r := by simp [polySeedToPoly5]
    have hx : polySeedToPoly5 Polynomial.X =
        Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)) :=
      by simp [polySeedToPoly5]
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
      MvPolynomial.pderiv_mul,on_seed,pack_C]
    simp [MvPolynomial.pderiv_pow]
lemma head_entry (j : Fin 3) : entry (MvPolynomial.X j) = MvPolynomial.X (head3 j) := by
  fin_cases j <;> simp [entry,head3,sourceToPoly5,pack_C]
lemma head_partial (i : Fin 3) (P : Source2) :
    MvPolynomial.pderiv (head3 i) (entry P) = entry (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa [entry,sourceToPoly5] using on_coefficient i r
  | add f g hf hg =>
    unfold entry at *
    rw [map_add,map_add,map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head3 i) (entry (MvPolynomial.X j)) =
        entry (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      rw [head_entry]
      by_cases h : j = i
      · subst j;simp [entry]
      have hj : head3 j ≠ head3 i := fun eq => h (Fin.castSucc_injective 3 (Fin.castSucc_injective 4 eq))
      rw [MvPolynomial.pderiv_X_of_ne h,MvPolynomial.pderiv_X_of_ne hj]
      simp [entry]
    unfold entry at *
    rw [map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he,MvPolynomial.pderiv_mul,map_add,
      map_add,map_mul,map_mul,map_mul,map_mul]
end
end Atlas71.Physical
end

/- AtlasPhysicalEntry71 -/
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
open Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 hasseZ5)
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}
open Koala73.Slices Koala73.Slices.Orbit
open Koala7000.FloorBeforeFrob (coeff_zCoeff sourceToPoly5_caps)
open Iris71.Geo (slots physicalPoint)
variable {U : Submodule L Source2} {i : ℕ}
theorem entry_independent {f : Fin n → Source2}
    (hf : LinearIndependent BaseField (fun a (j l : ℕ) => slice (f a) j l)) :
    LinearIndependent BaseField (entry ∘ f) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  have he := congrArg (pack BaseField).symm hc
  simp only [map_sum,map_smul,Function.comp_apply,entry,AlgEquiv.symm_apply_apply,map_zero] at he
  apply hf
  funext j l
  ext u
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul,slice,coeff_zCoeff,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero]
  split_ifs with hu
  · have h' := congrArg (fun F : Koala7000.FloorBeforeFrob.Poly5 =>
      (F.coeff l).coeff (u + Finsupp.single (3 : Fin 4) j)) he
    simpa only [Polynomial.finsetSum_coeff,Polynomial.coeff_smul,MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul,Polynomial.coeff_zero,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero] using h'
  · simp
theorem entry_box (hp : P ∈ layer U h i) :
    entry P ∈ boxSpace slots BaseField 11000 3608 ![352000,24750] := by
  have hh := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
  apply (mem_restrictSupport_iff _).mpr
  intro r hr
  obtain ⟨hd,_,hw,ha,hb⟩ := box5 (d:=11000) (w:=3608) (t:=3608)
    (u:=3608/2) (a:=352000) (b:=24750) hh hr
  refine ⟨hd,hw,?_⟩
  intro j; fin_cases j
  · exact ha
  · exact hb
abbrev emb := algebraMap (Polynomial L) BaseField
theorem eval_seed_at (u : SeedPoly) (v : L) (n : ℕ) (a b c : BaseField) :
    MvPolynomial.aeval ![a,b,c,emb (Polynomial.C v),(emb (Polynomial.C v))^n]
      (pack BaseField (seedToPoly5 u)) =
      emb (Polynomial.C (MvPolynomial.aeval (R:=L) ![v,v^n] u)) := by
  induction u using MvPolynomial.induction_on with
  | C x => simp [seedToPoly5,pack_C,emb]
  | add f j hf hj => simp only [map_add,hf,hj]
  | mul_X f j hf =>
    rw [map_mul,map_mul,map_mul,hf,map_mul,map_mul,map_mul]
    congr 1
    fin_cases j <;> simp [seedToPoly5,pack_C,pack_X]
theorem eval_seed (g : Decoders) (w z : K) (u : SeedPoly) :
    aeval (physicalPoint g w z) (pack BaseField (seedToPoly5 u)) =
      emb (Polynomial.C (evalSeedAt (z-w) u)) := by
  have hh := eval_seed_at u (algebraMap K L (z-w)) p
    (emb (liftPoly (g z))) (emb (liftPoly (g z)).derivative)
    (emb (Polynomial.hasseDeriv 2 (liftPoly (g z))))
  unfold physicalPoint evalSeedAt seedPair
  rw [show Iris71.Geo.p7000 = p by rfl]
  exact hh
theorem eval_coefficient (g : Decoders) (w z : K) (u : Polynomial SeedPoly) :
    aeval (physicalPoint g w z) (pack BaseField (polySeedToPoly5 u)) =
      emb (u.map (evalSeedAt (z-w))) := by
  induction u using Polynomial.induction_on' with
  | add f j hf hj => simp only [map_add,hf,hj,Polynomial.map_add]
  | monomial n r =>
    have hc : polySeedToPoly5 (Polynomial.C r) = seedToPoly5 r := by simp [polySeedToPoly5]
    have hx : polySeedToPoly5 Polynomial.X =
        Polynomial.C (MvPolynomial.C (emb Polynomial.X)) := by simp [polySeedToPoly5,emb]
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
      map_mul,map_pow,eval_seed,pack_C,rename_C,MvPolynomial.aeval_C,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,map_mul,map_pow]
    rfl
theorem eval_entry (g : Decoders) (w z : K) (P : Source2) :
    aeval (physicalPoint g w z) (entry P) = emb (evalAt2 P (z-w) (g z)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [Koala6971.Order2.evalAt2_C]
    simpa only [entry,sourceToPoly5,MvPolynomial.eval₂Hom_C] using eval_coefficient g w z c
  | add f j hf hj => simp only [entry,map_add,Koala6971.Order2.evalAt2_add] at *;rw [hf,hj]
  | mul_X f j hf =>
    rw [Koala6971.Order2.evalAt2_mul,map_mul]
    have h : entry (f * MvPolynomial.X j) = entry f * entry (MvPolynomial.X j) := by simp [entry]
    rw [h,map_mul,hf,head_entry,MvPolynomial.aeval_X]
    congr 1
    fin_cases j <;> simp [physicalPoint,head3,evalAt2,hasse2,emb]
end
end Atlas71.Physical
end

/- AtlasContact71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m a b : ℕ} {U : Submodule L Source2} {P : Source2}
variable {g : Decoders} {t : Finset K} {w z : K} {d : Fin 5 →₀ ℕ}
def headSize (d : Fin 5 →₀ ℕ) := d 0 + d 1 + d 2
def tailSize (d : Fin 5 →₀ ℕ) := d 3 + d 4
theorem remove_support {x : Fin 5 → BaseField} {j : Fin 5} {F : Jets5}
    (hd : d ∈ (around x F).support) (hp : 0 < d j) (hc : d j < p7000) :
    d - Finsupp.single j 1 ∈ (around x (pderiv j F)).support := by
  rw [around_partial]
  exact support_remove hd hp fun hh => (not_le.mpr hc)
    (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff BaseField p7000 _).mp hh))
theorem jet_support (hz : tailSize d = 0) (he : headSize d = m) (hm : m < p7000)
    (ho : OrderAt (specialize P (z-w)) (liftPoly (g z)) (m+1))
    (hd : d ∈ (around (physicalPoint g w z) (entry P)).support) : False := by
  induction m generalizing P d with
  | zero =>
    have h₀ : d = 0 := by
      unfold headSize at he
      unfold tailSize at hz
      ext j
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [Finsupp.zero_apply] <;> omega
    rw [h₀,mem_support_iff,around_eval,eval_entry,zero_at P (z-w) (g z) ho,map_zero] at hd
    exact hd rfl
  | succ m ih =>
    have hex : ∃ j : Fin 3, 0 < d (head3 j) := by
      unfold headSize at he
      have : 0 < d 0 ∨ 0 < d 1 ∨ 0 < d 2 := by omega
      rcases this with h|h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    obtain ⟨j,hj⟩ := hex
    have h₀ : head3 j = 0 ∨ head3 j = 1 ∨ head3 j = 2 := by
      fin_cases j <;> decide
    have hc : d (head3 j) < p7000 := by
      unfold headSize at he;rcases h₀ with h|h|h <;> rw [h] <;> omega
    have hd' := remove_support hd hj hc
    rw [head_partial] at hd'
    refine ih ?_ ?_ (by omega) ?_ hd'
    · rcases h₀ with h|h|h <;> simpa [tailSize,h] using hz
    · unfold headSize at he
      rcases h₀ with h|h|h <;> rw [h] at hj <;> simp [headSize,h] <;> omega
    · rw [row_partial]
      exact step_vanish _ ho
theorem z_mixed (P : Source2) (a b : ℕ) :
    pderiv 3 (entry (mixed a b P)) = entry (mixed (a+1) b P) := by
  rw [label_z,Koala7054.Contact.mixed,Koala7054.Contact.mixed,(seed_comm 0 1).iterate_right b _,Function.iterate_succ_apply']
theorem v_mixed (P : Source2) (a b : ℕ) :
    pderiv 4 (entry (mixed a b P)) = entry (mixed a (b+1) P) := by
  rw [label_v,Koala7054.Contact.mixed,Koala7054.Contact.mixed,Function.iterate_succ_apply']
theorem Supply.tag_support (s : Supply g w t h U) (hi : i < horizon h) (hp : P ∈ layer U h i)
    (hz : z ∈ t) (ht : tailSize d = m)
    (hm : (47400+h)*headSize d + 3*h*(m+a+b) ≤ i)
    (hd : d ∈ (around (physicalPoint g w z) (entry (mixed a b P))).support) : False := by
  have hx : i < p7000 := by
    have := s.hi
    unfold horizon at hi
    change i < 2130706433; omega
  have hh : 1 ≤ 3*h := by have := s.lo;omega
  induction m generalizing a b d with
  | zero =>
    have hm' : headSize d < p7000 :=
      lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (by omega : 0 < 47400+h)).trans
        ((Nat.le_add_right _ _).trans hm)) hx
    exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _ (by simpa using hm)) hd
  | succ m ih =>
    have hc : m+1 < p7000 :=
      lt_of_le_of_lt ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_mul_of_pos_left _ hh).trans ((Nat.le_add_left _ _).trans hm)))) hx
    unfold tailSize at ht
    by_cases hz₃ : 0 < d 3
    · have hd' := remove_support hd hz₃ (by omega)
      rw [z_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize];omega
      · simp [headSize] at hm ⊢
        rw [show m+(a+1)=m+1+a by omega];exact hm
    · have hd' := remove_support hd (by omega : 0 < d 4) (by omega)
      rw [v_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize];omega
      · simp [headSize] at hm ⊢
        rw [show m+a+(b+1)=m+1+a+b by omega];exact hm
def loadWeights (G C : ℕ) : Fin 5 → ℕ := ![G,G,G,C,C]
theorem weight_formula (G C : ℕ) (d : Fin 5 →₀ ℕ) :
    Finsupp.weight (loadWeights G C) d = G*headSize d + C*tailSize d := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_five,loadWeights,headSize,tailSize]
  ring
theorem Supply.level_order (s : Supply g w t h U) (hi : i < horizon h) (hp : P ∈ layer U h i)
    (hz : z ∈ t) :
    WOrd (loadWeights (47400+h) (3*h)) (physicalPoint g w z) (entry P) (i+1) := by
  intro d hd
  rw [weight_formula]
  by_contra! hc
  exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical
end
end

/- AtlasFiltration71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ ι K L : Type} [Field K] [Field L]
local notation "R" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)}
variable (e : (Fin 3 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → K))
def sections (w : σ → ℕ) (t : ℕ) : Submodule K R where
  carrier := {f | f ∈ boxSpace e K 11000 3608 A ∧ ∀ x ∈ Γ, WOrd w x f t}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => WOrd.zero _ _ _⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1,fun x hx => (hf.2 x hx).add (hg.2 x hx)⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1,fun x hx => (hf.2 x hx).smul c⟩
theorem sections_le (w : σ → ℕ) (t : ℕ) :
    sections e A Γ w t ≤ boxSpace e K 11000 3608 A := fun _ hf => hf.1
instance finite_sections [Fintype σ] [Fintype ι] (w : σ → ℕ) (t : ℕ) :
    Module.Finite K (sections e A Γ w t) := by
  have := (box_good e K 11000 3608 A).2
  exact Submodule.finiteDimensional_of_le (sections_le e A Γ w t)
def filtration (T : ℕ) (hw : ∀ i, 0 < w i) : Net K σ where
  w := w
  T := T
  V := sections e A Γ w
  initial := ⟨box_one e,fun _ _ _ _ => Nat.zero_le _⟩
  nested := fun _ _ h _ hf => ⟨hf.1,fun x hx => (hf.2 x hx).lower h⟩
  derive := fun _ _ hf i => ⟨box_partial e hf.1 i,fun x hx => (hf.2 x hx).partial i⟩
  bound := hw
theorem sample_top {x : σ → K} (hx : x ∈ Γ) (T : ℕ) (hw : ∀ i, 0 < w i) :
    (filtration e A Γ T hw).top (RingHom.ker ((aeval x : MvPolynomial σ K →ₐ[K] K))) = 0 := by
  let N := filtration e A Γ T hw
  let I := RingHom.ker ((aeval x : MvPolynomial σ K →ₐ[K] K))
  have hh : I ≠ ⊤ := by
    intro h
    have h₁ : aeval x (1 : R) = 0 := (Ideal.eq_top_iff_one I).mp h
    simp at h₁
  obtain ⟨f,hf,hn⟩ := N.attain hh
  exact Nat.eq_zero_of_not_pos fun ht => hn ((hf.2 x hx).vanish ht)
theorem sections_rank [Fintype σ] [Fintype ι] [Algebra L K] (ord : MonomialOrder σ)
    (n : ℕ) (p : Fin n → MvPolynomial σ L)
    (li : LinearIndependent L p) (hb : ∀ j, p j ∈ boxSpace e L 11000 3608 A)
    (ho : ∀ j x, x ∈ Γ → ∃ y : σ → L, algebraMap L K ∘ y = x ∧ WOrd w y (p j) t) :
    n ≤ Module.finrank K (sections e A Γ w t) := by
  let V := Submodule.span L (Set.range p)
  have hn : n = Module.finrank L V := by
    simpa [V] using (finrank_span_eq_card li).symm
  rw [hn]
  have : Module.Finite L V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  apply larger_rank K ord
  have h : V ≤ ((sections e A Γ w t).restrictScalars L).comap
      (MvPolynomial.mapAlgHom (Algebra.ofId L K)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change MvPolynomial.map (algebraMap L K) (p j) ∈ sections e A Γ w t
    refine ⟨(mem_restrictSupport_iff _).mpr
      (Set.Subset.trans (support_map_subset _ _) ((mem_restrictSupport_iff _).mp (hb j))),?_⟩
    intro x hx
    obtain ⟨y,rfl,hy⟩ := ho j x hx
    exact hy.map _
  exact fun f hf => h hf
end Atlas71.Multi
end
end
