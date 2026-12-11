import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleVector
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableEndpoints
import ProximityPrize.SubmissionBinaryLower.NativePlaceZeroMiddleSimple6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle

open Polynomial B6401Params B6401FactorBound B6402HardFactor B6407IntFarkas B6407T4Rows
open B6407Table4Common B6407Table4NonK B6407NativePlace B6407NativeLabelAssembly
open B6407ExteriorNative B6407ExteriorHasse B6407P0Profile B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

set_option maxRecDepth 6500
set_option maxHeartbeats 3200000

def rows (rGt r4g4 : Bool) (bCase : Fin 6) : Array SparseRow × Array SparseRow :=
  buildT4ARows (.b1c1 rGt r4g4 bCase.val) 5242874 1048575 28 5 0 1 1 1

/-- The coordinates needed to link the row witness to the physical profile.
The three fit counters use the exact construction in the native branch proof. -/
structure Witness (D : KerD45Data) (S : KerD45Syzygy D) where
  rGt : Bool
  r4g4 : Bool
  bCase : Fin 6
  point : Fin 21 → ℚ
  e1 : ℕ
  e2 : ℕ
  erem : ℕ
  s2e : ℕ
  s3ext : ℕ
  s3e2 : ℕ
  nonnegative : ∀ j, 0 ≤ point j
  n0 : point 0 = D.n0 / (N : ℚ)
  n1 : point 1 = D.n1 / (N : ℚ)
  n2 : point 2 = D.n2 / (N : ℚ)
  n3 : point 3 = D.n3 / (N : ℚ)
  nt : point 4 = D.nt / (N : ℚ)
  a0 : point 5 = D.a0 / (N : ℚ)
  a1 : point 6 = D.a1 / (N : ℚ)
  a2 : point 7 = D.a2 / (N : ℚ)
  a3 : point 8 = D.a3 / (N : ℚ)
  p : point 9 = (2 * S.p.natDegree : ℚ) / N
  leading : point 10 = (D.gj 2).natDegree / (N : ℚ)
  M20 : point 11 = S.M20.natDegree / (N : ℚ)
  R : point 12 = S.R.natDegree / (N : ℚ)
  UP : point 13 = S.UP.natDegree / (N : ℚ)
  fit1 : point 14 = e1 / (N : ℚ)
  fit2 : point 15 = e2 / (N : ℚ)
  fitRemainder : point 16 = erem / (N : ℚ)
  H1 : point 17 = S.H1.natDegree / (N : ℚ)
  D1 : point 18 = S.D1.natDegree / (N : ℚ)
  pad : point 19 = 0
  weight : point 20 = D.W_F / (wY : ℚ)
  upper : ∀ r ∈ (rows rGt r4g4 bCase).1.toList, RowSatLe point r
  equal : ∀ r ∈ (rows rGt r4g4 bCase).2.toList, RowSatEq point r
  e1Bound : (Finset.univ.filter fun i : I => D.k i = 1 ∧ (D.gj 2).eval (BinaryIRSProfile.domain i) = 0).card ≤
    e1 + erem + S.D1.natDegree
  h16Strong : (bCase.val = 0 ∨ bCase.val = 2 ∨ bCase.val = 4) →
    (((D.gj 2).natDegree : ℤ) - (S.H1.natDegree : ℤ) + 2 * (D.n1 : ℤ) + 3 * (D.n2 : ℤ) - (D.n3 : ℤ) -
      4 * (D.nt : ℤ) - (D.n0 : ℤ) - 6 * (e1 : ℤ) - 8 * (e2 : ℤ) - 3 * (erem : ℤ) +
      (S.D1.natDegree : ℤ) + 3 * (s2e : ℤ) + 4 * (s3e2 : ℤ) ≤ 0)
  simpleBound : (bCase.val = 0 ∨ bCase.val = 2 ∨ bCase.val = 4) →
    ((((D.gj 2).map (algebraMap K (AlgebraicClosure K))).roots.toFinset.filter fun a =>
      ((D.gj 2).map (algebraMap K (AlgebraicClosure K))).rootMultiplicity a = 1).card ≤
      s2e + D.n0 + e1 + D.n3 + D.nt + erem + S.D1.natDegree)
  tripleBound : (bCase.val = 0 ∨ bCase.val = 2 ∨ bCase.val = 4) →
    ((((D.gj 2).map (algebraMap K (AlgebraicClosure K))).roots.toFinset.filter fun a =>
      ((D.gj 2).map (algebraMap K (AlgebraicClosure K))).rootMultiplicity a = 3).card ≤
      s3ext + s3e2 + D.n0 + e1 + D.n3 + D.nt + erem + S.D1.natDegree)
  s3_p_bound : (bCase.val = 0 ∨ bCase.val = 2 ∨ bCase.val = 4) → s3ext ≤ S.p.natDegree
  wb_elim : (bCase.val = 0 ∨ bCase.val = 2 ∨ bCase.val = 4) →
    ((6 * (S.p.natDegree : ℤ) - 2 * (S.D1.natDegree : ℤ) ≤
        2 * (((D.gj 2).natDegree : ℤ) + (D.n0 : ℤ) + (e1 : ℤ) + (e2 : ℤ) +
          ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1 : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2 : ℤ)))) ∨
     (34 * (s3ext : ℤ) ≤
        4 * ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1 : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2 : ℤ)) +
        2 * ((D.gj 2).natDegree : ℤ) + 2 * ((D.n0 : ℤ) + (e1 : ℤ) + (e2 : ℤ))) ∨
     (16 * (s3ext : ℤ) ≤
        2 * ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1 : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2 : ℤ)) +
        2 * (S.p.natDegree : ℤ)))

theorem realize {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0 = 0)
    (m21 : S.M21 = 0) (window : Window D) : Nonempty (Witness D S) := by
  obtain ⟨a,b,c,hc,e1,e2,erem,s2e,s3ext,s3e2,x,nn,x0,x1,x2,x3,x4,x5,x6,x7,x8,xw,
      x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,ub,eq,he1b,hh16⟩ :=
    table4_b1c1_sat_degrees S p0 m21 5242874 1048575 28 5 0 1 1 1
      (by decide) (by decide) (by decide) (by decide) Window.lower window.upper
      (by simpa using window.gapLo) (by omega)
  exact ⟨⟨a,b,⟨c,hc⟩,x,e1,e2,erem,s2e,s3ext,s3e2,nn,x0,x1,x2,x3,x4,x5,x6,x7,x8,
    x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,xw,
    fun r hr => (ub r hr).2, fun r hr => (eq r hr).2, he1b,
    fun hb => (hh16 hb).1, fun hb => (hh16 hb).2.1, fun hb => (hh16 hb).2.2.1,
    fun hb => (hh16 hb).2.2.2.1, fun hb => (hh16 hb).2.2.2.2⟩⟩

theorem native_three_tax {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (middle : d.D.gj 1 = 0) :
    let D := d.D
    let tax := ((denominator (D.gj 2)).natDegree : ℤ)
    let gap := G_val D.W_F D.k D.Az
    3 * tax ≤ (D.gj 2).natDegree + 2 * (D.n0 + D.n3 + (gap - D.a0) +
      (nativeFiniteOneSites D).card) ∧
    3 * tax ≤ (D.gj 2).natDegree + 2 * (D.n0 + D.n3 + (gap - D.a0) + D.a1) := by
  have budget := low_representative_zero_middle_simple_root_budget d low geom middle
  dsimp only at budget ⊢
  have on := Int.ofNat_le.mpr (min_le_left (nativeFiniteOneSites d.D).card d.D.a1)
  have fit := Int.ofNat_le.mpr (min_le_right (nativeFiniteOneSites d.D).card d.D.a1)
  constructor <;> linarith only [budget, on, fit]

noncomputable def tax (D : KerD45Data) : ℕ := (denominator (D.gj 2)).natDegree

noncomputable def exceptional (D : KerD45Data) : ℕ := B6407H16Total.nativeExceptional D

noncomputable def finiteOnes (D : KerD45Data) : ℕ := (nativeFiniteOneSites D).card



theorem finiteOnes_le (D : KerD45Data) : finiteOnes D ≤ D.n1 := by
  change (nativeFiniteOneSites D).card ≤ _
  unfold nativeFiniteOneSites KerD45Data.n1
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩


theorem finiteOnes_le_e1_erem_D1 {D : KerD45Data} {S : KerD45Syzygy D} (w : Witness D S) :
    finiteOnes D ≤ w.e1 + w.erem + S.D1.natDegree := by
  refine (Finset.card_le_card ?_).trans w.e1Bound
  intro i hi
  simp only [nativeFiniteOneSites, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, ((slope_fibre_zero_iff_of_positive (D := D) i (by omega) (by omega)).mp hi.2).1⟩


theorem tax_le_s2e {D : KerD45Data} {S : KerD45Syzygy D} (w : Witness D S)
    (hb : w.bCase.val = 0 ∨ w.bCase.val = 2 ∨ w.bCase.val = 4) :
    3 * tax D ≤ (D.gj 2).natDegree +
      2 * (w.s2e + D.n0 + w.e1 + D.n3 + D.nt + w.erem + S.D1.natDegree) := by
  classical
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let T : Finset (AlgebraicClosure K) := ((D.gj 2).map ι).roots.toFinset
  have hodd := reduced_leading_degree_eq_odd_sum ι (D.gj 2) D.g2_ne_zero T (Finset.Subset.refl T)
  have hpt : ∀ x ∈ T,
      3 * (((D.gj 2).map ι).rootMultiplicity x % 2) ≤
        ((D.gj 2).map ι).rootMultiplicity x +
        (if ((D.gj 2).map ι).rootMultiplicity x = 1 then (2 : ℕ) else 0) := by
    intro x _; split_ifs <;> omega
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, ← hodd, Finset.sum_add_distrib] at hsum
  have hfilt : (∑ x ∈ T, if ((D.gj 2).map ι).rootMultiplicity x = 1 then (2 : ℕ) else 0) =
      2 * (T.filter fun x => ((D.gj 2).map ι).rootMultiplicity x = 1).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hdeg := sum_multiplicities_le_degree ((D.gj 2).map ι) T
  rw [natDegree_map_eq_of_injective ι.injective] at hdeg
  have hs := w.simpleBound hb
  change (T.filter fun x => ((D.gj 2).map ι).rootMultiplicity x = 1).card ≤ _ at hs
  rw [hfilt] at hsum
  unfold tax
  omega

theorem five_tax_le_s3 {D : KerD45Data} {S : KerD45Syzygy D} (w : Witness D S)
    (hb : w.bCase.val = 0 ∨ w.bCase.val = 2 ∨ w.bCase.val = 4) :
    5 * tax D ≤ (D.gj 2).natDegree + 4 * w.s2e + 2 * w.s3ext + 2 * w.s3e2 +
      6 * (D.n0 + w.e1 + D.n3 + D.nt + w.erem + S.D1.natDegree) := by
  classical
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let T : Finset (AlgebraicClosure K) := ((D.gj 2).map ι).roots.toFinset
  have hodd := reduced_leading_degree_eq_odd_sum ι (D.gj 2) D.g2_ne_zero T (Finset.Subset.refl T)
  have hpt : ∀ x ∈ T,
      5 * (((D.gj 2).map ι).rootMultiplicity x % 2) ≤
        ((D.gj 2).map ι).rootMultiplicity x +
        (if ((D.gj 2).map ι).rootMultiplicity x = 1 then (4 : ℕ) else 0) +
        (if ((D.gj 2).map ι).rootMultiplicity x = 3 then (2 : ℕ) else 0) := by
    intro x _; split_ifs <;> omega
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, ← hodd, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hfilt1 : (∑ x ∈ T, if ((D.gj 2).map ι).rootMultiplicity x = 1 then (4 : ℕ) else 0) =
      4 * (T.filter fun x => ((D.gj 2).map ι).rootMultiplicity x = 1).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hfilt3 : (∑ x ∈ T, if ((D.gj 2).map ι).rootMultiplicity x = 3 then (2 : ℕ) else 0) =
      2 * (T.filter fun x => ((D.gj 2).map ι).rootMultiplicity x = 3).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hdeg := sum_multiplicities_le_degree ((D.gj 2).map ι) T
  rw [natDegree_map_eq_of_injective ι.injective] at hdeg
  have hs1 := w.simpleBound hb
  have hs3 := w.tripleBound hb
  change (T.filter fun x => ((D.gj 2).map ι).rootMultiplicity x = 1).card ≤ _ at hs1
  change (T.filter fun x => ((D.gj 2).map ι).rootMultiplicity x = 3).card ≤ _ at hs3
  rw [hfilt1, hfilt3] at hsum
  unfold tax
  omega

theorem native_charge {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d) :
    exceptional d.D + 3*d.D.n3 ≤ 45000 := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have n3 := (B6407GateOrdinary.same_counts d cap).2.2.2
  have ex := congrArg Finset.card (native_representative_marker_sites d).2
  rw [nativeExceptionalTwoSites_fibre] at ex
  change exceptional d.D = (B6407LabelAlphabet.exceptions f).card at ex
  change d.D.n3 = (B6407LabelAlphabet.forced f).card at n3
  have h := window.charge
  unfold B6407LabelAlphabet.charge at h
  rw [←ex,←n3] at h
  omega



end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
