-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky027
import ProximityPrize.SubmissionLower.LegacyPart178
import ProximityPrize.SubmissionLower.SummitChart7101

set_option autoImplicit false
set_option Elab.async true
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
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
namespace Atlas71.Physical
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker


/-- Verify a sum on a consecutive range by its scaled first difference.
The factor 60 clears all denominators of the antiderivatives used below. -/
private theorem extendCols (f : ℕ → ℤ) (m n : ℕ) (p : ℕ → ℤ)
    (a b : ℤ) (ha : tally f m = a)
    (hd : ∀ k : ℕ, k < n → 60 * f (m+k) = p (k+1) - p k)
    (hb : 60*b = 60*a + (p n - p 0)) : tally f (m+n) = b := by
  suffices he : 60 * tally f (m+n) = 60 * tally f m + (p n - p 0) by
    rw [ha, ← hb] at he
    omega
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    rw [Nat.add_succ, tally, mul_add, h₀, hd n (Nat.lt_succ_self _)]
    ring

/-- Pair consecutive columns in the middle range where the two clipped
lengths agree. This removes a division by two from the summand. -/
private theorem extendPairs (f : ℕ → ℤ) (m n : ℕ) (p : ℕ → ℤ)
    (a b : ℤ) (ha : tally f m = a)
    (hd : ∀ k : ℕ, k < n →
      60 * (f (m+2*k) + f (m+2*k+1)) = p (k+1) - p k)
    (hb : 60*b = 60*a + (p n - p 0)) : tally f (m+2*n) = b := by
  suffices he : 60 * tally f (m+2*n) = 60 * tally f m + (p n - p 0) by
    rw [ha, ← hb] at he
    omega
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    rw [show m+2*n.succ = m+2*n+1+1 by omega, tally, tally, add_assoc,
      mul_add, h₀, hd n (Nat.lt_succ_self _)]
    ring

private theorem tableParts {a b c d x y z v : ℤ}
    (ha : a = x) (hb : b = y) (hc : c = z) (hd : d = v) :
    Table.mk a b c d = Table.mk x y z v := by rw [ha, hb, hc, hd]

private theorem sumAtoms0 : tally (fun a => (atoms 88021 28892 a : ℤ)) 14447 = 8181321537424 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)) 0 14447
    (fun i => let x := (i:ℤ); -20*x^3 + 2640660*x^2 + 2640680*x)
    0 8181321537424 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [atoms, hr0]
  push_cast [Nat.cast_sub ht]
  ring

private theorem sumAtoms1 : tally (fun a => (atoms 88021 28892 a : ℤ)) 28893 = 15356474362984 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)) 14447 14446
    (fun i => let x := (i:ℤ); 20*x^3 - 2640660*x^2 + 63774507640*x)
    8181321537424 15356474362984 sumAtoms0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [atoms, hr0]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem sumDegree0 : tally (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 14447 = 797709452572228056 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 0 14447
    (fun i => let x := (i:ℤ); -15*x^4 + 30*x^3 + 232433533875*x^2 + 232433533830*x)
    0 797709452572228056 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [atoms, hr0]
  push_cast [Nat.cast_sub ht]
  ring

private theorem sumDegree1 : tally (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 28893 = 1566271477098913416 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 14447 14446
    (fun i => let x := (i:ℤ); 15*x^4 + 288910*x^3 - 238694574735*x^2 + 6534814362041810*x)
    797709452572228056 1566271477098913416 sumDegree0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [atoms, hr0]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem sumIncome0 : tally (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 14447 = 232744048579890456 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 0 14447
    (fun i => let x := (i:ℤ); -45*x^4 + 5281350*x^3 + 45*x^2 - 5281350*x)
    0 232744048579890456 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [atoms, hr0]
  push_cast [Nat.cast_sub ht]
  ring

private theorem sumIncome1 : tally (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 28893 = 577046461684038576 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 14447 14446
    (fun i => let x := (i:ℤ); 15*x^4 - 893670*x^3 - 82554989595*x^2 + 2763891499796250*x)
    232744048579890456 577046461684038576 sumIncome0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [atoms, hr0]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem sumSpread0 : tally (spread 88021 28892) 14447 = 212999931019363424629056 := by
  refine extendCols (spread 88021 28892) 0 14447
    (fun i => let x := (i:ℤ); -960*x^5 + 142192560*x^4 - 5111618309520*x^3 + 108288489331276800*x^2 + 108293601091779840*x)
    0 212999931019363424629056 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [spread, atoms, hr0]
  push_cast [Nat.cast_sub ht]
  ring

private theorem sumSpread1 : tally (spread 88021 28892) 28893 = 369979375806035561475168 := by
  refine extendCols (spread 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); 384*x^5 - 47611920*x^4 + 1759252833360*x^3 - 70781476543231200*x^2 + 1434186357441465245376*x)
    212999931019363424629056 369979375806035561475168 sumSpread0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [spread, atoms, hr0]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem sumNodes0 : tally (columnRank 64566 88021 28892) 1812 = 72225034727011152 := by
  refine extendCols (columnRank 64566 88021 28892) 0 1812
    (fun i => let x := (i:ℤ); 240*x^4 - 54279480*x^3 + 1416628643880*x^2 + 1416682923600*x)
    0 72225034727011152 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64566:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius
    omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem sumNodes1 : tally (columnRank 64566 88021 28892) 5436 = 557157782729371464 := by
  refine extendPairs (columnRank 64566 88021 28892) 1812 1812
    (fun i => let x := (i:ℤ); 10320*x^4 - 420324000*x^3 + 4505173623480*x^2 + 9212671431912840*x)
    72225034727011152 557157782729371464 sumNodes0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1812+2*k)+1)
      (((((64566:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1812+2*k):ℕ)+radius 28892 (1812+2*k)-1)+1).toNat/2) = 1812-k := by
    unfold radius
    omega
  have hr0 : radius 28892 (1812+2*k) = (1812+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1812+2*k+1)+1)
      (((((64566:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1812+2*k+1):ℕ)+radius 28892 (1812+2*k+1)-1)+1).toNat/2) = 1812-k := by
    unfold radius
    omega
  have hr1 : radius 28892 (1812+2*k+1) = (1812+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  have hp : k ≤ 1812 := by omega
  push_cast [Nat.cast_sub hp]
  ring

private theorem sumNodes2 : tally (columnRank 64566 88021 28892) 14447 = 2545004499393811644 := by
  refine extendCols (columnRank 64566 88021 28892) 5436 9011
    (fun i => let x := (i:ℤ); 630*x^4 - 43190460*x^3 + 605899254690*x^2 + 10822403911448340*x)
    557157782729371464 2545004499393811644 sumNodes1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5436+k)+1)
      (((((64566:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5436+k):ℕ)+radius 28892 (5436+k)-1)+1).toNat/2) = 0 := by
    unfold radius
    omega
  have hr0 : radius 28892 (5436+k) = (5436+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem sumNodes3 : tally (columnRank 64566 88021 28892) 28893 = 3407073401046658140 := by
  refine extendCols (columnRank 64566 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4 + 51687900*x^3 - 1234112212710*x^2 + 13063812439456980*x)
    2545004499393811644 3407073401046658140 sumNodes2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64566:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius
    omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub hw]
  ring

theorem counts : table 88021 28892 =
    ⟨15356474362984,1566271477098913416,577046461684038576,369979375806035561475168⟩ :=
  tableParts sumAtoms1 sumDegree1 sumIncome1 sumSpread1
theorem grid : nodeFee 88021 28892 64566 = 3407073401046658140 :=
  sumNodes3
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
def horizon (h : ℕ) := 64566*178421+2*h*(88021+28892)
def mass (h : ℕ) : ℤ := 390206820559366899581155027200 * h -94364603398132298927736011023104
def denominator : ℕ := 51383006416596522229825536
theorem count : (triCount 88021 28892 28892 (28892/2) : ℤ) = 15356474362984 := by
  rw [← table_count, counts]
theorem degree : (triDegreeSum 88021 28892 28892 (28892/2) : ℤ) = 783135738549456708 := by
  have h := table_degree (D:=88021) (w:=28892) (by decide)
  rw [counts] at h
  dsimp only at h
  omega
theorem income : (triIndexSum 88021 28892 28892 (28892/2) : ℤ) = 288523230842019288 := by
  have h := table_income 88021 28892
  rw [counts] at h
  dsimp only at h
  omega
theorem rank : (triRank 64566 88021 28892 28892 (28892/2) : ℤ) = 283922783420554845 := by
  have h := table_rank (D:=88021) (w:=28892) (S:=64566) (by decide) (by decide)
  rw [grid] at h
  omega
theorem loss : (pluckerG 88021 28892 28892 (28892/2) (88021+28892) 0 : ℤ) ≤ 15415807325251481728132 := by
  have h := table_loss (D:=88021) (w:=28892) (by decide)
  rw [counts] at h
  dsimp only at h
  omega
theorem budget (h : ℕ) :
    mass h ≤ balance h 64566 178421 (131071+h) 88021 28892 28892 (28892/2) 0 0 2816007 198007 := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold balance mass
  rw [units,count,degree,income,rank,hc]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left loss (Int.natCast_nonneg h)]
def allowed {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (word : I → L) : Submodule L Source2 :=
  impose Crt word 64566 88021 28892 0 0
def layer (U : Submodule L Source2) (h i : ℕ) : Submodule L Source2 :=
  TriWeightedAmbient 88021 28892 28892 (28892/2) 2816007 198007 (131071+h) (horizon h - i) ⊓ U
theorem layer_rank {h : ℕ} (lo : 935 ≤ h) (hi : h ≤ 5309)
    {Dpole : PoleData h} (Crt : CRTLift Dpole) (word : I → L) :
    mass h ≤ (Module.finrank L (layer (allowed Crt word) h 0) : ℤ) := by
  exact (budget h).trans (physical_rank (by omega) (by change h < 2130706433;omega)
    Dpole Crt word 64566 178421 _ 88021 28892 28892 (28892/2) 0 0 2816007 198007)
theorem small_height {h : ℕ} (hi : h ≤ 5309) : horizon h < 6*K1.p := by
  unfold horizon
  change _ < 6*2130706433
  omega
theorem level880 {h N : ℕ} (lo : 935 ≤ h) (hn : mass h ≤ N) :
    (12791700:ℕ)*denominator*(3*h*88024) ≤ 100000000*6*N := by
  unfold mass at hn
  unfold denominator
  omega
theorem level1080 {h N : ℕ} (lo : 1404 ≤ h) (hn : mass h ≤ N) :
    (14281000:ℕ)*denominator*(3*h*88024) ≤ 100000000*6*N := by
  unfold mass at hn
  unfold denominator
  omega
end Atlas71.Physical
end
end
