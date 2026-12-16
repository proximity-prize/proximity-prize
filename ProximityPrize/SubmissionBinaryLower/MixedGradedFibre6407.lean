import ProximityPrize.SubmissionBinaryLower.MixedTotalInterpolation6407
import ProximityPrize.SubmissionBinaryLower.GradedTailRoot6407
import ProximityPrize.SubmissionBinaryLower.ExceptionalQuartic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6402MixedDegree B6402PrimarySystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport P64Found P64LineOrder
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407HybridP64 (linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The native local zero-slope fibre, with its ordinary root removed.
For orders one and two, the remaining ordinate degrees are at most four
and two respectively. -/
theorem exceptional_fibre {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (i : I) (bad : B6407LabelFibre.exceptional f i) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 (5-(2*f.k i-1)) H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
        (X:Fibre K)^(2*f.k i-1)*L := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  let g := ordinateHom x y (f.F.coeff 0)
  let p := (localized x y f.fc).coeff 0
  have h0 : ordinateHom x y (f.F.coeff 1)=0 := by
    change taylor y (evalXAt (f.F.coeff 1) x)=0
    rw [show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
  have ep : p=g.map C := by
    unfold p g
    rw [localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
  obtain ⟨L,deg,lc,form⟩ := B6407LabelFibre.tail_data f i bad
  have hn : L≠0 := leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
  have hs (b : ℕ) : (L.coeff b).natDegree≤H :=
    B6407LabelFibre.tail_seed_cap f i height bad L form b
  refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
  · have support (a b j : ℕ) (nz : c3 (L.map C : Fibre K) a b j≠0) :
        a=0 ∧ b≤5-(2*f.k i-1) ∧ j≤H := by
      have az : a=0 := by
        by_contra n
        apply nz
        simp [c3,coeff_map,coeff_C,n]
      have e : (L.coeff b).coeff j≠0 := by
        simpa only [c3,coeff_map,coeff_C_zero,az] using nz
      have Cn : L.coeff b≠0 := fun z => e (by rw [z,coeff_zero])
      exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
    refine ⟨?_,?_,?_⟩
    · intro a b j nz
      simp [(support a b j nz).1]
    · intro a b j nz
      simpa using (support a b j nz).2.1
    · intro a b j nz
      simpa using (support a b j nz).2.2
  · change p=_
    rw [ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]


end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
