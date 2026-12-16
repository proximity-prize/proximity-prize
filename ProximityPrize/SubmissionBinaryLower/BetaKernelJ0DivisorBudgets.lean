import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0BigPoles
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 3300000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
local notation "J" => algebraMap L[X] (FractionRing L[X])

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

noncomputable def betaFirstDegree (data : NativeFlatBetaData S p q r) : ℤ :=
  spatialDegree (rationalOdd (nativeBetaCoefficient D)/(planeMap data.e)^4)

noncomputable def middleOrder (D : KerD45Data) (x : L) : ℤ :=
  ord x (J ((D.gj 1).map j)/J (Ndom.map j))

noncomputable def sourceOrder (data : NativeFlatBetaData S p q r) (x : L) : ℤ :=
  (data.source.map j).rootMultiplicity x

theorem tau_exact_degree (data : NativeFlatBetaData S p q r) :
    ∑ x∈betaRoots data,tauOrder data x = (data.d.natDegree:ℤ) := by
  have h := (native_beta_source_root_partition data).2.2.2
  simp only [tauOrder,←Nat.cast_sum,betaRoots,h]

/-- The source and middle contributions at numerator roots are bounded by
the signed degree of the rational first coefficient. -/
theorem beta_level_zero_first_budget (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4) :
    (∑ x∈betaRoots data,(leadingOrder D x+middleOrder D x-sourceOrder data x))≤2*betaFirstDegree data := by
  have eq (x : L) : 2*(((q.map j).rootMultiplicity x):ℤ)=
      leadingOrder D x+middleOrder D x-sourceOrder data x+8*tauOrder data x := by
    rcases native_beta_geometric_rows data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare cap x with
      ⟨i,hi,m,mnon,row,shape⟩ | ⟨out,m,row,poles⟩
    · exact row.wronskian_order
    · exact row.wronskian_order
  have sum := Finset.sum_congr (rfl : betaRoots data=betaRoots data) (fun x _ => eq x)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,tau_exact_degree] at sum
  have deg := sum_multiplicities_le_degree (q.map j) (betaRoots data)
  rw [natDegree_map_eq_of_injective (j).injective] at deg
  have bound : (∑ x∈betaRoots data, (((q.map j).rootMultiplicity x):ℤ))≤q.natDegree := by exact_mod_cast deg
  have wr : (q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree := data.degree_wronskian
  have hd : (data.d.natDegree:ℤ)=262144+data.e.natDegree := by exact_mod_cast data.degree_d
  linarith only [sum,bound,wr,hd]

/-- The derivative bound rephrased as the exact rational row of the j0
certificate, with the count allowance summed only over numerator roots. -/
theorem beta_level_zero_theta_budget (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4) (diff : (data.d*data.e).derivative≠0) :
    2*(data.d.natDegree:ℚ) ≤
      8*(data.e.natDegree:ℚ)+((data.source.natDegree:ℚ)-8*data.e.natDegree)/2+
        (∑ x∈betaRoots data,(ord x (extend j data.rootK):ℚ))+
        (∑ x∈betaRoots data,(betaLevelZeroPlaceAllowance D x:ℚ)) := by
  let H : ℕ := data.source.natDegree-8*data.e.natDegree
  have lower : 8*data.e.natDegree≤data.source.natDegree := by have e := data.degree_source; omega
  have hb : 2*(data.d.natDegree:ℤ) - (∑ x∈betaRoots data,ord x (extend j data.rootK)) -
      (∑ x∈betaRoots data,betaLevelZeroPlaceAllowance D x)≤8*(data.e.natDegree:ℤ)+(H/2:ℕ) :=
    native_beta_level_zero_gamma_budget data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare cap diff
  have hq : 2*(data.d.natDegree:ℚ) - (∑ x∈betaRoots data,(ord x (extend j data.rootK):ℚ)) -
      (∑ x∈betaRoots data,(betaLevelZeroPlaceAllowance D x:ℚ))≤8*(data.e.natDegree:ℚ)+(H/2:ℕ) := by
    have e := (Int.cast_le (R := ℚ)).2 hb
    push_cast at e
    exact e
  have frac : (H/2:ℕ) ≤ (H:ℚ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℚ)<2)).2
    exact_mod_cast Nat.div_mul_le_self H 2
  have eq : (H:ℚ)=(data.source.natDegree:ℚ)-8*data.e.natDegree := by
    dsimp only [H]
    push_cast [Nat.cast_sub lower]
    rfl
  linarith only [hq,frac,eq]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
