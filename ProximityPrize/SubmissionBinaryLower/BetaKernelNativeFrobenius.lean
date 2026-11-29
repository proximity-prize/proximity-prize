import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0DivisorBudgets
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaExactLevel6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6400
set_option maxHeartbeats 2700000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "jK" => algebraMap Fld L

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

/-- The actual maximal power level and its reduced numerator root budget. -/
structure NativeRootLevel (data : NativeFlatBetaData S p q r) where
  j : ℕ
  d0 : Fld[X]
  e0 : Fld[X]
  level_bound : j≤18
  d_nonzero : d0≠0
  e_nonzero : e0≠0
  reduced : IsCoprime d0 e0
  numerator : data.d=d0^(2^j)
  denominator : data.e=e0^(2^j)
  derivative_nonzero : (d0*e0).derivative≠0
  derivative_cap : (d0*e0).derivative.natDegree≤e0.natDegree+data.source.natDegree/(2^(j+3))
  root_budget : d0.natDegree≤(betaRoots data).card+(d0*e0).derivative.natDegree
  multiplicity : ∀ x : L, (data.d.map jK).rootMultiplicity x=2^j*((d0.map jK).rootMultiplicity x)

theorem native_root_level_exists (data : NativeFlatBetaData S p q r) : Nonempty (NativeRootLevel data) := by
  obtain ⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩ := native_beta_exact_level_data data
  exact ⟨⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩⟩

namespace NativeRootLevel

variable {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data)

def order : ℕ := 2^F.j

theorem order_pos : 0<F.order := by unfold order; positivity

/-- The last model handles every higher power through divisibility by 16. -/
def modeledOrder : ℕ := 2^min F.j 4

theorem modeled_order_pos : 0<F.modeledOrder := by unfold modeledOrder; positivity

theorem modeled_order_divides : F.modeledOrder ∣ F.order := by
  unfold modeledOrder order
  exact pow_dvd_pow 2 (Nat.min_le_left _ _)

theorem modeled_order_exact (small : F.j≤4) : F.modeledOrder=F.order := by
  unfold modeledOrder order
  rw [min_eq_left small]


theorem positive_of_flat (flat : (data.d*data.e).derivative=0) : 0<F.j := by
  by_contra! low
  have zero : F.j=0 := by omega
  have d := F.numerator
  have e := F.denominator
  rw [zero,pow_zero,pow_one] at d e
  exact F.derivative_nonzero (by rwa [←d,←e])

theorem root_order (x : L) :
    tauOrder data x=(F.order:ℤ)*((F.d0.map jK).rootMultiplicity x:ℤ) := by
  have e := F.multiplicity x
  unfold tauOrder order
  exact_mod_cast e

theorem order_divides (x : L) : (F.order:ℤ) ∣ tauOrder data x :=
  ⟨(F.d0.map jK).rootMultiplicity x,F.root_order x⟩

theorem modeled_root_divides (x : L) : (F.modeledOrder:ℤ) ∣ tauOrder data x := by
  have h : (F.modeledOrder:ℤ) ∣ (F.order:ℤ) := by exact_mod_cast F.modeled_order_divides
  exact h.trans (F.order_divides x)


theorem root_sum_excess :
    (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))=
      (F.d0.natDegree:ℚ)-(betaRoots data).card := by
  have gd : (data.d.natDegree:ℤ)=(F.order:ℤ)*F.d0.natDegree := by
    have df := F.numerator
    rw [df,natDegree_pow]
    simp only [order, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have g := congrArg (fun n : ℤ=>(n:ℚ)) (tau_exact_degree data)
  have gdq := congrArg (fun n : ℤ=>(n:ℚ)) gd
  push_cast at g gdq
  have no : (F.order:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt F.order_pos
  rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one,g,gdq]
  field_simp

/-- The unforced derivative variable is a genuine excess-root sum. The
right side is valid for every exact power level, including fourth/eighth
root ledgers. -/
theorem derivative_excess_budget :
    (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))≤
      (data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ)) := by
  rw [F.root_sum_excess]
  have cap := F.derivative_cap
  have deg := F.root_budget
  have divQ : ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)≤
      (data.source.natDegree:ℚ)/(8*(F.order:ℚ)) := by
    have hp : (0:ℚ)<(F.order:ℚ) := by exact_mod_cast F.order_pos
    have op : (0:ℚ)<8*(F.order:ℚ) := mul_pos (by norm_num) hp
    apply (le_div_iff₀ op).2
    have w := Nat.div_mul_le_self data.source.natDegree (2^(F.j+3))
    have f : (2^(F.j+3):ℕ)=8*F.order := by unfold order; rw [pow_add]; ring
    have fQ : ((2^(F.j+3):ℕ):ℚ)=8*(F.order:ℚ) := by exact_mod_cast f
    have wQ : ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)*
        ((2^(F.j+3):ℕ):ℚ)≤data.source.natDegree := by exact_mod_cast w
    simpa only [fQ] using wQ
  have eNat : data.e.natDegree=F.order*F.e0.natDegree := by
    rw [F.denominator,natDegree_pow,order]
  have eQ : (data.e.natDegree:ℚ)/(F.order:ℚ)=F.e0.natDegree := by
    rw [eNat,Nat.cast_mul]
    field_simp [show (F.order:ℚ)≠0 by exact_mod_cast Nat.ne_of_gt F.order_pos]
  have dQ : (F.d0.natDegree:ℚ)≤(betaRoots data).card+(F.d0*F.e0).derivative.natDegree := by exact_mod_cast deg
  have cQ : ((F.d0*F.e0).derivative.natDegree:ℚ)≤F.e0.natDegree+
      ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ) := by exact_mod_cast cap
  linarith only [divQ,eQ,dQ,cQ]

end NativeRootLevel


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
