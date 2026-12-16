import ProximityPrize.SubmissionBinaryLower.QuarticMinorBounds6407
import ProximityPrize.SubmissionBinaryLower.QuarticMinorOrders6407
import ProximityPrize.SubmissionBinaryLower.DensityCover6407
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402PrimarySystem
open B6407Table4Common B6407SeedResidue P64LineOrder BCHKSSubstitutionVanish
open BinaryLargeGap (weighted_partition)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

def fitExtra (k : ℕ) : ℕ := if k=1 then 1 else if k=2 then 2 else if k=3 then 4 else 0

private theorem fitOrder_eq (k : ℕ) (cap : k≤3) :
    fitOrder k=missOrder k+fitExtra k := by interval_cases k <;> decide

private theorem sum_filter_apply {E : Type*} [Fintype E] [DecidableEq E] (T : Finset E) (v : E→ℤ) :
    (∑ i,if i∈T then v i else 0)=∑ i∈T,v i := by
  rw [←Finset.sum_filter,show Finset.univ.filter (·∈T)=T by ext i; simp]

private theorem density_sum (k : I→ℕ) (T : Finset I) (cap : ∀ i,k i≤3) :
    (∑ i : I,((missOrder (k i):ℤ)+(if i∈T then (fitExtra (k i):ℤ) else 0)))=B6407Density.density k T := by
  classical
  have m := weighted_partition k Finset.univ (fun j => (missOrder j:ℤ))
  have a := weighted_partition k T (fun j => (fitExtra j:ℤ))
  have trunc (i : I) : min (k i) 3=k i := min_eq_left (cap i)
  simp_rw [trunc] at m a
  rw [Finset.sum_add_distrib,sum_filter_apply,m,a]
  unfold B6407Density.density
  simp only [show (missOrder 0:ℤ)=0 by decide, show (missOrder 1:ℤ)=0 by decide,
    show (missOrder 2:ℤ)=1 by decide, show (missOrder 3:ℤ)=2 by decide,
    show (fitExtra 0:ℤ)=0 by decide, show (fitExtra 1:ℤ)=1 by decide,
    show (fitExtra 2:ℤ)=2 by decide, show (fitExtra 3:ℤ)=4 by decide,
    mul_zero,mul_one,zero_add]
  change _=(BinaryLargeGap.fittedCount k T 1:ℤ)+2*BinaryLargeGap.fittedCount k T 2+
    4*BinaryLargeGap.fittedCount k T 3+BinaryLargeGap.fittedCount k Finset.univ 2+
      2*BinaryLargeGap.fittedCount k Finset.univ 3
  ring

/-- A nonvanishing specialized minor certifies the mild density condition. -/
theorem mild_of_nonzero {u₀ u₁ : I→K} {q : ℕ} (f : B6402HardFactor.Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (r s : ℕ) (z : K) (P : K[X]) (T : Finset I)
    (deg : P.natDegree≤wY) (fit : ∀ i∈T,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (nonzero : triEval (minor (2*q) r s (f.F.coeff 1)) z P≠0) :
    B6407Density.Mild f.k T f.WF := by
  classical
  let h := f.F.coeff 1
  let G := minor (2*q) r s h
  let y := B6407HybridP64.linePow u₀ u₁ q
  have cap (i : I) : f.k i≤3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have shape : h=quartic (h.coeff 4) (h.coeff 2) (h.coeff 0) :=
    even_quartic h (slope_even f.F f.invariant f.slope.le) (f.quartic.le)
  have orders (i : I) :
      OrdGE G (BinaryIRSProfile.domain i) (y i) (fitOrder (f.k i)) ∧
      C (X^(missOrder (f.k i)) : Polynomial K[X])∣lineShiftHom (BinaryIRSProfile.domain i) (y i) G := by
    have old := (biOrdGE_sf0_sf1_of_twOrdGE (by decide : 0<wY) (BinaryIRSProfile.domain i) (y i)
      f.fc (f.ord i)).2
    rw [←f.eq] at old
    have old' : BiOrdGE (lineShiftHom (BinaryIRSProfile.domain i) (y i)
         (quartic (h.coeff 4) (h.coeff 2) (h.coeff 0))) (2*f.k i-1) := by
      rw [←shape,lineShiftHom_apply]
      exact old
    have sparse : Sparse (2*q) ((y i)^2) := sparse_line_square q (u₀ i) (u₁ i)
    have obs := local_minor (2*q) r s (f.k i) (cap i) (BinaryIRSProfile.domain i) (y i) sparse
      (h.coeff 4) (h.coeff 2) (h.coeff 0) old'
    simpa only [←shape] using obs
  let v (i : I) : ℕ := missOrder (f.k i)+if i∈T then fitExtra (f.k i) else 0
  have root (i : I) (_ : i∈(Finset.univ : Finset I)) :
      (X-C (BinaryIRSProfile.domain i))^(v i)∣triEval G z P := by
    apply (le_rootMultiplicity_iff (p:=triEval G z P) nonzero).mp
    change v i≤(triEval G z P).rootMultiplicity (BinaryIRSProfile.domain i)
    by_cases hi : i∈T
    · have hmatch : P.eval (BinaryIRSProfile.domain i)=(y i).eval z := by
        simpa only [y,B6407HybridP64.eval_linePow] using fit i hi
      have d := P64LineOrder.le_rootMultiplicity_triEval G (BinaryIRSProfile.domain i) z (y i) P _
        (orders i).1 hmatch nonzero
      rw [show v i=fitOrder (f.k i) by simp only [v,if_pos hi,fitOrder_eq _ (cap i)]]
      exact d
    · have d := miss_root G (BinaryIRSProfile.domain i) z (y i) P _ (orders i).2 nonzero
      simpa only [v,if_neg hi,add_zero] using d
  have all := sum_ord_le_natDegree_of_dvd (Finset.univ : Finset I) BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
    (triEval G z P) nonzero v root
  have dw := spatial_cap f lo r s z P deg
  have comp : (∑ i,v i)≤2*f.WF-6*wY+2 := all.trans dw
  have fin := Int.ofNat_le.mpr comp
  have nd : 6*wY≤2*f.WF := by have : wY=1048575 := rfl; omega
  push_cast [Nat.cast_sub nd] at fin
  have e : (∑ i : I,(v i:ℤ))=B6407Density.density f.k T := by
    have e := density_sum f.k T cap
    simp only [v,Nat.cast_add]
    rw [←e]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i∈T <;> simp [h]
  rw [e] at fin
  exact fin

end ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
