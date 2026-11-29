import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridFibres6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelAssembly6407
import ProximityPrize.SubmissionBinaryLower.LowTangentPayment6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407NativeLabelAssembly
open B6407LabelFibre (exceptional)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

structure Plan where
  m : ℕ
  s : ℕ
  b : ℕ
  J : ℕ
  boost : ℕ
  seed : ℕ
  r : ℕ
  u : ℕ
  v : ℕ

def Plan.base (p : Plan) : ℕ := p.m-p.b

noncomputable def regularSites {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => (f.k i=1 ∨ f.k i=2) ∧ ¬exceptional f i

noncomputable def exceptionalSites {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => (f.k i=1 ∨ f.k i=2) ∧ exceptional f i

noncomputable def missed {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i=1 then (if exceptional f i then p.u else p.r)
  else if f.k i=2 then (if exceptional f i then p.v else p.b) else 0

noncomputable def primary {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (i : I) : ℕ :=
  p.base+missed p f i+(if f.k i=3 then p.b+p.boost else 0)

noncomputable def primaryTest {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (i : I) : ℕ :=
  primary p f i-(if f.k i=1 then p.s else 0)

noncomputable def tailDegree {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i=1 then 4 else 1

noncomputable def tailPower {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i=1 then 1 else 4

noncomputable def spatialCap {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) : ℕ :=
  2*(p.base*1482349+(∑ i,missed p f i)+(p.b+p.boost)*(B6407MixedTotal.three f).card)-1

theorem missed_site {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (i : I)
    (n : missed p f i≠0) : i∈regularSites f ∨ i∈exceptionalSites f := by
  have possible : f.k i=1 ∨ f.k i=2 := by
    by_contra h
    push_neg at h
    exact n (by simp [missed,h.1,h.2])
  by_cases a : exceptional f i
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,possible,a⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,possible,a⟩)

private theorem load {J : Type} [Fintype J] [DecidableEq J] (A B : Finset J)
    (subset : B⊆A) (fit : 1482349≤A.card) (base boost : ℕ) (pos : 0<base) (miss : J→ℕ) :
    2*(base*1482349+(∑ i,miss i)+boost*B.card)-1 <
      ∑ i,if i∈A then 2*(base+miss i+(if i∈B then boost else 0)) else 2*miss i := by
  have h (i : J) :
      (if i∈A then 2*(base+miss i+(if i∈B then boost else 0)) else 2*miss i) =
      ((if i∈A then 2*base else 0)+2*miss i+(if i∈B then 2*boost else 0)) := by
    by_cases fit : i∈A
    · simp only [ite_eq_left fit]
      split_ifs <;> ring
    · have n : i∉B := fun x => fit (subset x)
      simp [fit,n]
  simp only [h,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,Finset.mul_sum,nsmul_eq_mul,Nat.cast_id]
  calc
    _ < 2*(base*1482349+(∑ i,miss i)+boost*B.card) := by
      apply Nat.sub_lt _ (by decide)
      positivity
    _ ≤ 2*(base*A.card+(∑ i,miss i)+boost*B.card) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ fit) _) _)
    _ = _ := by
      simp only [←Finset.mul_sum]
      ring

theorem native_load {u₀ u₁ : I→K} {q : ℕ} (p : Plan) {f : Model u₀ u₁ q} (pos : 0<p.base)
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    spatialCap p f <∑ i,if i∈Az then 2*primary p f i else 2*missed p f i := by
  have agree (i : I) : i∈B6407MixedTotal.three f ↔ f.k i=3 := by simp [B6407MixedTotal.three]
  have root := load Az (B6407MixedTotal.three f) (B6407BetaMarked.all_three_fits d)
    (d.fitSet ▸ d.D.hAz_card) p.base (p.b+p.boost) pos (missed p f)
  unfold spatialCap primary
  simpa only [agree] using root

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
