import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridFibres6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelAssembly6407
import ProximityPrize.SubmissionBinaryLower.LowTangentPayment6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407NativeLabelAssembly
open B6407LabelFibre (exceptional)
open B6407MixedTotal (regular three)
open B6407MixedGradedShear (resultantOrder)
open B6401FactorBound (G_val)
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

noncomputable def ex1 {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=1 ∧ exceptional f i

noncomputable def ex2 {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=2 ∧ exceptional f i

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
  2*(p.base*1482269+(∑ i,missed p f i)+(p.b+p.boost)*(three f).card)-1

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
    (subset : B⊆A) (fit : 1482269≤A.card) (base boost : ℕ) (pos : 0<base) (miss : J→ℕ) :
    2*(base*1482269+(∑ i,miss i)+boost*B.card)-1 <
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
    _ < 2*(base*1482269+(∑ i,miss i)+boost*B.card) := by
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
  have agree (i : I) : i∈three f ↔ f.k i=3 := by simp [three]
  have root := load Az (three f) (B6407BetaMarked.all_three_fits d)
    (d.fitSet ▸ d.D.hAz_card) p.base (p.b+p.boost) pos (missed p f)
  unfold spatialCap primary
  simpa only [agree] using root

theorem missed_sum_r0 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (hr : p.r=0) (f : Model u₀ u₁ q)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,missed p f i)=p.b*(regular f).card+p.u*(ex1 f).card+p.v*(ex2 f).card := by
  have pt (i : I) : missed p f i=
      (if i∈regular f then p.b else 0)+(if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0) := by
    have hk := cap i
    interval_cases h : f.k i <;> by_cases e : exceptional f i <;>
      simp [missed,regular,ex1,ex2,hr,h,e]
  simp only [pt,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  ring

theorem primary_r0_eq {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (hr : p.r=0) (hb : p.boost=0)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3) (i : I) :
    primary p f i=p.base+(if i∈regular f then p.b else 0)+(if i∈three f then p.b else 0)+
      ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)) := by
  have hk := cap i
  interval_cases h : f.k i <;> by_cases e : exceptional f i <;>
    simp [primary,missed,regular,three,ex1,ex2,hr,hb,h,e] <;> omega

private theorem order_at_zm (k r t e l : ℕ) (hk : k≤3)
    (eq : resultantOrder (8520+r+t+e) k 2760≤l+2*r) :
    (2*8520:ℤ)+2*t+2760*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

theorem order_sum_zm {u₀ u₁ : I→K} {q : ℕ} (p : Plan)
    (hbase : p.base=8520) (hs : p.s=2760) (hbb : p.b=1080) (hboost : p.boost=0) (hr : p.r=0)
    {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3) (L : I→ℕ)
    (low : ∀ i,resultantOrder (primary p f i) (f.k i) p.s≤L i+(if i∈regular f then 2*1080 else 0)) :
    (2*8520:ℤ)*Az.card+2*1080*(three f).card+2760*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤∑ i∈Az,(L i:ℤ) := by
  classical
  have site (i : I) :
      (2*8520:ℤ)+(if i∈three f then (2*1080:ℤ) else 0)+2760*(2*(f.k i:ℤ)-1)≤L i := by
    have li := low i
    rw [primary_r0_eq p hr hboost f cap i,hbase,hbb,hs] at li
    have h := order_at_zm (f.k i) (if i∈regular f then 1080 else 0)
      (if i∈three f then 1080 else 0)
      ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)) (L i) (cap i)
      (by simpa only [mul_ite,mul_zero] using li)
    push_cast at h
    norm_num [mul_ite,mul_zero] at h ⊢
    exact h
  have h := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (B6407BetaMarked.all_three_fits d),
    Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at h
  simpa only [nsmul_eq_mul,mul_comm] using h

theorem cleaned_weight_zm {u₀ u₁ : I→K} {q : ℕ} (p : Plan)
    (hbase : p.base=8520) (hs : p.s=2760) (hbb : p.b=1080) (hboost : p.boost=0)
    (hr : p.r=0) (hu : p.u=348) (hv : p.v=720)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3) {W WF : ℕ}
    (wf : WF≤5540540) (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤65399)
    (raw : W+2*1080*(regular f).card≤spatialCap p f+2760*(WF-1048574)) :
    W≤37726535039 := by
  have ms := missed_sum_r0 p hr f cap
  unfold spatialCap at raw
  rw [ms,hbase,hbb,hboost,hu,hv] at raw
  have raw' := raw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2760 (Nat.sub_le_sub_right wf 1048574)) _)
  have sp : 1≤2*(8520*1482269+(1080*(regular f).card+348*(ex1 f).card+720*(ex2 f).card)+(1080+0)*(three f).card) :=
    (by decide : 1≤2*(8520*1482269)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  have a1 : (ex1 f).card+2*(ex2 f).card≤65399 := by omega
  have a3 : (three f).card≤10999 := by omega
  have ge0 : (0:ℤ)≤(ex1 f).card := Nat.cast_nonneg _
  zify [sp] at raw' a1 a3 ⊢
  linarith only [raw',a1,a3,ge0]

theorem cleaned_deficit_zm {u₀ u₁ : I→K} {q : ℕ} (p : Plan)
    (hbase : p.base=8520) (hs : p.s=2760) (hbb : p.b=1080) (hboost : p.boost=0)
    (hr : p.r=0) (hu : p.u=348) (hv : p.v=720)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3)
    (W WF fits : ℕ) (G lineSum charge : ℤ)
    (raw : W+2*1080*(regular f).card≤spatialCap p f+2760*(WF-1048574))
    (wf : 1048574≤WF) (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤65399)
    (gap : G<20972) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*8520:ℤ)*fits+2*1080*(three f).card+2760*charge≤lineSum) :
    (W:ℤ)-lineSum+2*8520*(fits-1482269)≤104967239 := by
  have ms := missed_sum_r0 p hr f cap
  unfold spatialCap at raw
  rw [ms,hbase,hbb,hboost,hu,hv] at raw
  have sp : 1≤2*(8520*1482269+(1080*(regular f).card+348*(ex1 f).card+720*(ex2 f).card)+(1080+0)*(three f).card) :=
    (by decide : 1≤2*(8520*1482269)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  have a1 : (ex1 f).card+2*(ex2 f).card≤65399 := by omega
  have ge0 : (0:ℤ)≤(ex1 f).card := Nat.cast_nonneg _
  zify [sp,wf] at raw a1
  linarith only [raw,a1,ge0,gap,rootGap,order]

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
