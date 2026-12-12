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
  2*(p.base*1481948+(∑ i,missed p f i)+(p.b+p.boost)*(three f).card)-1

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
    (subset : B⊆A) (fit : 1481948≤A.card) (base boost : ℕ) (pos : 0<base) (miss : J→ℕ) :
    2*(base*1481948+(∑ i,miss i)+boost*B.card)-1 <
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
    _ < 2*(base*1481948+(∑ i,miss i)+boost*B.card) := by
      apply Nat.sub_lt _ (by decide)
      positivity
    _ ≤ 2*(base*A.card+(∑ i,miss i)+boost*B.card) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ fit) _) _)
    _ = _ := by
      simp only [←Finset.mul_sum]
      ring

theorem native_load {u₀ u₁ : I→K} {q : ℕ} (p : Plan) {f : Model u₀ u₁ q} (pos : 0<p.base)
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (agreement : 1481948≤Az.card) :
    spatialCap p f <∑ i,if i∈Az then 2*primary p f i else 2*missed p f i := by
  have agree (i : I) : i∈three f ↔ f.k i=3 := by simp [three]
  have root := load Az (three f) (B6407BetaMarked.all_three_fits d)
    agreement p.base (p.b+p.boost) pos (missed p f)
  unfold spatialCap primary
  simpa only [agree] using root

private theorem sum_ite_card {J : Type} [Fintype J] [DecidableEq J] (s : Finset J) (c : ℕ) :
    (∑ i : J, if i ∈ s then c else 0) = c * s.card := by
  classical
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]

theorem missed_sum_r0 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (hr : p.r=0) (f : Model u₀ u₁ q)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,missed p f i)=p.b*(regular f).card+p.u*(ex1 f).card+p.v*(ex2 f).card := by
  have pt (i : I) : missed p f i=
      (if i∈regular f then p.b else 0)+(if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0) := by
    have hreg : i ∈ regular f ↔ f.k i = 2 ∧ ¬exceptional f i := by
      simp only [regular, Finset.mem_filter, Finset.mem_univ, true_and]
    have hex1 : i ∈ ex1 f ↔ f.k i = 1 ∧ exceptional f i := by
      simp only [ex1, Finset.mem_filter, Finset.mem_univ, true_and]
    have hex2 : i ∈ ex2 f ↔ f.k i = 2 ∧ exceptional f i := by
      simp only [ex2, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [hreg, hex1, hex2]
    have hk := cap i
    by_cases h1 : f.k i = 1
    · by_cases e : exceptional f i <;> simp [missed, hr, h1, e]
    · by_cases h2 : f.k i = 2
      · by_cases e : exceptional f i <;> simp [missed, hr, h1, h2, e]
      · simp [missed, hr, h1, h2]
  calc (∑ i, missed p f i)
      = ∑ i, ((if i ∈ regular f then p.b else 0) + (if i ∈ ex1 f then p.u else 0) + (if i ∈ ex2 f then p.v else 0)) :=
        Finset.sum_congr rfl fun i _ => pt i
    _ = (∑ i, if i ∈ regular f then p.b else 0) + (∑ i, if i ∈ ex1 f then p.u else 0) +
        (∑ i, if i ∈ ex2 f then p.v else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = p.b * (regular f).card + p.u * (ex1 f).card + p.v * (ex2 f).card := by
        rw [sum_ite_card, sum_ite_card, sum_ite_card]

theorem primary_r0_eq {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (hr : p.r=0) (hb : p.boost=0)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3) (i : I) :
    primary p f i=p.base+(if i∈regular f then p.b else 0)+(if i∈three f then p.b else 0)+
      ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)) := by
  have hreg : i ∈ regular f ↔ f.k i = 2 ∧ ¬exceptional f i := by
    simp only [regular, Finset.mem_filter, Finset.mem_univ, true_and]
  have hthr : i ∈ three f ↔ f.k i = 3 := by
    simp only [three, Finset.mem_filter, Finset.mem_univ, true_and]
  have hex1 : i ∈ ex1 f ↔ f.k i = 1 ∧ exceptional f i := by
    simp only [ex1, Finset.mem_filter, Finset.mem_univ, true_and]
  have hex2 : i ∈ ex2 f ↔ f.k i = 2 ∧ exceptional f i := by
    simp only [ex2, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [hreg, hthr, hex1, hex2]
  by_cases h1 : f.k i = 1
  · by_cases e : exceptional f i <;> simp [primary, missed, hr, hb, h1, e, Nat.add_assoc]
  · by_cases h2 : f.k i = 2
    · by_cases e : exceptional f i <;> simp [primary, missed, hr, hb, h1, h2, e, Nat.add_assoc]
    · by_cases h3 : f.k i = 3 <;> simp [primary, missed, hr, hb, h1, h2, h3, Nat.add_assoc]

private theorem order_at_zm (base s k r t e l : ℕ) (hk : k≤3)
    (eq : resultantOrder (base+r+t+e) k s≤l+2*r) :
    (2*(base:ℤ))+2*t+(s:ℤ)*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem sum_ite_inter_card {J : Type} [DecidableEq J] (A B : Finset J) (hBA : B ⊆ A) (c : ℤ) :
    (∑ i ∈ A, if i ∈ B then c else 0) = c * (B.card : ℤ) := by
  classical
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBA,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem order_sum_zm {u₀ u₁ : I→K} {q : ℕ} (p : Plan)
    (hboost : p.boost=0) (hr : p.r=0)
    {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3) (L : I→ℕ)
    (low : ∀ i,resultantOrder (primary p f i) (f.k i) p.s≤L i+(if i∈regular f then 2*p.b else 0)) :
    (2*(p.base:ℤ))*Az.card+2*(p.b:ℤ)*(three f).card+(p.s:ℤ)*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤∑ i∈Az,(L i:ℤ) := by
  have site (i : I) :
      (2*(p.base:ℤ))+(if i∈three f then (2*(p.b:ℤ)) else 0)+(p.s:ℤ)*(2*(f.k i:ℤ)-1)≤L i := by
    have li := low i
    rw [primary_r0_eq p hr hboost f cap i] at li
    have h := order_at_zm p.base p.s (f.k i) (if i∈regular f then p.b else 0)
      (if i∈three f then p.b else 0)
      ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)) (L i) (cap i)
      (by simpa only [mul_ite,mul_zero] using li)
    push_cast at h
    simpa only [mul_ite,mul_zero] using h
  have h := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    sum_ite_inter_card Az (three f) (B6407BetaMarked.all_three_fits d) (2*(p.b:ℤ)),
    ← Finset.mul_sum] at h
  linarith only [h]

private theorem cleaned_weight_zm_aux (W base s b reg n3 WF Wcap : ℕ)
    (hpos : 1≤2*(base*1481948)) (hwf : WF≤5540540) (hn3 : n3≤15940)
    (raw : W+2*b*reg≤2*(base*1481948+b*reg+b*n3)-1+s*(WF-1048574))
    (hcap : 2*(base*1481948+b*15940)-1+s*(5540540-1048574)≤Wcap) : W≤Wcap := by
  have h1 : b*n3≤b*15940 := Nat.mul_le_mul_left b hn3
  have h2 : s*(WF-1048574)≤s*(5540540-1048574) := Nat.mul_le_mul_left s (Nat.sub_le_sub_right hwf _)
  have hpos' : 1 ≤ 2*(base*1481948+b*n3) := hpos.trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
  have h3 : 2*(base*1481948+b*reg+b*n3)-1 = 2*(base*1481948+b*n3)-1 + 2*b*reg := by
    have eq : 2*(base*1481948+b*reg+b*n3) = 2*(base*1481948+b*n3) + 2*b*reg := by ring
    rw [eq, Nat.sub_add_comm hpos']
  have h4 : W + 2*b*reg ≤ (2*(base*1481948+b*n3)-1 + s*(WF-1048574)) + 2*b*reg := by
    rw [h3] at raw
    calc W + 2*b*reg ≤ 2*(base*1481948+b*n3)-1 + 2*b*reg + s*(WF-1048574) := raw
      _ = (2*(base*1481948+b*n3)-1 + s*(WF-1048574)) + 2*b*reg := by ring
  have h5 : W ≤ 2*(base*1481948+b*n3)-1 + s*(WF-1048574) := Nat.le_of_add_le_add_right h4
  have h6 : 2*(base*1481948+b*n3)-1 ≤ 2*(base*1481948+b*15940)-1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left h1 _)) 1
  exact h5.trans ((Nat.add_le_add h6 h2).trans hcap)

private theorem base_pos_mul (b : ℕ) (hb : 1 ≤ b) : 1 ≤ 2 * (b * 1481948) := by omega
private theorem six_le_bound (a b c : ℕ) (h : a + 2 * b + 6 * c ≤ 81319) : c ≤ 15940 := by omega

theorem cleaned_weight_zm {u₀ u₁ : I→K} {q : ℕ} (p : Plan)
    (hboost : p.boost=0) (hr : p.r=0) (hu : p.u=0) (hv : p.v=0) (hbase : 1≤p.base)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3) {W WF Wcap : ℕ}
    (wf : WF≤5540540) (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤81319)
    (raw : W+2*p.b*(regular f).card≤spatialCap p f+p.s*(WF-1048574))
    (hcap : 2*(p.base*1481948+p.b*15940)-1+p.s*(5540540-1048574)≤Wcap) :
    W≤Wcap := by
  have ms := missed_sum_r0 p hr f cap
  unfold spatialCap at raw
  rw [ms,hboost,hu,hv,add_zero,zero_mul,zero_mul,add_zero,add_zero] at raw
  exact cleaned_weight_zm_aux W p.base p.s p.b (regular f).card (three f).card WF Wcap
    (base_pos_mul p.base hbase) wf (six_le_bound _ _ _ alphabet) raw hcap

private theorem cleaned_deficit_zm_aux (W base s b reg n3 WF fits Gmax : ℕ) (lineSum G charge : ℤ)
    (hpos : 1≤2*(base*1481948)) (hwf : 1048574≤WF)
    (raw : W+2*b*reg≤2*(base*1481948+b*reg+b*n3)-1+s*(WF-1048574))
    (gap : G≤(Gmax:ℤ)) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*(base:ℤ))*fits+2*(b:ℤ)*n3+(s:ℤ)*charge≤lineSum) :
    (W:ℤ)-lineSum+2*(base:ℤ)*(fits-1481948)≤(s*Gmax:ℕ) := by
  have sp : 1≤2*(base*1481948+b*reg+b*n3) :=
    hpos.trans (Nat.mul_le_mul_left 2 ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have rawZ : (W:ℤ)+2*(b:ℤ)*reg≤2*((base:ℤ)*1481948+(b:ℤ)*reg+(b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := by
    zify [sp,hwf] at raw
    exact raw
  have sG : (s:ℤ)*G≤(s:ℤ)*(Gmax:ℤ) := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg s)
  have sRoot : (s:ℤ)*G=(s:ℤ)*((WF:ℤ)-1048574)-(s:ℤ)*charge := by rw [rootGap]; ring
  have hraw' : (W:ℤ)+2*(b:ℤ)*reg≤2*((base:ℤ)*1481948)+2*((b:ℤ)*reg)+2*((b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := by
    calc (W:ℤ)+2*(b:ℤ)*reg ≤ 2*((base:ℤ)*1481948+(b:ℤ)*reg+(b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := rawZ
    _ = 2*((base:ℤ)*1481948)+2*((b:ℤ)*reg)+2*((b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := by ring
  have hgoal : (W:ℤ)-lineSum+2*(base:ℤ)*(fits-1481948) = (W:ℤ)-lineSum+2*((base:ℤ)*fits)-2*((base:ℤ)*1481948) := by ring
  have hord' : 2*((base:ℤ)*fits)+2*((b:ℤ)*n3)+(s:ℤ)*charge≤lineSum := by
    calc 2*((base:ℤ)*fits)+2*((b:ℤ)*n3)+(s:ℤ)*charge = (2*(base:ℤ))*fits+2*(b:ℤ)*n3+(s:ℤ)*charge := by ring
    _ ≤ lineSum := order
  have hreg : 2*((b:ℤ)*reg) = 2*(b:ℤ)*reg := by ring
  rw [hgoal]
  push_cast
  linarith only [hraw',sG,sRoot,hord',hreg]

theorem cleaned_deficit_zm {u₀ u₁ : I→K} {q : ℕ} (p : Plan)
    (hboost : p.boost=0) (hr : p.r=0) (hu : p.u=0) (hv : p.v=0) (hbase : 1≤p.base)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3)
    (W WF fits Gmax : ℕ) (G lineSum charge : ℤ)
    (raw : W+2*p.b*(regular f).card≤spatialCap p f+p.s*(WF-1048574))
    (wf : 1048574≤WF)
    (gap : G≤(Gmax:ℤ)) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*(p.base:ℤ))*fits+2*(p.b:ℤ)*(three f).card+(p.s:ℤ)*charge≤lineSum) :
    (W:ℤ)-lineSum+2*(p.base:ℤ)*(fits-1481948)≤(p.s*Gmax:ℕ) := by
  have ms := missed_sum_r0 p hr f cap
  unfold spatialCap at raw
  rw [ms,hboost,hu,hv,add_zero,zero_mul,zero_mul,add_zero,add_zero] at raw
  exact cleaned_deficit_zm_aux W p.base p.s p.b (regular f).card (three f).card WF fits Gmax
    lineSum G charge (base_pos_mul p.base hbase) wf raw gap rootGap order

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
