import ProximityPrize.SubmissionBinaryLower.GroupOfShallow45
import ProximityPrize.SubmissionBinaryLower.BetaKTwo43
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open B6401Params (wY N)
open B6407IntFarkas (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407NativeLabelAssembly B6407HybridP64 P64LineOrder P64Caps.Weighted
/-- Target agreement threshold for `64.53` (`A = 1,478,661`). -/
abbrev A6430:ℕ:=1478661
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
/-! ### Small-height Beta budget: `(s, regularDepth, J) = (2446, 1039, 6710)`, `base = 2176`, `threeDepth = 233`, `T = 634941228*q` -/
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.UnifiedPayer42
open B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
private theorem sourcePrefix2447:
  affineMoments 1048575 2446 6710 2447 =
   ![2995128,4884055392,0,5121295940638704,9396297727086862164,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix6711:
  affineMoments 1048575 2446 6710 6711 =
   ![13427004,52646400724,0,55203684441563692,255272049304898100736,0,0,0]:=by
 apply extendPairReceipt 1048575 2446 6710 2447 2132 0 2446 0 2447 0 0 (by decide) _ _ sourcePrefix2447
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem sourcePrefix9157:
  affineMoments 1048575 2446 6710 9157 =
   ![16418462,75159615871,2440531967,78810474136257964,
    433975432670863258079,20301824514566592223,19361351349611,2985381851041]:=by
 apply extendPairReceipt 1048575 2446 6710 6711 1223 1 2445 2 2445 2 (-2) (by decide) _ _ sourcePrefix6711
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
theorem source_moments:
  affineMoments 1048575 2446 6710 9157 =
   ![16418462,75159615871,2440531967,78810474136257964,
    433975432670863258079,20301824514566592223,19361351349611,2985381851041]:=
 sourcePrefix9157
private theorem cofactorPrefix2446:
  affineMoments 1048575 2445 6706 2446 =
   ![2992681,4878070030,0,5115019842672235,9380946391460878990,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix6706:
  affineMoments 1048575 2445 6706 6706 =
   ![13410511,52544852260,0,55097203286301235,254594608751378413690,0,0,0]:=by
 apply extendPairReceipt 1048575 2445 6706 2446 2130 0 2445 0 2446 0 0 (by decide) _ _ cofactorPrefix2446
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem cofactorPrefix6707:
  affineMoments 1048575 2445 6706 6707 =
   ![13412956,52561248430,0,55114395897271195,254709902400542965450,0,0,0]:=by
 rw [show 6707=6706+1 by decide,momentsNext,cofactorPrefix6706]
 decide +kernel
private theorem cofactorPrefix9151:
  affineMoments 1048575 2445 6706 9151 =
   ![16401968,75043100966,2437538064,78688299548117835,
    433061914829218304275,20265414546097770985,19326628057724,2980497800540]:=by
 apply extendPairReceipt 1048575 2445 6706 6707 1222 1 2445 2 2443 2 (-2) (by decide) _ _ cofactorPrefix6707
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem cofactorPrefix9152:
  affineMoments 1048575 2445 6706 9152 =
   ![16401969,75043110117,2437540509,78688309143625215,
    433062002637706338655,20265438007113315085,19326650431919,2980503778565]:=by
 rw [show 9152=9151+1 by decide,momentsNext,cofactorPrefix9151]
 decide +kernel
theorem cofactor_moments:
  affineMoments 1048575 2445 6706 9152 =
   ![16401969,75043110117,2437540509,78688309143625215,
    433062002637706338655,20265438007113315085,19326650431919,2980503778565]:=
 cofactorPrefix9152
open P64Caps.Weighted B6407IntFarkas
abbrev base:ℕ:=2176
abbrev slopeCap:ℕ:=2446
abbrev regularDepth:ℕ:=1039
abbrev threeDepth:ℕ:=233
abbrev finiteDepth:ℕ:=291
abbrev ordinateCap:ℕ:=6710
abbrev priceDegree:ℕ:=16494
abbrev priceWeight:ℕ:=17676823089
abbrev priceGap:ℕ:=186647599
abbrev auxSeed (q:ℕ):=634941228*q
abbrev priceSeed (q:ℕ):=635043960*q
abbrev priceBudget (q:ℕ):=5646800000000000000*q
def priceWitness6430 (q:ℕ):CapWitness:=
 ⟨true,870,(if q=1 then 7298738401 else 5438963712),(if q=1 then 155 else 208),(if q=1 then 146 else 153),(if q=1 then 429940 else 429933),8891478372,(if q=1 then 7300187771 else 10950459944),0,0⟩
theorem priced_check_6430 (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (priceWitness6430 q)=true:=by
 rcases hq with rfl | rfl <;> decide +kernel
theorem height_budget (q H:ℕ) (height:H≤42*q):
  auxSeed q+slopeCap*H≤ priceSeed q:=by
 simp only [auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite) - 1
theorem cleaned_weight {W WF nReg nThree nFinite:ℕ}
  (wf:WF≤5621000) (three:nFinite≤45000) (hv:nThree≤67267)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF - 1048574)):
  W≤ priceWeight:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three ⊢
 norm_num [base,A6430,regularDepth,threeDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
 omega
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF - 1048574))
  (full:nFinite≤ fitFinite+45000) (wf:1048574≤ WF)
  (gap:G < 65601) (rootGap:G=(WF:ℤ) - 1048574 - charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤ lineSum):
  (W:ℤ) - lineSum+2*base*(fits - (A6430:ℤ))≤ priceGap:=by
 have sp:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=by
  simp only [base,A6430,regularDepth,threeDepth,finiteDepth]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only [base,A6430,threeDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
 omega
open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402PrimarySystem B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407NativeLabelAssembly B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open B6407GateOrdinary (count)
open B6407H16Total (exceptionalCount)
open B6407TotalDegree (seeds_exact)
open B6402LocalMoments P64LineOrder
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈selected46 f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈selected46 f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (selected46 f).card
private theorem abstract_load {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A→(i∈F↔i∈M)) (many:A6430≤ A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
    (if i∈B then 2*threeDepth else 0)+(if i∈F then 2*finiteDepth else 0)):=by
  by_cases hi:i∈A
  ·simp only [ite_eq_left hi];split_ifs <;> rfl
  ·have nb:i ∉ B:=fun h=> hi (all h)
   have nf:=full i hi
   simp only [ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs <;> rfl
 simp only [h,Finset.sum_add_distrib, ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,threeDepth,finiteDepth]
 dsimp only [A6430] at many
 omega
theorem all_three_fits {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw [← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430≤ Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 abstract_load (regular f) (selected46 f) (three f) Az (selected46 f) (all_three_fits d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k≤3)
  (eq:resultantOrder (2176+r+t+b) k slopeCap≤ l+2*r):
  (2*2176:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ) - 1)≤ l:=by
 interval_cases k <;> simp [resultantOrder,slopeCap] at eq ⊢ <;> omega
theorem order_sum {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ selected46 f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ) - 1)) ≤
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈selected46 f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ) - 1)≤ L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈selected46 f then finiteDepth else 0)
   (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num [base,slopeCap,regularDepth,threeDepth,finiteDepth,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw [← Finset.sum_filter, ← Finset.sum_filter] at h
 rw [Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  ← Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Site46 (n₁ n₂:ℕ):=Fin n₁ ⊕ Fin n₂
def auxDegree46 {n₁ n₂:ℕ}:Site46 n₁ n₂→ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def erase46 {n₁ n₂:ℕ}:Site46 n₁ n₂→ℕ:=Sum.elim (fun _=> 1) (fun _=> 4)
def SurplusAt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (B6402RegularSystem.Tests 3215 s 1039 J (T+s*H)) +
  Fintype.card (ExceptionalRows49 (Site46 (markedOnes46 f).card (markedTwos46 f).card) s (J+s) T H (fun _=> 291)) +
  Fintype.card (GradedSlots wY (W f marks - f.WF) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
  Fintype.card (ExceptionalColumns49 (Site46 (markedOnes46 f).card (markedTwos46 f).card) s (J+s) T H (fun _=> 291) auxDegree46)
def NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card→J,(∀ r,reg r∈S) ∧ ∀ i∈S, ∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem regular_site {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 ∧
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primary f i marks=3215∧missed f i marks=1039:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ selected46 f:=by
  intro hi
  rcases Finset.mem_union.mp (selected46_sub hi) with ht | h₁
  ·exact h.2 (mem_thinTwos46.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (mem_shallowOnes.mp h₁).1)
 exact ⟨h.1,h.2,by simp [primary,base,regularDepth,hit,hn,hs],
  by simp [missed,regularDepth,hit,hs]⟩
private theorem finite_site {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈selected46 f):missed f i marks=291:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (selected46_sub hit) with ht | h₁
  ·exact (mem_thinTwos46.mp ht).2.1
  ·exact (mem_shallowOnes.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp [missed,hr,hit,finiteDepth]
private theorem tests_const {R:Type} [Fintype R] (m:R→ℕ) (s J T:ℕ)
  (h: ∀ i,m i=3215):
  (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 1039 J T)) =
   Fintype.card R*Fintype.card (B6402RegularSystem.Tests 3215 s 1039 J T):=by
 simp only [h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem finite_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 3 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(mem_shallowOnes.mp hi).1
 obtain ⟨L,n,b,e⟩:=shallow_fibre45 f height i hi
 rw [k] at e
 exact ⟨L,n,b,e⟩
theorem model_capture {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1≤ s) (hH:H≤ T) (room:4≤ J+s)
  (height:mixed q f.F≤ H) (wf:wY - 1≤ f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤(regular f).card*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q wY+2*regularDepth*(regular f).card≤ W f marks+s*(f.WF - (wY - 1)) ∧
   (∀ i,resultantOrder (primary f i marks) (f.k i) s≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0)) ∧
   ∀ z ∉ E, ∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY→evalContact (evalZContact f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    W f marks < (∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (markedOnes46 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (markedTwos46 f)
 let e:Site46 (markedOnes46 f).card (markedTwos46 f).card→I:=Sum.elim e₁ e₂
 have tails (i:Site46 (markedOnes46 f).card (markedTwos46 f).card):
   ∃ L:Fibre K,L≠0∧Bounds L 0 (auxDegree46 i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^(erase46 i)*L:=by
  cases i with
  | inl a=> exact finite_tail f height (e₁ a) (Finset.mem_inter.mp (mem₁ a)).2
  | inr b=> exact thin_fibre46 f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 1039 J (T+s*H))) +
    Fintype.card (ExceptionalRows49 (Site46 (markedOnes46 f).card (markedTwos46 f).card) s (J+s) T H (fun _=> 291)) +
    Fintype.card (GradedSlots wY (W f marks - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
    Fintype.card (ExceptionalColumns49 (Site46 (markedOnes46 f).card (markedTwos46 f).card) s (J+s) T H (fun _=> 291) auxDegree46):=by
  rw [tests_const _ s J _ (fun i=> (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i∧(1039:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i∧1039=missed f i marks)∨(∃ j,e j=i∧291=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(regular_site (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈selected46 f
  ·have hmiss:=(finite_site (marks:=marks) f i hf).symm
   rw [credit_union46] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr j,hj,hmiss⟩
   ·obtain ⟨j,hj⟩:=onto₁ i h₁
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp [missed,hr,hf] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=interpolate_cleared49
  (J:=J) (JB:=J+s) (by decide:1 < wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1039) (fun _=> 291) erase46 cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=> (regular_site (marks:=marks) f _ (rmem i)).1)
  (fun i=> (regular_site (marks:=marks) f _ (rmem i)).2.1)
  L auxDegree46 (fun i=> by cases i <;> simp [auxDegree46] <;> omega) Ln (fun i=> by cases i <;> simp [erase46]) Lb Lf (by
   intro i
   cases i with
   | inl a=> exact (mem_shallowOnes.mp (Finset.mem_inter.mp (mem₁ a)).2).2.1
   | inr b=> exact (mem_thinTwos46.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw [Fintype.card_fin] at loss
 exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩
noncomputable def marginAtWith {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (B6402RegularSystem.Tests 3215 s 1039 J (T+s*H)) +
  Fintype.card (ExceptionalRows49 (Site46 (markedOnes46 f).card (markedTwos46 f).card) s (J+s) T H (fun _=> 291)) +
  gradedCount wY (W f marks - f.WF) (s - 1) q (T - H) (J - 4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
  Fintype.card (ExceptionalColumns49 (Site46 (markedOnes46 f).card (markedTwos46 f).card) s (J+s) T H (fun _=> 291) auxDegree46)
 (rhs:ℤ) - lhs
theorem surplus_iff_positive {u₀ u₁:I→K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < marginAtWith f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt marginAtWith
 simp only [sub_pos,Int.ofNat_lt,gradedCount_card _ _ _ _ _ _ _ _ (by decide:1 < wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2446:ℤ)*(T+1) - q*localMoment m 2446 -
  ((rankKerD (m - k) 2445:ℤ)*((T:ℤ) - H+1) - q*localMoment (m - k) 2445)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 2176 2
 let a:=primaryCost q T H 2176 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 2176 0 - c)+n₁*(a - c) +
  n₃*(primaryCost q T H 2409 3 - c)+nReg*(primaryCost q T H 3215 2 - c) +
  nFin*(primaryCost q T H 2467 2 - c)+nSh*(primaryCost q T H 2467 1 - a)
theorem primary_grouped {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (markedTwos46 f).card (markedOnes46 f).card:=by
 let c:=primaryCost q T H 2176 2
 let a:=primaryCost q T H 2176 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 2176 0 - c else 0) +
    (if f.k i=1 then a - c else 0)+(if f.k i=3 then primaryCost q T H 2409 3 - c else 0) +
    (if i∈regular f then primaryCost q T H 3215 2 - c else 0) +
    (if i∈markedTwos46 f then primaryCost q T H 2467 2 - c else 0) +
    (if i∈markedOnes46 f then primaryCost q T H 2467 1 - a else 0):=by
  have hi:=cap i
  by_cases deep:i∈markedTwos46 f
  ·obtain ⟨kd,ex,_⟩:=mem_thinTwos46.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ markedOnes46 f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (mem_shallowOnes.mp (Finset.mem_inter.mp h).2).1)
   simp [primary,credit_union46,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈markedOnes46 f
  ·obtain ⟨kd,ex,_⟩:=mem_shallowOnes.mp (Finset.mem_inter.mp sh).2
   simp [primary,credit_union46,three,regular,kd,deep,sh,c,a,base,finiteDepth] <;> ring
  interval_cases k:f.k i <;>
   simp [primary,credit_union46,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs <;> simp_all [Finset.mem_filter]
 simp only [term,Finset.sum_add_distrib, ← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H≤ T)
  (p:q*(2446+2*m)≤ T+1) (c:q*(2445+2*(m - k))≤ T - H+1):
  (Fintype.card (Seeds m 2446 q T):ℤ) - Fintype.card (Seeds (m - k) 2445 q (T - H)) =
   primaryCost q T H m k:=by
 have a:=seeds_exact m 2446 q T p
 have b:=seeds_exact (m - k) 2445 q (T - H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem primary_rows_exact {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2446 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks - f.k i) 2445 q (T - H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (markedTwos46 f).card (markedOnes46 f).card:=by
 intro T
 have wide:30000*q≤ T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m≤12000):
   H≤ T∧q*(2446+2*m)≤ T+1∧q*(2445+2*(m - k))≤ T - H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl <;> omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2446 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks - f.k i) 2445 q (T - H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks≤12000:=by unfold primary;split_ifs <;> decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw [← primary_grouped (marks:=marks) f T H cap]
 simp only [Nat.cast_sum, ← Finset.sum_sub_distrib,eq]
private theorem tail_col_sum:(∑ i∈Finset.range 291,((2446:ℤ)+2*i+1))=796467:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 291,((2446:ℤ)+2*i+1)*(3*(i:ℤ)+9156+5*i+1))=8250005879:=by
 decide +kernel
private theorem tail_debt3 (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2446 9156 T H (fun _=> 291)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2446 9156 T H (fun _=> 291) (fun _=> 3)) ≤
   n*(2389401*((T:ℤ)+1)+8250005879*H):=by
 have single:
   (∑ i:Fin 291,(((testBox49 2446 9156 T H i.val).card:ℤ) - (auxBox49 2446 9156 T H 3 i.val).card)) ≤
    2389401*((T:ℤ)+1)+8250005879*H:=by
  have hsum:(∑ i∈Finset.range 291,((2446:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9156+5*(i:ℤ)+1)*H)) =
    2389401*((T:ℤ)+1)+8250005879*H:=by
   have hsplit:(∑ i∈Finset.range 291,((2446:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9156+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 291,((2446:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 291,((2446:ℤ)+2*i+1)*(3*(i:ℤ)+9156+5*i+1)):=by
    rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw [hsplit,tail_col_sum,tail_spec_sum];ring
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw [card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3≤9156+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2446:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only [nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2446 9156 T H (fun _=> 291)):ℤ) =
   (n:ℤ)*(∑ i:Fin 291,((testBox49 2446 9156 T H i.val).card:ℤ)):=by
  simp only [ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2446 9156 T H (fun _=> 291) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 291,((auxBox49 2446 9156 T H 3 i.val).card:ℤ)):=by
  simp only [ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw [hr,hc, ← mul_sub, ← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_spec_sum1:
  (∑ i∈Finset.range 291,((2446:ℤ)+2*i+1)*(1*(i:ℤ)+9156+5*i+1))=8010816489:=by
 decide +kernel
private theorem tail_debt1 (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2446 9156 T H (fun _=> 291)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2446 9156 T H (fun _=> 291) (fun _=> 1)) ≤
   n*(796467*((T:ℤ)+1)+8010816489*H):=by
 have single:
   (∑ i:Fin 291,(((testBox49 2446 9156 T H i.val).card:ℤ) - (auxBox49 2446 9156 T H 1 i.val).card)) ≤
    796467*((T:ℤ)+1)+8010816489*H:=by
  have hsum:(∑ i∈Finset.range 291,((2446:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9156+5*(i:ℤ)+1)*H)) =
    796467*((T:ℤ)+1)+8010816489*H:=by
   have hsplit:(∑ i∈Finset.range 291,((2446:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9156+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 291,((2446:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 291,((2446:ℤ)+2*i+1)*(1*(i:ℤ)+9156+5*i+1)):=by
    rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw [hsplit,tail_col_sum,tail_spec_sum1];ring
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw [card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤9156+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2446:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only [nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2446 9156 T H (fun _=> 291)):ℤ) =
   (n:ℤ)*(∑ i:Fin 291,((testBox49 2446 9156 T H i.val).card:ℤ)):=by
  simp only [ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2446 9156 T H (fun _=> 291) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 291,((auxBox49 2446 9156 T H 1 i.val).card:ℤ)):=by
  simp only [ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw [hr,hc, ← mul_sub, ← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Site46 n₁ n₂) 2446 9156 T H (fun _=> 291)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Site46 n₁ n₂) 2446 9156 T H (fun _=> 291) auxDegree46) ≤
   n₁*(2389401*((T:ℤ)+1)+8250005879*H) +
   n₂*(796467*((T:ℤ)+1)+8010816489*H):=by
 have a:=tail_debt3 n₁ T H ht
 have b:=tail_debt1 n₂ T H ht
 conv_lhs=> rhs;rw [Fintype.card_sigma]
 conv_lhs=> lhs;rw [Fintype.card_sigma]
 rw [Fintype.card_sigma,Fintype.card_sigma] at a b
 simp only [Site46,Fintype.sum_sum_type,auxDegree46,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b ⊢
 rw [add_sub_add_comm]
 exact add_le_add a b
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 10793014527 - 2078*(n₀+n₁+E) - 1612*n₃+582*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=634941228*q
 (W+1)*((T+1)*16418462 - q*75159615871 - h*2440531967) -
  (T+1)*78810474136257964+q*433975432670863258079+h*20301824514566592223 -
  tau*((T+1)*2440531967 - q*19361351349611 - h*2985381851041)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=634941228*q
 (W - WF+2)*((T - H+1)*16401969 - q*75043110117 - h*2437540509) -
  (T - H+1)*78688309143625215+q*433062002637706338655+h*20265438007113315085 -
  tau*((T - H+1)*2437540509 - q*19326650431919 - h*2980503778565)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f:ℤ):ℤ:=
 let T:ℕ:=634941228*q
 let c:=primaryCost q T H 2176 2
 let a:=primaryCost q T H 2176 1
 2097152*c+n₀*(primaryCost q T H 2176 0 - c)+n₁*(a - c) +
  n₃*(primaryCost q T H 2409 3 - c)+nReg*(primaryCost q T H 3215 2 - c) +
  f*(primaryCost q T H 2467 1 - a) +
  nReg*3911835*((T:ℤ)+2446*H+1)+f*(2389401*((T:ℤ)+1)+8250005879*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau - cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) f
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f tau:ℤ):Prop:=
 (1048575*(6710+2446)+2446*tau≤ affineWeight n₀ n₁ n₃ E f) ∧
 (1048575*(6710+2446 - 5)+2445*tau≤ affineWeight n₀ n₁ n₃ E f - (t+5242874)) ∧
 ((0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f tau) ∨ (n₃≤4000 ∧ 260000≤t+2*n₀+n₁ ∧ 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau ∧
 0 < rawMargin q (36*q) 0 t n₀ n₁ n₃ E f tau ∧
 0 < rawMargin q (36*q) (31*q) t n₀ n₁ n₃ E f tau))
theorem raw_margin_large53 (q H h:ℕ) (hq:q=1∨q=2)
  (_lo:5*q≤ H) (hi:H≤42*q) (seed:h+5*q≤ H)
  (t n₀ n₁ n₃ E f tau:ℤ) (positive:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f tau:=by
 obtain ⟨p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f tau =
   (42*(q:ℤ) - H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau +
   ((H:ℤ) - 5*q - h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f tau +
   h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f tau:=by
  unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
  push_cast
  ring
 have qp:0 < q:=by omega
 have a:0≤42*(q:ℤ) - H:=by omega
 have b:0≤(H:ℤ) - 5*q - h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0 < 42*(q:ℤ) - H∨0 < (H:ℤ) - 5*q - h∨0 < (h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
theorem raw_margin_small53 (q H h:ℕ) (hq:q=1∨q=2)
  (_lo:5*q≤ H) (hi:H≤36*q) (seed:h+5*q≤ H)
  (t n₀ n₁ n₃ E f tau:ℤ) (positive:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau ∧
 0 < rawMargin q (36*q) 0 t n₀ n₁ n₃ E f tau ∧
 0 < rawMargin q (36*q) (31*q) t n₀ n₁ n₃ E f tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f tau:=by
 obtain ⟨p₀,p₁,p₂⟩:=positive
 have eq:31*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f tau =
   (36*(q:ℤ) - H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau +
   ((H:ℤ) - 5*q - h)*rawMargin q (36*q) 0 t n₀ n₁ n₃ E f tau +
   h*rawMargin q (36*q) (31*q) t n₀ n₁ n₃ E f tau:=by
  unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
  push_cast
  ring
 have qp:0 < q:=by omega
 have a:0≤36*(q:ℤ) - H:=by omega
 have b:0≤(H:ℤ) - 5*q - h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤31*(q:ℤ)) bad
 rcases (show 0 < 36*(q:ℤ) - H∨0 < (H:ℤ) - 5*q - h∨0 < (h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
theorem raw_margin_positive (q H h:ℕ) (hq:q=1∨q=2)
  (_lo:5*q≤ H) (hi:H≤42*q) (seed:h+5*q≤ H)
  (t n₀ n₁ n₃ E f tau:ℤ) (positive:AffinePass q t n₀ n₁ n₃ E f tau)
  (tight:n₃≤4000 → 260000≤t+2*n₀+n₁ → H≤36*q):
  0 < rawMargin q H h t n₀ n₁ n₃ E f tau:=by
 rcases positive with ⟨_,_,big|⟨few,low,small⟩⟩
 ·exact raw_margin_large53 q H h hq _lo hi seed t n₀ n₁ n₃ E f tau big
 ·exact raw_margin_small53 q H h hq _lo (tight few low) seed t n₀ n₁ n₃ E f tau small
def AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 AffinePass q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (selected46 f).card tau
private theorem weight_affine (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1≤2*(base*A6430+(regularDepth*r+threeDepth*n₃)+finiteDepth*f):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num [base,A6430,regularDepth,threeDepth,finiteDepth]
 omega
private theorem widths_from_affine (q W WF tau:ℕ) (n₀ n₁ n₃ E f:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:AffinePass q ((WF:ℤ) - 5242874) n₀ n₁ n₃ E f tau):
  1048575*(6710+2446)+2446*tau≤ W∧1048575*(6706+2445)+2445*tau≤ W - WF∧WF≤ W:=by
 obtain ⟨sr,cr,_⟩:=pass
 rw [← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1∨q=2) (height:H≤42*q) (bound:h+5*q≤ H):
  q*(6710+2446)+h*2446≤ auxSeed q+1∧q*(6710+2446 - 5)+h*2445≤ auxSeed q - H+1∧H≤ auxSeed q:=by
 rcases hq with rfl | rfl <;> simp only [auxSeed] <;> omega
private theorem source_linear (q h W tau:ℕ):
  rectangleDimension 1048575 W 2446 q (auxSeed q) 6710 tau h 1=sourcePart q h W tau:=by
 rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw [source_moments]
 norm_num [sourcePart,auxSeed]
private theorem cofactor_linear (q H h W WF tau:ℕ) (hWF:WF≤ W) (hH:H≤ auxSeed q):
  rectangleDimension 1048575 (W - WF) 2445 q (auxSeed q - H) 6706 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw [cofactor_moments]
 norm_num [cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem profile_partition {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card≤ count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=> 1)
 simp only [Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem total_linear (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau - cofactorPart q H h W WF tau - 2*affineDebt q H n₀ n₁ n₃ nReg f =
   rawMargin q H h t n₀ n₁ n₃ E f tau:=by
 unfold rawMargin
 have rr:nReg=2097152 - n₀ - n₁ - n₃ - E:=by omega
 rw [ww,tw,rr]
private theorem localBaseM2:
  rankKerD 2174 2445=7495381325∧localMoment 2174 2445=18238428393825:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1:
  rankKerD 2175 2445=7503065600∧localMoment 2175 2445=18261637768800:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 2176 2445=7510754496∧localMoment 2176 2445=18284867868960:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 2176 2446=7513123072∧localMoment 2176 2446=18294095841056:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2:
  rankKerD 3213 2445=18082076006∧localMoment 3213 2445=55573917957488:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 3215 2446=18113005560∧localMoment 3215 2446=55699567884540:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS:
  rankKerD 2409 2446=9433278635∧localMoment 2409 2446=24298984945675:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC:
  rankKerD 2406 2445=9404011801∧localMoment 2406 2445=24202164964095:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localForcedS:
  rankKerD 2467 2446=9951743242∧localMoment 2467 2446=25986085643768:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localForcedC:
  rankKerD 2465 2445=9930551900∧localMoment 2465 2445=25914142130180:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localShallowC:
  rankKerD 2466 2445=9939622871∧localMoment 2466 2445=25943875993205:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem worst_extra45 (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q):
  let T:=auxSeed q
  primaryCost q T H 2467 2 - primaryCost q T H 2176 2 +
   (796467*((T:ℤ)+1)+8010816489*H) ≤
  primaryCost q T H 2467 1 - primaryCost q T H 2176 1 +
   (2389401*((T:ℤ)+1)+8250005879*H):=by
 rcases hq with rfl | rfl <;>
  norm_num [auxSeed,primaryCost,localForcedS.1,localForcedS.2,localForcedC.1,localForcedC.2,
   localBaseM2.1,localBaseM2.2,localBaseM1.1,localBaseM1.2,localBaseS.1,localBaseS.2,
   localShallowC.1,localShallowC.2] <;> omega
theorem surplus_of_affine {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (window:HeightWindow53 f)
  (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=auxSeed q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ) - 5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let nF:=(selected46 f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=profile_partition cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  weight_affine nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
 have seed:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H≤42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(rectangle_bounds 1048575 wt 2446 q T 6710 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(rectangle_bounds 1048575 (wt - f.WF) 2445 q (T - H) 6706 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw [source_linear] at src
 rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
 have p:=primary_rows_exact (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (markedOnes46 f).card (markedTwos46 f).card T H hT
 have rr:(Fintype.card (B6402RegularSystem.Tests 3215 2446 1039 6710 (T+2446*H)):ℤ)
   = 3911835*((T:ℤ)+2446*H+1):=by
  rw [B6402RegularSystem.card_tests 3215 2446 1039 6710 _ (by decide) (by decide)]
  norm_num [B6402InterpolationPrice.regularCost,Nat.cast_mul,Nat.cast_add]
 have zt:0≤ t:=by dsimp [t];omega
 have positive:=raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau pass (by
  intro few low
  apply window
  ·change n₃≤4000
   omega
  ·change 260000≤f.WF-5242874+2*n₀+n₁
   dsimp only [t] at low
   omega)
 rw [← total_linear (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight (by dsimp [t];ring)] at positive
 apply (surplus_iff_positive f d).mpr
 unfold marginAtWith
 simp only [slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2446 - 1=2445 by decide,show 6710 - 4=6706 by decide,
  show 6710+2446=9156 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (worst_extra45 q H hq Hhi)
  (Int.natCast_nonneg (markedTwos46 f).card)
 dsimp only [H,auxSeed] at deepBound
 rw [credit_card46,Nat.cast_add] at positive
 rw [rr]
 linarith only [src,cof,p,ex,positive,deepBound]
def encodedCorner42 (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f tau
attribute [local irreducible] rankKerD localMoment in
theorem conservative_of_encodedCorner42 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f tau:ℤ}
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau:0≤ tau)
  (hf:0≤ f) (hfail:encodedCorner42 q corner t n₀ n₁ n₃ E f tau≤0):
  -262152603726+1000000*t+1870108*n₀+932548*n₁ - 941194*n₃ - 182392*tau+42274*f - 4449*E≤0:=by
 rcases hq with rfl | rfl <;> fin_cases corner <;>
  norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,encodedCorner42,
   localForcedS.1,localForcedS.2,localShallowC.1,localShallowC.2,
   localBaseM2.1,localBaseM2.2,localBaseM1.1,localBaseM1.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,localRegM2.1,localRegM2.2,localRegS.1,localRegS.2,
   localThirdS.1,localThirdS.2,localThirdC.1,localThirdC.2] at hfail <;>
  linarith only [hfail,hn0,hn1,hn3,hE,htau,hf]
private theorem paid42 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f tau:ℤ} (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E)
  (htau:0≤ tau) (hf:0≤ f) (many:4000<n₃)
  (hh:3999900*262144+10000000+729568*tau≤4000000*t+7480432*n₀+3730192*n₁-3786776*n₃+169096*f-17796*E):0 < encodedCorner42 q corner t n₀ n₁ n₃ E f tau:=by
 by_contra! bad
 have hc:=conservative_of_encodedCorner42 q hq corner hn0 hn1 hn3 hE htau hf bad
 linarith only [hc,hh,htau,hf,many]
def encodedCorner36 (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f tau:ℤ):ℤ:=
 rawMargin q (![5*q,36*q,36*q] corner) (![0,0,31*q] corner) t n₀ n₁ n₃ E f tau
attribute [local irreducible] rankKerD localMoment in
theorem conservative_of_encodedCorner36 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f tau:ℤ}
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau:0≤ tau)
  (hf:0≤ f) (hfail:encodedCorner36 q corner t n₀ n₁ n₃ E f tau≤0):
  -262137021867+1000000*t+1870108*n₀+932548*n₁ - 941194*n₃ - 182391*tau+42281*f - 4449*E≤0:=by
 rcases hq with rfl | rfl <;> fin_cases corner <;>
  norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,encodedCorner36,
   localForcedS.1,localForcedS.2,localShallowC.1,localShallowC.2,
   localBaseM2.1,localBaseM2.2,localBaseM1.1,localBaseM1.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,localRegM2.1,localRegM2.2,localRegS.1,localRegS.2,
   localThirdS.1,localThirdS.2,localThirdC.1,localThirdC.2] at hfail <;>
  linarith only [hfail,hn0,hn1,hn3,hE,htau,hf]
private theorem paid36 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f tau:ℤ} (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E)
  (htau:0≤ tau) (hf:0≤ f)
  (hh:3999900*262144+10000000+729568*tau≤4000000*t+7480432*n₀+3730192*n₁-3786776*n₃+169096*f-17796*E):0 < encodedCorner36 q corner t n₀ n₁ n₃ E f tau:=by
 by_contra! bad
 have hc:=conservative_of_encodedCorner36 q hq corner hn0 hn1 hn3 hE htau hf bad
 linarith only [hc,hh,htau,hf,hn3]
theorem affinePass_of_common (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f tau:ℤ}
  (ht0:0≤ t) (hthi:t≤378126)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau0:0≤ tau)
  (h01:t+2*(n₀+n₁)≤480220) (hEn3:E+n₃≤201801) (htau_le:tau≤ t)
  (hf:0≤ f) (fhi:f≤45000) (mid47:1000*t+1360*(n₀+n₁)≤312040000+1051*n₃) (ev47:E+3*n₃ ≤201801)
  (hineq:3999900*262144+10000000+729568*tau≤4000000*t+7480432*n₀+3730192*n₁-3786776*n₃+169096*f-17796*E):
  AffinePass q t n₀ n₁ n₃ E f tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight; omega
 ·unfold affineWeight; omega
 ·by_cases hv : 4000<n₃
  ·left
   exact ⟨paid42 q hq 0 hn0 hn1 hn3 hE htau0 hf hv hineq,
    paid42 q hq 1 hn0 hn1 hn3 hE htau0 hf hv hineq,
    paid42 q hq 2 hn0 hn1 hn3 hE htau0 hf hv hineq⟩
  ·right
   have low:260000≤t+2*n₀+n₁:=by
    linarith only [hineq,hn0,hn1,hn3,hE,htau0,fhi]
   exact ⟨by omega,low,paid36 q hq 0 hn0 hn1 hn3 hE htau0 hf hineq,
    paid36 q hq 1 hn0 hn1 hn3 hE htau0 hf hineq,
    paid36 q hq 2 hn0 hn1 hn3 hE htau0 hf hineq⟩
private theorem reserved_room {u₀ u₁:I→K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q ≤
   5647000000000000000*q - 500000000*q - escapeReserve q - denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only [priceBudget]
 omega
private theorem card_regular {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card≤2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem payment_6430_of_surplus {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5621000)
  (height:mixed q f.F≤42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤201801)
  (smallOnes:count f.k 1≤240110)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z) < 65601)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5647000000000000000*q - 500000000*q - escapeReserve q - denominatorReserve q):=by
 have many: ∀ z∈S,A6430≤(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430≤ B6407HybridP64.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H≤ auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY - 1≤ f.WF:=(by decide:wY - 1≤5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=model_capture f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(selected46 f).card≤45000:=by
  rw [selected46_card]
  exact min_le_left _ _
 have qw':weightedSupportDegree Q' wY≤ priceWeight:=cleaned_weight wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree≤ priceSeed q:=
  (zcap' j a).trans (height_budget q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree≤ wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (evalZContact f.F z) (P z)=0:=by
   rw [← d.message, ← d.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw [B6407HybridP64.eval_linePow, ← d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (weightedSupportDegree Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card - (B6407HybridP64.A:ℤ))≤ priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ) - 1048574 - ∑ i∈Az z,(2*(f.k i:ℤ) - 1):=
   B6407BetaMarked.charge_identity d cap
  have forced:three f ⊆ Az z:=all_three_fits d
  have eq:(selected46 f).card≤(Az z ∩ selected46 f).card+45000:=by omega
  have hdef:=cleaned_deficit _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)≤(B6407HybridP64.A:ℤ):=by decide
  have hbase:(0:ℤ)≤2*(base:ℤ):=by decide
  nlinarith only [hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (priceWitness6430 q)
   (priced_check_6430 q hq) qn' qd' zc' qw'
   (fun z hz=> van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=> S \ E',fun _=> priceBudget q,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw [Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (card_regular f) height)) _).trans (reserved_room f)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.UnifiedPayer42
