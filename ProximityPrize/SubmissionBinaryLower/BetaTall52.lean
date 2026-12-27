import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false
section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.TallPayer52
open B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem sourcePrefix2321:
  affineMoments 1048575 2464 6018 2465 =
   ![3039345,4992630720,0,5235145260908640,9675857228474393880,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix5371:
  affineMoments 1048575 2464 6018 6019 =
   ![11798178,42143221778,0,44190315490857998,184571384724704879748,0,0,0]:=by
 apply extendPairReceipt 1048575 2464 6018 2465 1777 0 2464 0 2465 0 0 (by decide) _ _ sourcePrefix2321
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix7691:
  affineMoments 1048575 2464 6018 8483 =
   ![14833826,62906548978,2494797536,65962216323039806,334561206378347980108,18966522445572979816,18087906974368,3074215402720]:=by
 apply extendPairReceipt 1048575 2464 6018 6019 1232 1 2463 2 2463 2 (-2) (by decide) _ _ sourcePrefix5371
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source_moments:
  affineMoments 1048575 2464 6018 8483 =
   ![14833826,62906548978,2494797536,65962216323039806,334561206378347980108,18966522445572979816,18087906974368,3074215402720]:=
 sourcePrefix7691
private theorem cofactorPrefix2320:
  affineMoments 1048575 2463 6014 2464 =
   ![3036880,4986556960,0,5228776471053520,9660164530271378200,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix5366:
  affineMoments 1048575 2463 6014 6014 =
   ![11782305,42054041710,0,44096803524979795,184032956564305803250,0,0,0]:=by
 apply extendPairReceipt 1048575 2463 6014 2464 1775 0 2463 0 2464 0 0 (by decide) _ _ cofactorPrefix2320
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix5367:
  affineMoments 1048575 2463 6014 6015 =
   ![11784768,42068854192,0,44112335520260992,184126365983926922008,0,0,0]:=by
 rw[show 6015=6014+1 by decide,momentsNext,cofactorPrefix5366]
 decide +kernel
private theorem cofactorPrefix7685:
  affineMoments 1048575 2463 6014 8477 =
   ![14817952,62802182193,2491759425,65852779948421439,333805063432972741206,18931664658088890940,18054663958877,3069222776927]:=by
 apply extendPairReceipt 1048575 2463 6014 6015 1231 1 2463 2 2461 2 (-2) (by decide) _ _ cofactorPrefix5367
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix7686:
  affineMoments 1048575 2463 6014 8478 =
   ![14817953,62802190670,2491761888,65852788837189251,333805138783057483530,18931686551124011896,18054684837728,3069228843296]:=by
 rw[show 8478=8477+1 by decide,momentsNext,cofactorPrefix7685]
 decide +kernel
theorem cofactor_moments:
  affineMoments 1048575 2463 6014 8478 =
   ![14817953,62802190670,2491761888,65852788837189251,333805138783057483530,18931686551124011896,18054684837728,3069228843296]:=
 cofactorPrefix7686
open P64Caps.Weighted B6407IntFarkas
abbrev base:ℕ:=1947
abbrev slopeCap:ℕ:=2464
abbrev regularDepth:ℕ:=1072
abbrev threeDepth:ℕ:=615
abbrev finiteDepth:ℕ:=306
abbrev ordinateCap:ℕ:=6018
abbrev priceDegree:ℕ:=15874
abbrev priceWeight:ℕ:=17252284823
abbrev priceGap:ℕ:=222688799
abbrev auxSeed (q:ℕ):=679482215*q
abbrev priceSeed (q:ℕ):=679585703*q
abbrev priceBudget (q:ℕ):=5939900000000000000*q
def priceWitness6430 (q:ℕ):CapWitness:=
 ⟨true,851,4600592248,240,159,428406,8739874876,(if q=1 then 13338369972 else 22307883988),0,0⟩
theorem priced_check_6430 (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (priceWitness6430 q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem height_budget (q H:ℕ) (height:H≤42*q):
  auxSeed q+slopeCap*H≤ priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem cleaned_weight {W WF nReg nThree nFinite:ℕ}
  (wf:WF≤5660000) (three:nFinite≤45000) (hv:nThree≤89600)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)):
  W≤ priceWeight:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
 omega
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (full:nFinite≤ fitFinite+45000) (wf:1048574≤ WF)
  (gap:G<79201) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤ lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))≤ priceGap:=by
 have sp:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=by
  simp only[base,A6430,regularDepth,threeDepth,finiteDepth]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,threeDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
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
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=> hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,threeDepth,finiteDepth]
 dsimp only[A6430] at many
 omega
theorem all_three_fits {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430≤ Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 abstract_load (regular f) (selected46 f) (three f) Az (selected46 f) (all_three_fits d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k≤3)
  (eq:resultantOrder (1947+r+t+b) k slopeCap≤ l+2*r):
  (2*1947:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)≤ l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ selected46 f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) ≤
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈selected46 f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤ L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈selected46 f then finiteDepth else 0)
   (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,slopeCap,regularDepth,threeDepth,finiteDepth,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[← Finset.sum_filter,← Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  ← Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Site46 (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def auxDegree46 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄→ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def SurplusAt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (B6402RegularSystem.Tests 3019 s 1072 J (T+s*H)) +
  Fintype.card (ExceptionalRows49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 306)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 306) auxDegree46)
def NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card→J,(∀ r,reg r∈S)∧∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem regular_site {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 ∧
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primary f i marks=3019∧missed f i marks=1072:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ selected46 f:=by
  intro hi
  rcases Finset.mem_union.mp (selected46_sub hi) with ht | h₁
  ·exact h.2 (mem_thinTwos46.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (mem_shallowOnes.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem finite_site {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈selected46 f):missed f i marks=306:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (selected46_sub hit) with ht | h₁
  ·exact (mem_thinTwos46.mp ht).2.1
  ·exact (mem_shallowOnes.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem tests_const {R:Type} [Fintype R] (m:R→ℕ) (s J T:ℕ)
  (h: ∀ i,m i=3019):
  (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 1072 J T)) =
   Fintype.card R*Fintype.card (B6402RegularSystem.Tests 3019 s 1072 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem finite_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 3 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(mem_shallowOnes.mp hi).1
 obtain ⟨L,n,b,e⟩:=shallow_fibre45 f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem model_capture {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1≤ s) (hH:H≤ T) (room:4≤ J+s)
  (height:mixed q f.F≤ H) (wf:wY-1≤ f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤(regular f).card*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q wY+2*regularDepth*(regular f).card≤ W f marks+s*(f.WF-(wY-1)) ∧
   (∀ i,resultantOrder (primary f i marks) (f.k i) s≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0)) ∧
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY→evalContact (evalZContact f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (wideMarked54 f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (tightMarked54 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (markedTwos46 f)
 let e:Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card→I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card):
   ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (auxDegree46 i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=> exact ⟨1,by decide,finite_tail f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=> cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=tight_fibre54 f height (e₄ c) hi
    rw[(mem_shallowOnes.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=> exact thin_fibre46 f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 1072 J (T+s*H))) +
    Fintype.card (ExceptionalRows49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 306)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 306) auxDegree46):=by
  rw[tests_const _ s J _ (fun i=> (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i∧(1072:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i∧1072=missed f i marks)∨(∃ j,e j=i∧306=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(regular_site (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈selected46 f
  ·have hmiss:=(finite_site (marks:=marks) f i hf).symm
   rw[credit_union46] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈tightMarked54 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=interpolate_cleared49
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1072) (fun _=> 306) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=> (regular_site (marks:=marks) f _ (rmem i)).1)
  (fun i=> (regular_site (marks:=marks) f _ (rmem i)).2.1)
  L auxDegree46 (fun i=> by cases i<;>simp[auxDegree46]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=> exact (mem_shallowOnes.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=> cases t with
    | inr c=> exact (mem_shallowOnes.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=> exact (mem_thinTwos46.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at loss
 exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩
noncomputable def marginAtWith {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (B6402RegularSystem.Tests 3019 s 1072 J (T+s*H)) +
  Fintype.card (ExceptionalRows49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 306)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 306) auxDegree46)
 (rhs:ℤ)-lhs
theorem surplus_iff_positive {u₀ u₁:I→K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < marginAtWith f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt marginAtWith
 simp only[sub_pos,Int.ofNat_lt,gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2464:ℤ)*(T+1)-q*localMoment m 2464 -
  ((rankKerD (m-k) 2463:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2463)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1947 2
 let a:=primaryCost q T H 1947 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1947 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2562 3-c)+nReg*(primaryCost q T H 3019 2-c) +
  nFin*(primaryCost q T H 2253 2-c)+nSh*(primaryCost q T H 2253 1-a)
theorem primary_grouped {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (markedTwos46 f).card (markedOnes46 f).card:=by
 let c:=primaryCost q T H 1947 2
 let a:=primaryCost q T H 1947 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1947 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2562 3-c else 0) +
    (if i∈regular f then primaryCost q T H 3019 2-c else 0) +
    (if i∈markedTwos46 f then primaryCost q T H 2253 2-c else 0) +
    (if i∈markedOnes46 f then primaryCost q T H 2253 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈markedTwos46 f
  ·obtain ⟨kd,ex,_⟩:=mem_thinTwos46.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ markedOnes46 f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (mem_shallowOnes.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,credit_union46,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈markedOnes46 f
  ·obtain ⟨kd,ex,_⟩:=mem_shallowOnes.mp (Finset.mem_inter.mp sh).2
   simp[primary,credit_union46,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,credit_union46,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H≤ T)
  (p:q*(2464+2*m)≤ T+1) (c:q*(2463+2*(m-k))≤ T-H+1):
  (Fintype.card (Seeds m 2464 q T):ℤ)-Fintype.card (Seeds (m-k) 2463 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=seeds_exact m 2464 q T p
 have b:=seeds_exact (m-k) 2463 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem primary_rows_exact {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2464 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2463 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (markedTwos46 f).card (markedOnes46 f).card:=by
 intro T
 have wide:30000*q≤ T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m≤12000):
   H≤ T∧q*(2464+2*m)≤ T+1∧q*(2463+2*(m-k))≤ T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2464 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2463 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks≤12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← primary_grouped (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem tail_col_sum:(∑ i∈Finset.range 306,((2464:ℤ)+2*i+1))=847620:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 306,((2464:ℤ)+2*i+1)*(3*(i:ℤ)+8482+5*i+1))=8262659940:=by
 decide +kernel
private theorem tail_debt3 (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2464 8482 T H (fun _=> 306)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2464 8482 T H (fun _=> 306) (fun _=> 3)) ≤
   n*(2542860*((T:ℤ)+1)+8262659940*H):=by
 have single:
   (∑ i:Fin 306,(((testBox49 2464 8482 T H i.val).card:ℤ)-(auxBox49 2464 8482 T H 3 i.val).card)) ≤
    2542860*((T:ℤ)+1)+8262659940*H:=by
  have hsum:(∑ i∈Finset.range 306,((2464:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8482+5*(i:ℤ)+1)*H)) =
    2542860*((T:ℤ)+1)+8262659940*H:=by
   have hsplit:(∑ i∈Finset.range 306,((2464:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8482+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2464:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 306,((2464:ℤ)+2*i+1)*(3*(i:ℤ)+8482+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3≤8482+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2464:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2464 8482 T H (fun _=> 306)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((testBox49 2464 8482 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2464 8482 T H (fun _=> 306) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((auxBox49 2464 8482 T H 3 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_spec_sum1:
  (∑ i∈Finset.range 306,((2464:ℤ)+2*i+1)*(1*(i:ℤ)+8482+5*i+1))=7994585070:=by
 decide +kernel
private theorem tail_debt1 (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2464 8482 T H (fun _=> 306)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2464 8482 T H (fun _=> 306) (fun _=> 1)) ≤
   n*(847620*((T:ℤ)+1)+7994585070*H):=by
 have single:
   (∑ i:Fin 306,(((testBox49 2464 8482 T H i.val).card:ℤ)-(auxBox49 2464 8482 T H 1 i.val).card)) ≤
    847620*((T:ℤ)+1)+7994585070*H:=by
  have hsum:(∑ i∈Finset.range 306,((2464:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8482+5*(i:ℤ)+1)*H)) =
    847620*((T:ℤ)+1)+7994585070*H:=by
   have hsplit:(∑ i∈Finset.range 306,((2464:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8482+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2464:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 306,((2464:ℤ)+2*i+1)*(1*(i:ℤ)+8482+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum1];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤8482+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2464:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2464 8482 T H (fun _=> 306)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((testBox49 2464 8482 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2464 8482 T H (fun _=> 306) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((auxBox49 2464 8482 T H 1 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Site46 n₁ n₂ n₄) 2464 8482 T H (fun _=> 306)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Site46 n₁ n₂ n₄) 2464 8482 T H (fun _=> 306) auxDegree46) ≤
   n₁*(2542860*((T:ℤ)+1)+8262659940*H) +
   n₂*(847620*((T:ℤ)+1)+7994585070*H) +
   n₄*(847620*((T:ℤ)+1)+7994585070*H):=by
 have a:=tail_debt3 n₁ T H ht
 have b:=tail_debt1 n₂ T H ht
 have c:=tail_debt1 n₄ T H ht
 conv_lhs=> rhs;rw[Fintype.card_sigma]
 conv_lhs=> lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Site46,Fintype.sum_sum_type,auxDegree46,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[←add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 10248277047-2144*(n₀+n₁+E)-914*n₃+612*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=679482215*q
 (W+1)*((T+1)*14833826-q*62906548978-h*2494797536) -
  (T+1)*65962216323039806+q*334561206378347980108+h*18966522445572979816 -
  tau*((T+1)*2494797536-q*18087906974368-h*3074215402720)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=679482215*q
 (W-WF+2)*((T-H+1)*14817953-q*62802190670-h*2491761888) -
  (T-H+1)*65852788837189251+q*333805138783057483530+h*18931686551124011896 -
  tau*((T-H+1)*2491761888-q*18054684837728-h*3069228843296)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=679482215*q
 let c:=primaryCost q T H 1947 2
 let a:=primaryCost q T H 1947 1
 2097152*c+n₀*(primaryCost q T H 1947 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2562 3-c)+nReg*(primaryCost q T H 3019 2-c) +
  f*(primaryCost q T H 2253 1-a) +
  nReg*3769152*((T:ℤ)+2464*H+1)+f*(2542860*((T:ℤ)+1)+8262659940*H)-r₄*(1695240*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(6018+2464)+2464*tau≤ affineWeight n₀ n₁ n₃ E f) ∧
 (1048575*(6018+2464-5)+2463*tau≤ affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem raw_margin_positive (q H h:ℕ) (hq:q=1∨q=2)
  (_lo:5*q≤ H) (hi:H≤42*q) (seed:h+5*q≤ H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:AffinePass q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (selected46 f).card (tightMarked54 f).card tau
private theorem weight_affine (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1≤2*(base*A6430+(regularDepth*r+threeDepth*n₃)+finiteDepth*f):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth]
 omega
private theorem widths_from_affine (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(6018+2464)+2464*tau≤ W∧1048575*(6014+2463)+2463*tau≤ W-WF∧WF≤ W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1∨q=2) (height:H≤42*q) (bound:h+5*q≤ H):
  q*(6018+2464)+h*2464≤ auxSeed q+1∧q*(6018+2464-5)+h*2463≤ auxSeed q-H+1∧H≤ auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem source_linear (q h W tau:ℕ):
  rectangleDimension 1048575 W 2464 q (auxSeed q) 6018 tau h 1=sourcePart q h W tau:=by
 rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[source_moments]
 norm_num[sourcePart,auxSeed]
private theorem cofactor_linear (q H h W WF tau:ℕ) (hWF:WF≤ W) (hH:H≤ auxSeed q):
  rectangleDimension 1048575 (W-WF) 2463 q (auxSeed q-H) 6014 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[cofactor_moments]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]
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
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem total_linear (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem localBaseM2:
  rankKerD 1945 2463=5889413320∧localMoment 1945 2463=13574238514410:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1:
  rankKerD 1946 2463=5896100749∧localMoment 1946 2463=13593150537351:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 1947 2463=5902792588∧localMoment 1947 2463=13612080863997:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 1947 2464=5904688966∧localMoment 1947 2464=13619213773781:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2:
  rankKerD 3017 2463=15766332323∧localMoment 3017 2463=46642383316312:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 3019 2464=15794720770∧localMoment 3019 2464=46752984661280:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS:
  rankKerD 2562 2464=10895699507∧localMoment 2562 2464=29172010944538:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC:
  rankKerD 2559 2463=10863660560∧localMoment 2559 2463=29061387629800:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localForcedS:
  rankKerD 2253 2464=8164998919∧localMoment 2253 2464=20327598067007:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localForcedC:
  rankKerD 2251 2463=8146287964∧localMoment 2251 2463=20267448658041:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localShallowC:
  rankKerD 2252 2463=8154371518∧localMoment 2252 2463=20292478242927:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem worst_extra45 (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q):
  let T:=auxSeed q
  primaryCost q T H 2253 2-primaryCost q T H 1947 2 +
   (847620*((T:ℤ)+1)+7994585070*H) ≤
  primaryCost q T H 2253 1-primaryCost q T H 1947 1 +
   (2542860*((T:ℤ)+1)+8262659940*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[auxSeed,primaryCost,localForcedS.1,localForcedS.2,localForcedC.1,localForcedC.2,
   localBaseM2.1,localBaseM2.2,localBaseM1.1,localBaseM1.2,localBaseS.1,localBaseS.2,
   localShallowC.1,localShallowC.2]<;>omega
theorem surplus_of_affine {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q)
  (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=auxSeed q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(tightMarked54 f).card
 let nF:=(selected46 f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=profile_partition cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  weight_affine nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H≤42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(rectangle_bounds 1048575 wt 2464 q T 6018 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(rectangle_bounds 1048575 (wt-f.WF) 2463 q (T-H) 6014 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[source_linear] at src
 rw[cofactor_linear _ _ _ _ _ _ hW hT] at cof
 have p:=primary_rows_exact (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card T H hT
 have rr:(Fintype.card (B6402RegularSystem.Tests 3019 2464 1072 6018 (T+2464*H)):ℤ)
   = 3769152*((T:ℤ)+2464*H+1):=by
  rw[B6402RegularSystem.card_tests 3019 2464 1072 6018 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,Nat.cast_mul,Nat.cast_add]
 have zt:0≤ t:=by dsimp[t];omega
 have positive:=raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← total_linear (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (surplus_iff_positive f d).mpr
 unfold marginAtWith
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2464-1=2463 by decide,show 6018-4=6014 by decide,
  show 6018+2464=8482 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (worst_extra45 q H hq Hhi)
  (Int.natCast_nonneg (markedTwos46 f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[credit_card46,Nat.cast_add] at positive
 rw[rr]
 rw[wideCard54,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (tightMarked54 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def encodedCorner42 (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD localMoment in
theorem conservative_of_encodedCorner42 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau:0≤ tau)
  (hf:0≤ f) (hr:0≤ r₄) (hfail:encodedCorner42 q corner t n₀ n₁ n₃ E f r₄ tau≤0):
  -1065923679871+4000000*t+7150963*n₀+3537954*n₁-3881740*n₃-820235*tau+148118*f+912788*r₄-72680*E≤0:=by
 rcases hq with rfl | rfl<;>fin_cases corner <;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,encodedCorner42,
   localForcedS.1,localForcedS.2,localShallowC.1,localShallowC.2,
   localBaseM2.1,localBaseM2.2,localBaseM1.1,localBaseM1.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,localRegM2.1,localRegM2.2,localRegS.1,localRegS.2,
   localThirdS.1,localThirdS.2,localThirdC.1,localThirdC.2] at hfail <;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr]
private theorem paid42 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E)
  (htau:0≤ tau) (hf:0≤ f) (hr:0≤ r₄)
  (tauCap:tau≤417126) (fCap:f≤45000)
  (hh:4066138*262144+10000000+820235*tau≤4000000*t+7150963*n₀+3537954*n₁-3881740*n₃+148118*f+912788*r₄-72680*E):0<encodedCorner42 q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=conservative_of_encodedCorner42 q hq corner hn0 hn1 hn3 hE htau hf hr bad
 linarith only[hc,hh,htau,hf,hn3,tauCap,fCap]
theorem affinePass_of_common (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0≤ t) (hthi:t≤417126)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau0:0≤ tau)
  (h01:t+2*(n₀+n₁)≤518825) (hEn3:E+n₃≤268800) (htau_le:tau≤ t)
  (hf:0≤ f) (hr:0≤ r₄) (mid47:1000*t+1317*(n₀+n₁)≤318477000+1145*n₃) (ev47:E+3*n₃ ≤268800)
  (sh69:1000*t+1280*(2*n₀+n₁)≤314511000+1210*n₃) (fCap:f≤45000)
  (hineq:4066138*262144+10000000+820235*tau≤4000000*t+7150963*n₀+3537954*n₁-3881740*n₃+148118*f+912788*r₄-72680*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight; omega
 ·unfold affineWeight; omega
 ·exact ⟨paid42 q hq 0 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap hineq,
   paid42 q hq 1 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap hineq,
   paid42 q hq 2 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap hineq⟩
private theorem reserved_room {u₀ u₁:I→K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q ≤
   5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only[priceBudget]
 omega
private theorem card_regular {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card≤2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem payment_6430_of_surplus {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5660000)
  (height:mixed q f.F≤42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤268800)
  (smallOnes:count f.k 1≤259412)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79201)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have many: ∀ z∈S,A6430≤(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430≤ B6407HybridP64.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H≤ auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=model_capture f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(selected46 f).card≤45000:=by
  rw[selected46_card]
  exact min_le_left _ _
 have qw':weightedSupportDegree Q' wY≤ priceWeight:=cleaned_weight wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree≤ priceSeed q:=
  (zcap' j a).trans (height_budget q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree≤ wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← d.message,← d.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[B6407HybridP64.eval_linePow,← d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (weightedSupportDegree Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(B6407HybridP64.A:ℤ))≤ priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   B6407BetaMarked.charge_identity d cap
  have forced:three f ⊆ Az z:=all_three_fits d
  have eq:(selected46 f).card≤(Az z ∩ selected46 f).card+45000:=by omega
  have hdef:=cleaned_deficit _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)≤(B6407HybridP64.A:ℤ):=by decide
  have hbase:(0:ℤ)≤2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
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
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (card_regular f) height)) _).trans (reserved_room f)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.TallPayer52
end
set_option linter.all false
section UnitBetaBase60
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L
private theorem determinant_node_bounds_local (k:ℕ) (a H ρ τ yₙ θ γ m p:ℤ)
  (an:0≤ a) (Hn: -1≤ H) (Hhigh:2≤ k→0≤ H) (τn:0≤τ)
  (yn:yₙ=(if 0<τ then 1 else 0)) (det:γ=a+2*ρ)
  (p_lower:m+betaContactConstant k≤2*p)
  (w_lower:5*m+betaWronskianConstant k≤2*θ)
  (tri:min (θ-m) p≤1+γ)
  (unique:a+3+yₙ+4*ρ-8*τ<a-4*m →
   a+3+yₙ+4*ρ-8*τ<1+H-2*m →
   betaContactConstant k≤ a+3+yₙ+4*ρ-8*τ):
  (1≤ k→0≤γ) ∧ -1≤γ∧(0≤ m→m≤2*γ+2-betaContactConstant k):=by
 have e:betaContactConstant k≤ betaWronskianConstant k:=by
  simp only[betaContactConstant,betaWronskianConstant]
  split_ifs<;>omega
 have nonneg_m (hm:0≤ m):m≤2*γ+2-betaContactConstant k:=by omega
 have neg_m (hm:m<0):betaContactConstant k≤ a+3+yₙ+4*ρ-8*τ:=by
  have cA:betaContactConstant k≤ a-4*m:=by
   unfold betaContactConstant
   split_ifs<;>omega
  have cB:betaContactConstant k≤1+H-2*m:=by
   unfold betaContactConstant
   split_ifs with hi pos
   ·have:=Hhigh hi;omega
   ·omega
   ·omega
  by_contra! low
  have:=unique (by omega) (by omega)
  omega
 refine ⟨?_, ?_,nonneg_m⟩
 ·intro hk
  by_cases hm:0≤ m
  ·have h:=nonneg_m hm
   unfold betaContactConstant at h
   split_ifs at h<;>omega
  ·have h:=neg_m (by omega)
   unfold betaContactConstant at h
   split_ifs at h<;>split_ifs at yn<;>omega
 ·by_cases hm:0≤ m
  ·have h:=nonneg_m hm
   unfold betaContactConstant at h
   split_ifs at h<;>omega
  ·have h:=neg_m (by omega)
   unfold betaContactConstant at h
   split_ifs at h<;>split_ifs at yn<;>omega
private theorem min_half_le {m c p θ γ:ℤ} (hp:m+c≤2*p) (ht:min (θ-m) p≤1+γ):
  min ((m+c+1)/2) (θ-m)≤1+γ:=by
 omega
theorem native_beta_node_orders_k3 {D:KerD45Data} {S:KerD45Syzygy D}
  {p q r:Fld[X]} (B:NativeFlatBetaData S p q r) (i:I) (small:D.k i≤4)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  ∃ liftY:Fld[X],liftY.derivative=0∧(X-C x)^8∣liftY-C (D.y i) ∧
   planeValue S+planeMap liftY≠0 ∧
   BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x)
    (ord x (planeMap (D.gj 1)/planeMap Ndom))
    (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x)
    (q.rootMultiplicity x) (ord x B.rootK) (-ord x (planeValue S+planeMap liftY)) ∧
   (D.k i=3→2≤ ord x (planeMap (D.gj 1)/planeMap Ndom)) ∧
   (D.k i=3→((D.gj 2).rootMultiplicity x:ℤ)=1 →
    0 ≤ -ord x (planeValue S+planeMap liftY) →
    -ord x (planeValue S+planeMap liftY)≤2*ord x B.rootK-5) ∧
   (20*(-ord x B.R)≤7*((D.gj 2).rootMultiplicity x:ℤ)+16*(B.d.rootMultiplicity x:ℤ)+20 ∧
   (3*(-ord x B.R)≤((D.gj 2).rootMultiplicity x:ℤ)+2 ∨
   20*(-ord x B.R)+3*ord x (planeMap (D.gj 1)/planeMap Ndom)≤
   7*((D.gj 2).rootMultiplicity x:ℤ)+16*(B.d.rootMultiplicity x:ℤ)+20)):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let M:=Ndom
 let k:=D.k i
 let δ:=S.p.comp (X^2)
 have nz (P:Fld[X]) (hn:P≠0):planeMap P≠0:=
  fun y=> hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
 have an:=D.g2_ne_zero
 have md:=locator_structure.1
 have lc:=locator_structure.2.1
 have mder:M.derivative≠0:=by rw[md];exact C_ne_zero.mpr lc
 have mn:M≠0:=fun y=> mder (by rw[y,derivative_zero])
 have mOrder:M.rootMultiplicity x=1:=by
  have h:=(rootMultiplicity_pos mn).mpr (locator_root i)
  have u:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x mder
  rw[md,rootMultiplicity_C] at u
  change 0<M.rootMultiplicity x at h
  clear * - u h;omega
 have ordM:ord x (planeMap M)=1:=by rw[ord_algebraMap,mOrder,Nat.cast_one]
 let v:=planeValue S
 obtain ⟨liftY,flat,jets,Ve,he,pne,rne⟩:=exists_flat_quartic_lift x (D.y i)
  (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r) v
  (nz _ an) (nz _ qn)
 let V:=v+planeMap liftY
 change V≠0 at Ve
 let U:=S.R+δ*liftY
 let h:=D.f1.eval liftY
 let P:=p+q*liftY
 let rr:=r+q*liftY^2
 have hf:h=a*liftY^4+b*liftY^2+c:=by
  unfold h
  rw[D.f1_eq_sum,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
  ring
 have hn:h≠0:=fun y=>
  he (by simpa only [hf,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
 have pn:P≠0:=fun y=>
  pne (by simpa only [P,map_add,map_mul,map_zero] using congrArg planeMap y)
 have rn:rr≠0:=fun y=>
  rne (by simpa only [rr,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
 have dn:δ≠0:=fun y=> S.hp ((comp_X_sq_eq_zero_iff _).mp y)
 have Vq:V=planeMap U/planeMap δ:=by
  have:=nz _ dn
  unfold V U v planeValue
  simp only[map_add,map_mul]
  change planeMap S.R/planeMap δ+planeMap liftY=_
  field_simp
 have un:U≠0:=fun y=> Ve (by rw[Vq,y,map_zero,zero_div])
 obtain ⟨cp,cr⟩:=native_mixed_wronskian_contacts S i small p q r liftY flat jets un p2 q2 r2 pn rn
 let m:= -ord x V
 let aa:=(a.rootMultiplicity x:ℤ)
 let H:=ord x (planeMap b/planeMap M)
 let ρ:=ord x B.R
 let τ:=(B.d.rootMultiplicity x:ℤ)
 let yₙ:=(B.source.rootMultiplicity x:ℤ)
 let θ:=(q.rootMultiplicity x:ℤ)
 let γ:=ord x B.rootK
 have Hform:H=(b.rootMultiplicity x:ℤ)-1:=by
  unfold H
  rw[ord_fraction x bn mn,mOrder,Nat.cast_one]
 have hC:=(le_rootMultiplicity_iff hn).mpr (native_horizontal_slope_contact_flat_lift i small liftY jets)
 have hB:=(le_rootMultiplicity_iff bn).mpr (native_middle_contact (D:=D) i)
 change 2*k-1≤ h.rootMultiplicity x at hC
 change 2*k-3≤ b.rootMultiplicity x at hB
 have Hhigh:2≤ k→0≤ H:=by rw[Hform];clear * - hB;omega
 have Hthree:k=3→2≤ H:=by rw[Hform];clear * - hB;omega
 have c0:betaContactConstant k≤(h.rootMultiplicity x:ℤ):=by
  unfold betaContactConstant
  clear * - hC;split_ifs<;>omega
 have rform:planeMap rr=planeMap q*V^2:=by
  simp only[rr,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[B.centre]
  dsimp only[v]
  ring
 have ordR:=congrArg (ord x) rform
 rw[ord_algebraMap,ord_mul _ (nz _ qn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap] at ordR
 have ordR':(rr.rootMultiplicity x:ℤ)=θ-2*m:=by
  rw[ordR]
  dsimp only[θ,m]
  ring
 have cp':min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4)) ≤
   2*(P.rootMultiplicity x:ℤ)-m:=by
  change min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4)) ≤
   2*(P.rootMultiplicity x:ℤ)+ord x V at cp
  dsimp only[m];clear * - cp;omega
 have cr':min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2))≤2*θ-5*m:=by
  change min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2)) ≤
   2*(rr.rootMultiplicity x:ℤ)+ord x V at cr
  rw[ordR'] at cr
  dsimp only[m] at cr ⊢
  clear * - cr;omega
 have pContact:m+betaContactConstant k≤2*(P.rootMultiplicity x:ℤ):=by
  unfold betaContactConstant
  clear * - cp' hC;split_ifs<;>omega
 have rContact:5*m+betaWronskianConstant k≤2*θ:=by
  unfold betaWronskianConstant
  clear * - cr' hC hB;split_ifs<;>omega
 have shiftDet:(planeMap P)^2+planeMap q*planeMap rr=(planeMap M)^2*B.rootK^2:=by
  simp only[P,rr,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination B.determinant +
   CharTwo.two_eq_zero (R:=E)*(planeMap q)^2*(planeMap liftY)^2
 have knLine:planeMap q*V+planeMap P=planeMap M*B.rootK:=by
  rw[rform] at shiftDet
  have eq:(planeMap q*V+planeMap P)^2=(planeMap M*B.rootK)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   linear_combination shiftDet
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z=> z.trans (CharTwo.neg_eq _))
 have tri:=(ord_triangle_of_add x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
  (mul_ne_zero (nz _ mn) B.rootK_ne) knLine).1
 rw[ord_mul _ (nz _ qn) Ve,ord_mul _ (nz _ mn) B.rootK_ne,ordM,
  ord_algebraMap,ord_algebraMap] at tri
 have tri':min (θ-m) (P.rootMultiplicity x:ℤ)≤1+γ:=by
  dsimp only[θ,m,γ]
  clear * - tri;omega
 have k3Pole:k=3→aa=1→0≤ m→m≤2*γ-5:=by
  intro hk ha hm
  have hC5:(5:ℤ)≤(h.rootMultiplicity x:ℤ):=by clear * - hk hC;omega
  have hB3:(3:ℤ)≤(b.rootMultiplicity x:ℤ):=by clear * - hk hB;omega
  have hp7:m+7≤2*(P.rootMultiplicity x:ℤ):=by clear * - cp' hC5 ha hk;omega
  have hr9:5*m+9≤2*θ:=by clear * - cr' hB3 hC5 hk;omega
  clear * - tri' hp7 hr9 hm;omega
 obtain ⟨gc,gc4,rootForm⟩:=B.rootK_form
 have gcne:gc≠0:=fun z=> lc (by rw[← gc4,z,zero_pow (by decide)])
 have gammaEq:γ=aa+2*ρ:=by
  unfold γ
  rw[rootForm,
   ord_mul _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne)),
   ord_pow _ (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne),
   ord_mul _ (nz _ (C_ne_zero.mpr gcne)) B.R_ne,
   ord_algebraMap,ord_algebraMap,rootMultiplicity_C]
  simp only[aa,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
 have srcEq:yₙ=(if 0<τ then 1 else 0):=by
  have cl:=beta_source_root_classification M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
   B.source_form B.source_derivative x
  by_cases hd:B.d.eval x=0
  ·have pos:=(rootMultiplicity_pos B.d_ne).mpr hd
   have vv:=((cl.1 hd).2.2 (locator_root i))
   have tpos:0<τ:=by
    change (0:ℤ)<(B.d.rootMultiplicity x:ℤ)
    exact_mod_cast pos
   have y₁:yₙ=1:=by change ((B.source.rootMultiplicity x):ℤ)=1;rw[vv,Nat.cast_one]
   rw[y₁,ite_eq_left tpos]
  ·have ev:B.source.eval x≠0:=by
    rw[B.source_form,eval_add,eval_mul,eval_pow,eval_pow,locator_root i,zero_mul,zero_add]
    exact pow_ne_zero 8 hd
   have t0:τ=0:=by
    change ((B.d.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero hd,Nat.cast_zero]
   have y₀:yₙ=0:=by
    change ((B.source.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero ev,Nat.cast_zero]
   rw[y₀,ite_eq_right (by clear * - t0;omega)]
 have srcNe:B.source≠0:=by
  intro z
  have d:=B.source_derivative
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.e_ne) d.symm
 let f₁:=rationalOdd (nativeBetaCoefficient D)/(planeMap B.e)^4
 have f₁n:f₁≠0:=div_ne_zero B.odd_ne (pow_ne_zero 4 (nz _ B.e_ne))
 have f₁ord:=congrArg (ord x) B.wronskian_form
 change ord x (planeMap q)=ord x (f₁*(planeMap B.d)^4) at f₁ord
 rw[ord_mul _ f₁n (pow_ne_zero 4 (nz _ B.d_ne)),ord_pow _ (nz _ B.d_ne),
  ord_algebraMap,ord_algebraMap] at f₁ord
 have fb:nativeBetaCoefficient D=planeMap a*(planeMap b/planeMap M):=by
  unfold nativeBetaCoefficient a b M
  rw[map_mul,mul_div_assoc]
 have ff:=congrArg (ord x) B.coefficient_form
 change ord x (planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D) =
  ord x (f₁^2*planeMap B.source) at ff
 rw[fb,ord_mul _ (nz _ (C_ne_zero.mpr lc)) (mul_ne_zero (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn))),
  ord_mul _ (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn)),ord_mul _ (pow_ne_zero 2 f₁n) (nz _ srcNe),
  ord_pow _ f₁n,ord_algebraMap,rootMultiplicity_C,ord_algebraMap,ord_algebraMap] at ff
 have orderSum:2*θ=aa+H-yₙ+8*τ:=by
  norm_num only [Nat.cast_ofNat] at f₁ord ff
  change θ=ord x f₁+4*τ at f₁ord
  change 0+(aa+H)=2*ord x f₁+yₙ at ff
  clear * - ff f₁ord;omega
 let A₁:=planeMap a*V^4
 let A₂:=planeMap b*V^2
 let A₃:=planeMap a*(planeMap M)^3*planeMap B.source*B.R^4/(planeMap B.d)^8
 have A₁n:A₁≠0:=mul_ne_zero (nz _ an) (pow_ne_zero 4 Ve)
 have A₂n:A₂≠0:=mul_ne_zero (nz _ bn) (pow_ne_zero 2 Ve)
 have A₃n:A₃≠0:=div_ne_zero
  (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
   (pow_ne_zero 4 B.R_ne))
  (pow_ne_zero 8 (nz _ B.d_ne))
 have sum:planeMap h=A₁+A₂+A₃:=by
  simp only[hf,map_add,map_mul,map_pow]
  rw[B.quartic_value]
  unfold A₁ A₂ A₃
  rw[show V^4=v^4+(planeMap liftY)^4 from add_pow_char_pow v (planeMap liftY) 2 2,
   show V^2=v^2+(planeMap liftY)^2 from add_pow_char v (planeMap liftY) 2]
  dsimp only[a,b,M,v]
  ring
 have aone:ord x A₁=aa-4*m:=by
  unfold A₁
  rw[ord_mul _ (nz _ an) (pow_ne_zero 4 Ve),ord_pow _ Ve,ord_algebraMap]
  dsimp only[aa,m]
  ring
 have atwo:ord x A₂=1+H-2*m:=by
  unfold A₂
  rw[ord_mul _ (nz _ bn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap,Hform]
  dsimp only[m]
  ring
 have athree:ord x A₃=aa+3+yₙ+4*ρ-8*τ:=by
  unfold A₃
  rw[ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn)))
    (nz _ srcNe)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (nz _ B.d_ne)),
   ord_mul _ (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
    (pow_ne_zero 4 B.R_ne),
   ord_mul _ (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe),
   ord_mul _ (nz _ an) (pow_ne_zero 3 (nz _ mn)),
   ord_pow _ (nz _ mn),ord_pow _ B.R_ne,ord_pow _ (nz _ B.d_ne),
   ordM,ord_algebraMap,ord_algebraMap,ord_algebraMap]
  dsimp only[aa,yₙ,ρ,τ]
  ring
 have low (u:ℤ) (low:betaUniqueMinimum u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)):
   ord x (planeMap h)=u:=by
  rw[← aone,← atwo,← athree] at low
  rcases low with ⟨rfl,e₁,e₂⟩ | ⟨rfl,e₁,e₂⟩ | ⟨rfl,e₁,e₂⟩
  ·rw[sum,ord_sum_three_unique_least x A₁n A₂n A₃n e₁ e₂]
  ·rw[sum,add_comm A₁ A₂,ord_sum_three_unique_least x A₂n A₁n A₃n e₁ e₂]
  ·rw[sum,show A₁+A₂+A₃=A₃+A₁+A₂ by ring,ord_sum_three_unique_least x A₃n A₁n A₂n e₁ e₂]
 have deriv (P:Fld[X]) (Pn:P≠0) (n:ℕ) (divides:(X-C x)^n*δ∣(P*U).derivative)
   (odd:(ord x (planeMap P*V)) % 2=1):(n:ℤ)≤ ord x (planeMap P*V)-1:=by
  have der:=rational_derivative_odd_order x (mul_ne_zero (nz _ Pn) Ve) odd
  have f:planeMap P*V=planeMap (P*U)/planeMap δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[f] at der ⊢
  have cb:=rational_derivative_contact_of_dvd x (P*U) δ dn (derivative_comp_square _) n divides
  exact cb.elim (fun z=> (der.1 z).elim) (fun le=> by rw[der.2] at le;exact le)
 obtain ⟨dc,db,da⟩:=native_derivative_contacts_of_flat_lift S i small liftY flat jets
 have unique (u:ℤ) (least:betaUniqueMinimum u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)):
   betaContactConstant k≤ u∧((u-m) % 2=1→(betaDerivativeConstant k:ℤ)≤ u-m-1):=by
  have mu:=low u least
  refine ⟨by rw[ord_algebraMap] at mu;clear * - mu c0;omega, ?_⟩
  intro odd
  have prod:=ord_mul x (nz _ hn) Ve
  rw[mu] at prod
  have prod':ord x (planeMap h*V)=u-m:=by
   rw[prod];dsimp only[m];ring
  have nle:betaDerivativeConstant k≤2*k:=by unfold betaDerivativeConstant;clear * - k;split_ifs<;>omega
  have cb:=deriv h hn (betaDerivativeConstant k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
   (by rw[prod'];exact odd)
  rw[prod'] at cb
  exact cb
 have aVOrder:ord x (planeMap a*V)=aa-m:=by
  rw[ord_mul x (nz _ an) Ve,ord_algebraMap];dsimp only[aa,m];ring
 have bVOrder:ord x (planeMap b*V)=1+H-m:=by
  rw[ord_mul x (nz _ bn) Ve,ord_algebraMap,Hform];dsimp only[m];ring
 have ap:aa-m<0→(aa-m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(aa-m) % 2=1:=by clear * - contra;omega
  have hh:=deriv a an (2*k-4) da (by rw[aVOrder];exact odd)
  rw[aVOrder] at hh;clear * - lt hh;omega
 have bp:1+H-m<0→(1+H-m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(1+H-m) % 2=1:=by clear * - contra;omega
  have hh:=deriv b bn (2*k-2) db (by rw[bVOrder];exact odd)
  rw[bVOrder] at hh;clear * - lt hh;omega
 have bh:2≤ k→(1+H-m) % 2=1→2≤ H-m:=by
  intro hi odd
  have hh:=deriv b bn (2*k-2) db (by rw[bVOrder];exact odd)
  rw[bVOrder] at hh;clear * - hi hh;omega
 have aaNon:0≤ aa:=Int.natCast_nonneg _
 have τNon:0≤τ:=Int.natCast_nonneg _
 have θNon:0≤θ:=Int.natCast_nonneg _
 have hlo: -1≤ H:=by rw[Hform];clear * - Hform;omega
 have bounds:=determinant_node_bounds_local k aa H ρ τ yₙ θ γ m (P.rootMultiplicity x)
  aaNon hlo Hhigh τNon srcEq gammaEq pContact rContact tri'
  (fun h₁ h₂=> (unique _ (Or.inr (Or.inr ⟨rfl,h₁,h₂⟩))).1)
 have signed:min ((m+betaContactConstant k+1)/2) (θ-m)≤1+γ:=
  min_half_le pContact tri'
 have source:planeMap B.source=planeMap M*(planeMap B.e)^8+(planeMap B.d)^8:=by
  simpa only [M,map_add,map_mul,map_pow] using congrArg planeMap B.source_form
 have full:planeMap h=planeMap a*V^4+planeMap b*V^2 +
   planeMap a*(planeMap M)^3*(planeMap M*(planeMap B.e)^8+(planeMap B.d)^8) *
    B.R^4/(planeMap B.d)^8:=by
  simpa only [A₁,A₂,A₃,source] using sum
 have co:betaContactConstant k≤ ord x (planeMap h):=by rw[ord_algebraMap];exact c0
 have poleBound (pole:ρ<0):20*(-ρ)≤7*aa+betaNodePoleAllowance k+16*τ ∧
    (3*(-ρ)≤aa+2 ∨ 20*(-ρ)+3*H≤7*aa+16*τ+20):=by
  have yo:0≤yₙ:=Int.natCast_nonneg _
  have wr:5*(-ord x V)+(betaWronskianConstant k-8*τ)≤ ord x (planeMap a)+ord x (planeMap b)-1:=by
   rw[ord_algebraMap,ord_algebraMap]
   change 5*m+(betaWronskianConstant k-8*τ)≤ aa+(b.rootMultiplicity x:ℤ)-1
   clear * - Hform rContact yo orderSum;omega
  have both:=beta_original_off_numerator_pole x (planeMap a) (planeMap b) (planeMap h) V
   (planeMap M) (planeMap B.d) (planeMap B.e) B.R (betaContactConstant k) (betaWronskianConstant k-8*τ)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.R_ne ordM co full wr
  rw[ord_algebraMap,ord_algebraMap] at both
  change 4*(-ρ)+betaContactConstant k-3≤ aa ∨
   20*(-ρ)≤7*aa-3*((b.rootMultiplicity x:ℤ)-1)+10-2*(betaWronskianConstant k-8*τ) at both
  rw[← Hform] at both
  unfold betaContactConstant betaWronskianConstant at both
  unfold betaNodePoleAllowance
  split_ifs at both ⊢ with high one
  ·have:=Hhigh high;clear * - this aaNon pole both τNon;omega
  ·clear * - hlo aaNon pole both τNon;omega
  ·clear * - hlo aaNon pole both τNon;omega
 have offRoot (order0:τ=0) (pole:ρ<0):20*(-ρ)≤7*aa+betaNodePoleAllowance k:=by
  simpa only[order0,mul_zero,add_zero] using (poleBound pole).1
 have allRoot:20*(-ρ)≤7*aa+16*τ+20:=by
  by_cases p:ρ<0
  ·have b:=(poleBound p).1
   have h:betaNodePoleAllowance k≤20:=by unfold betaNodePoleAllowance;split_ifs<;>decide
   clear * - h b;omega
  clear * - p aaNon τNon;omega
 exact ⟨liftY,flat,jets,Ve,
  ⟨aaNon,hlo,Hhigh,τNon,srcEq,θNon,orderSum,gammaEq,
   bounds.1,bounds.2.1,bounds.2.2,signed,rContact,ap,bp,bh,unique,offRoot⟩,
  Hthree,k3Pole,allRoot,by
   by_cases p:ρ<0
   ·exact (poleBound p).2
   left
   change 3*(-ρ)≤aa+2
   clear * - p aaNon
   omega⟩
theorem local_node_lower {k:ℕ} {a H ρ τ yₙ θ γ m:ℤ}
  (B:BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk:k≤3)
  (hk3_pos:k=3→a=1∧0<ρ)
  (hk3_H:k=3→2≤ H)
  (hk3_pole:k=3→a=1→0≤ m→m≤2*γ-5):
  0≤ betaNodeL k a ρ τ ∧
  (k=0→1≤ betaNodeL k a ρ τ) ∧
  (k=3→6≤ betaNodeL k a ρ τ) ∧
  (τ=0→a % 2=1→1≤ betaNodeL k a ρ τ):=by
 have ha:=B.leading_nonnegative
 have hH:=B.middle_lower
 have hτ:=B.numerator_order
 have hy:=B.source_order
 have hθ:=B.wronskian_order
 have hγ:=B.determinant_order
 have hw:=B.middle_wronskian_contact
 unfold betaNodeL betaD betaNodeIndicator
 by_cases hτ0:τ=0
 ·subst hτ0
  have hy0:yₙ=0:=by simpa using hy
  interval_cases k
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[betaNodePoleAllowance] at hp
    by_cases ha5:5≤ a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[betaNodePoleAllowance] at hp
    by_cases ha5:5≤ a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[betaNodePoleAllowance] at hp
    by_cases ha5:5≤ a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·obtain ⟨ha1,hρp⟩:=hk3_pos rfl
   omega
 ·have hτp:0<τ:=by omega
  have hy1:yₙ=1:=by rw[hy,ite_eq_left hτp]
  have halt:=B.third_term_alternative
  rw[hy1] at halt hθ
  interval_cases k
  ·norm_num[betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=B.plane_pole hm
     norm_num[betaContactConstant] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·norm_num[betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=B.plane_pole hm
     norm_num[betaContactConstant] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·have hH0:0≤ H:=B.middle_high (by omega)
   norm_num[betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=B.plane_pole hm
     norm_num[betaContactConstant] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·obtain ⟨ha1,hρp⟩:=hk3_pos rfl
   have hH2:2≤ H:=hk3_H rfl
   norm_num[betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=hk3_pole rfl ha1 hm
     omega
    ·omega
   ·omega
   ·omega
theorem local_exterior_lower {a H ρ τ yₙ θ γ m:ℤ}
  (B:BetaExteriorOrders a H ρ τ yₙ θ γ m)
  (hpole:τ=0→ρ<0→BetaExteriorPoleClass a H ρ yₙ):
  0≤ betaD a ρ τ ∧
  (τ=0→a % 2=1→1≤ betaD a ρ τ) ∧
  (0<τ→betaD a ρ τ=0→a % 2=1→ρ ≤ -2∧7≤ a∧(4∣τ→19≤ a)):=by
 have ha:=B.leading_nonnegative
 have hH:=B.middle_nonnegative
 have hτ:=B.numerator_nonnegative
 have hy:=B.source_order
 have hγ:=B.determinant_order
 have hθ:=B.wronskian_order
 have hm:=B.pole_nonnegative
 have hγ0:=B.determinant_regular
 have hp:=B.plane_pole
 have hw:=B.middle_wronskian_contact
 have halt:=B.minimum_alternative
 unfold betaD
 by_cases hτ0:τ=0
 ·subst hτ0
  refine ⟨?_, ?_,fun h=> by omega⟩
  ·by_cases hρ:ρ<0
   ·rcases hpole rfl hρ with h1 | ⟨_,h2⟩ | ⟨_,h3⟩<;>omega
   ·omega
  ·intro _ hodd
   by_cases hρ:ρ<0
   ·rcases hpole rfl hρ with h1 | ⟨_,h2⟩ | ⟨_,h3⟩<;>omega
   ·omega
 ·have hτp:0<τ:=by omega
  have hy0:yₙ=0:=B.source_unit_at_denominator_root hτp
  rw[hy0] at hθ halt
  have hD0:0≤8*a+20*ρ-8*τ:=by
   rcases halt with h1 | h2 | h3<;>omega
  refine ⟨hD0,fun h=> by omega, ?_⟩
  intro _ heq hodd
  have hcase1:2*τ-ρ≤ m:=by
   rcases halt with h1 | h2 | h3
   ·exact h1
   ·omega
   ·omega
  have hm_eq:m=2*a+4*ρ:=by omega
  have ha_ge:m+1≤ a:=by
   by_contra! hlt
   have hne:a≠m:=by omega
   have hpar:=B.leading_parity (by omega)
   omega
  have hρ_le:ρ ≤ -2:=by omega
  have ha7:7≤ a:=by omega
  refine ⟨hρ_le,ha7, ?_⟩
  rintro ⟨q,hq⟩
  by_cases hρ6:ρ ≤ -6
  ·omega
  ·interval_cases ρ<;>omega
abbrev betaWeight (D:KerD45Data):ℤ:=(D.W_F:ℤ)-5242874
private theorem signed_degree_links {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  let kd:=mkKerD45KData S p0 m21
  1048576+(betaFirstDegree data:ℚ)+4*data.e.natDegree =
   5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree ∧
  ((D.gj 2).natDegree:ℚ)+2*(spatialDegree data.R:ℚ) =
   S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree-2097152:=by
 have w:=native_beta_table4B_signed_degree_links data p0 m21 G.qNonzero G.pSquare G.qSquare G.rSquare
 dsimp only at w ⊢
 rw[natDegree_comp_X_sq,show 2*S.p.natDegree/2=S.p.natDegree by omega,← S.D1_natDegree] at w
 have qI:(q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree:=data.degree_wronskian
 have qQ:=congrArg (fun x:ℤ=> (x:ℚ)) qI
 have qL:(q.natDegree:ℚ)+2*S.D1.natDegree =
   5*(S.p.natDegree:ℚ)+(mkKerD45KData S p0 m21).K1.natDegree +
    (mkKerD45KData S p0 m21).Lam1.natDegree:=by exact_mod_cast w.1
 have rL:=congrArg (fun x:ℤ=> (x:ℚ)) w.2
 have rQ:=congrArg (fun x:ℤ=> (x:ℚ)) data.degree_rootK
 push_cast at qQ rL rQ
 exact ⟨by linarith only[qQ,qL],by linarith only[rQ,rL]⟩
theorem beta_scalar_U_bound {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  8*((D.gj 2).natDegree:ℤ)+20*spatialDegree data.R +
   (data.source.natDegree:ℤ)-8*(data.e.natDegree:ℤ)≤8*betaWeight D-24 ∧
  ((D.gj 2).natDegree:ℤ)≤ betaWeight D:=by
 let kd:=mkKerD45KData S p0 m21
 obtain ⟨hlink1,hlink2⟩:=signed_degree_links data G p0 m21
 have hcsInt:=data.degree_coefficient_source G.middle
 have hcsQ:((D.gj 2).natDegree:ℚ)+(D.gj 1).natDegree-2097152 =
   2*(betaFirstDegree data:ℚ)+data.source.natDegree:=by
  have:=congrArg (fun x:ℤ=> (x:ℚ)) hcsInt
  push_cast at this
  exact this
 have hg1Q:((D.gj 1).natDegree:ℚ)=2*(kd.K1.natDegree:ℚ)+kd.g2t.natDegree:=by
  exact_mod_cast kd.natDegree_g1_eq
 have hResY_eqQ:(D.ResY.natDegree:ℚ) =
   4*(S.D1.natDegree:ℚ)+8*(kd.Lam1.natDegree:ℚ) +
    10*(kd.M0s.natDegree:ℚ)+kd.g2t.natDegree:=by
  exact_mod_cast kd.natDegree_ResY_eq
 have h5:5*wY≤ D.W_F+1:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  norm_num[wY]
  omega
 have h20:20*wY≤8*D.W_F:=by
  norm_num[wY] at h5 ⊢
  omega
 have hResY_hiZ:(D.ResY.natDegree:ℤ)≤8*(D.W_F:ℤ)-20*(wY:ℤ)+4+((D.gj 2).natDegree:ℤ):=by
  have h:=(Nat.cast_le (α:=ℤ)).mpr D.natDegree_ResY_le_col1
  simp only[Nat.cast_add,Nat.cast_sub h20,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h
 have hResY_hiQ:(D.ResY.natDegree:ℚ)≤8*(D.W_F:ℚ)-20971500+4+((D.gj 2).natDegree:ℚ):=by
  have:=(Int.cast_le (R:=ℚ)).mpr hResY_hiZ
  push_cast [show wY=1048575 by rfl] at this
  exact this
 have hUQ:8*((D.gj 2).natDegree:ℚ)+20*(spatialDegree data.R:ℚ) +
   (data.source.natDegree:ℚ)-8*(data.e.natDegree:ℚ) ≤
   8*((D.W_F:ℚ)-5242874)-24:=by
  change 1048576+(betaFirstDegree data:ℚ)+4*data.e.natDegree =
   5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree at hlink1
  change ((D.gj 2).natDegree:ℚ)+2*(spatialDegree data.R:ℚ) =
   S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree-2097152 at hlink2
  linarith only[hlink1,hlink2,hcsQ,hg1Q,hResY_eqQ,hResY_hiQ]
 have hU:8*((D.gj 2).natDegree:ℤ)+20*spatialDegree data.R +
   (data.source.natDegree:ℤ)-8*(data.e.natDegree:ℤ)≤8*betaWeight D-24:=by
  unfold betaWeight
  exact_mod_cast hUQ
 have hα:((D.gj 2).natDegree:ℤ)≤ betaWeight D:=by
  have h:=D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤ D.W_F+1-5*1048575 at h
  unfold betaWeight
  have hlo:5242875≤ D.W_F+1:=D.hWF_lo
  omega
 exact ⟨hU,hα⟩
noncomputable def betaPlaceSet {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r):Finset L:=
 (Finset.univ:Finset I).map nativeDomainEmbedding ∪
 betaRoots data ∪
 ((D.gj 2).map jK).roots.toFinset ∪
 ((data.source.map jK).roots.toFinset ∪ (q.map jK).roots.toFinset) ∪
 (ratModel (extend jK data.R)).num.roots.toFinset ∪
 (ratModel (extend jK data.R)).denom.roots.toFinset
theorem betaPlaceSet_sums {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r):
  let s:=betaPlaceSet data
  (∑ x∈s,leadingOrder D x)=((D.gj 2).natDegree:ℤ) ∧
  (∑ x∈s,ROrder data x)=spatialDegree data.R ∧
  (∑ x∈s,tauOrder data x)=262144+(data.e.natDegree:ℤ) ∧
  (∑ x∈s,sourceOrder data x)=(data.source.natDegree:ℤ) ∧
  (∑ x∈s,leadingOrder D x % 2)=((denominator (D.gj 2)).natDegree:ℤ):=by
 intro s
 have hlead_sub:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
 have hbeta_sub:betaRoots data ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have hnum_sub:(ratModel (extend jK data.R)).num.roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inr hx)
 have hden_sub:(ratModel (extend jK data.R)).denom.roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inr hx
 have hsum_a:(∑ x∈s,leadingOrder D x)=((D.gj 2).natDegree:ℤ):=by
  have h:=sum_multiplicities_eq_degree ((D.gj 2).map jK) s hlead_sub
  rw[natDegree_map_eq_of_injective (jK).injective] at h
  simp only[leadingOrder,← Nat.cast_sum]
  exact_mod_cast h
 have hsum_r:(∑ x∈s,ROrder data x)=spatialDegree data.R:=by
  have h:=sum_ord_eq_intDegree (extend jK data.R) s hnum_sub hden_sub
  change (∑ x∈s,ROrder data x)=spatialDegree (extend jK data.R) at h
  rw[spatialDegree_extend jK _ data.R_ne] at h
  exact h
 have hsum_τ:(∑ x∈s,tauOrder data x)=262144+(data.e.natDegree:ℤ):=by
  have hsub: ∑ x∈betaRoots data,tauOrder data x = ∑ x∈s,tauOrder data x:=by
   apply Finset.sum_subset hbeta_sub
   intro x _ hnb
   have h0: ¬ 0<tauOrder data x:=fun hp=> hnb ((mem_betaRoots data x).mpr hp)
   have hnn:0≤ tauOrder data x:=by unfold tauOrder;exact Int.natCast_nonneg _
   omega
  rw[← hsub,tau_exact_degree data]
  exact_mod_cast data.degree_d
 have hsum_y:(∑ x∈s,sourceOrder data x)=(data.source.natDegree:ℤ):=by
  have inside: (data.source.map jK).roots.toFinset ⊆ s:=by
   intro x hx
   simp only[s,betaPlaceSet,Finset.mem_union]
   exact Or.inl (Or.inl (Or.inr (Or.inl hx)))
  have h:=sum_multiplicities_eq_degree (data.source.map jK) s inside
  rw[natDegree_map_eq_of_injective (jK).injective] at h
  simp only[sourceOrder,← Nat.cast_sum]
  exact_mod_cast h
 have hsum_o:(∑ x∈s,leadingOrder D x % 2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero s hlead_sub
  have hcast: ∀ x:L,leadingOrder D x % 2=(((((D.gj 2).map jK).rootMultiplicity x % 2:ℕ):ℤ)):=by
   intro x
   unfold leadingOrder
   exact (Int.natCast_emod _ 2).symm
  simp_rw[hcast]
  rw[← Nat.cast_sum,← h]
 exact ⟨hsum_a,hsum_r,hsum_τ,hsum_y,hsum_o⟩
theorem node_source_mapped {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (i:I):
  sourceOrder data (nativeDomainEmbedding i)=(data.source.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold sourceOrder
 rw[show nativeDomainEmbedding i=jK (BinaryIRSProfile.domain i) from rfl,
  ← eq_rootMultiplicity_map (jK).injective]
theorem derivative_excess_int {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data):
  8*(∑ x∈betaPlaceSet data,max 0 (tauOrder data x-(F.order:ℤ))) ≤
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have hbeta_sub:betaRoots data ⊆ betaPlaceSet data:=by
  intro x hx
  simp only[betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have hsum_eq:(∑ x∈betaPlaceSet data,max 0 (tauOrder data x-(F.order:ℤ))) =
   ∑ x∈betaRoots data,(tauOrder data x-(F.order:ℤ)):=by
  rw[← Finset.sum_subset hbeta_sub]
  ·apply Finset.sum_congr rfl
   intro x hx
   have hpos:0<tauOrder data x:=(mem_betaRoots data x).mp hx
   rcases F.order_divides x with ⟨q,hq⟩
   have hHpos:(0:ℤ)<F.order:=by exact_mod_cast F.order_pos
   have hq1:1≤ q:=by nlinarith
   have hge:(F.order:ℤ)≤ tauOrder data x:=by nlinarith
   exact max_eq_right (by omega)
  ·intro x _ hnb
   have h0: ¬ 0<tauOrder data x:=fun hp=> hnb ((mem_betaRoots data x).mpr hp)
   have hnn:0≤ tauOrder data x:=by unfold tauOrder;exact Int.natCast_nonneg _
   have hHpos:(0:ℤ)<F.order:=by exact_mod_cast F.order_pos
   exact max_eq_left (by omega)
 rw[hsum_eq]
 have hbud:=F.derivative_excess_budget
 have hHpos:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.order_pos
 have hHne:(F.order:ℚ)≠0:=ne_of_gt hHpos
 have h8H:(0:ℚ)<8*(F.order:ℚ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left hbud h8H.le
 have hlhs:8*(F.order:ℚ)*(∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1)) =
   8*(∑ x∈betaRoots data,((tauOrder data x:ℚ)-(F.order:ℚ))):=by
  rw[mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  field_simp[hHne]
 have hrhs:8*(F.order:ℚ) *
   ((data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ))) =
   8*(data.e.natDegree:ℚ)+(data.source.natDegree:ℚ):=by
  field_simp[hHne]
 rw[hlhs,hrhs] at hmul
 have hcast:(8*(∑ x∈betaRoots data,(tauOrder data x-(F.order:ℤ))):ℚ) ≤
   (8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):ℚ):=by
  push_cast
  exact hmul
 exact_mod_cast hcast
theorem middle_sum40 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (cap: ∀ i,D.k i≤3):
  (∑ x∈betaPlaceSet data,middleOrder D x)≤ betaWeight D-2:=by
 let s:=betaPlaceSet data
 have eq (x:L):2*(((q.map jK).rootMultiplicity x):ℤ) =
   leadingOrder D x+middleOrder D x-sourceOrder data x+8*tauOrder data x:=by
  rcases native_beta_geometric_rows data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    (fun i=> (cap i).trans (by decide)) x with
   ⟨i,hi,m,hm,row,shape⟩ | ⟨out,m,row,poles⟩
  ·exact row.wronskian_order
  ·exact row.wronskian_order
 have sum:=Finset.sum_congr (rfl:s=s) (fun x _=> eq x)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
  ← Finset.mul_sum,← Finset.mul_sum] at sum
 have deg:=sum_multiplicities_le_degree (q.map jK) s
 rw[natDegree_map_eq_of_injective (jK).injective] at deg
 have bound:(∑ x∈s,(((q.map jK).rootMultiplicity x):ℤ))≤ q.natDegree:=by exact_mod_cast deg
 have wr:(q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree:=data.degree_wronskian
 unfold betaFirstDegree at wr
 have cs:=data.degree_coefficient_source G.middle
 obtain ⟨hsa,_,hsτ,hsy,_⟩:=betaPlaceSet_sums data
 have e:=D.natDegree_gj_le 1
 change (D.gj 1).natDegree≤ D.W_F+1-3145725 at e
 have w0:5242874≤ D.W_F:=by have h:=D.hWF_lo;change 5242875≤ D.W_F+1 at h;omega
 unfold s at sum bound
 unfold betaWeight
 have hi:((D.gj 1).natDegree:ℤ)+2≤(D.W_F:ℤ)-5242874+2097152:=by omega
 linarith only[sum,bound,wr,cs,hsa,hsτ,hsy,hi]
theorem high_order42 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h: ¬ F.j≤2):
  (8:ℤ)∣(F.order:ℤ):=by
 have hh:8∣F.order:=by
  unfold NativeRootLevel.order
  exact pow_dvd_pow 2 (show 3≤ F.j by omega)
 exact_mod_cast hh
theorem tall_order43 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h: ¬ F.j≤2) (n:F.j≠3):
  (16:ℤ)∣(F.order:ℤ):=by
 have hh:16∣F.order:=by
  unfold NativeRootLevel.order
  exact pow_dvd_pow 2 (show 4≤ F.j by omega)
 exact_mod_cast hh
theorem tall_order44 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h: ¬ F.j≤2) (n:F.j≠3) (m:F.j≠4):
  (32:ℤ)∣(F.order:ℤ):=by
 have hh:32∣F.order:=by
  unfold NativeRootLevel.order
  exact pow_dvd_pow 2 (show 5≤ F.j by omega)
 exact_mod_cast hh
theorem locator_simple44 (i:I):
  Ndom≠0∧Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=locator_structure
 have dn:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:Ndom≠0:=fun z=> dn (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
  (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (locator_root i)
 exact ⟨nn,by omega⟩
theorem middle_mult44 {D:KerD45Data} (i:I) (bn:D.gj 1≠0)
  (hi:1≤ ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom)):
  2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
 obtain ⟨mn,ms⟩:=locator_simple44 i
 have nz (P:Fld[X]) (hn:P≠0):planeMap P≠0:=
  fun y=> hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
 rw[ord_div _ (nz _ bn) (nz _ mn),ord_algebraMap,ord_algebraMap,ms,Nat.cast_one] at hi
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end
end UnitBetaBase60

section UnitBetaExterior72
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
section Native
open B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative B6407ExteriorHasse
open B6407TerminalResultant B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "Lx" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] Lx)
theorem native_beta_exterior_strong72 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L)
  (outside:∀ i:BinaryIRSProfile.Index,jK (BinaryIRSProfile.domain i)≠x) :

  (3*(-ord x (extend jK data.R))≤(((D.gj 2).map jK).rootMultiplicity x:ℤ)+2 ∨
   20*(-ord x (extend jK data.R))+3*(((D.gj 1).map jK).rootMultiplicity x:ℤ)≤
    7*(((D.gj 2).map jK).rootMultiplicity x:ℤ)+16*((data.d.map jK).rootMultiplicity x:ℤ)+20):=by
 obtain ⟨liftY,_,actual,_,_⟩:=native_beta_exterior_orders_and_pole_bounds data bn qn p2 q2 r2 x outside
 by_cases base:3*(-ord x (extend jK data.R))≤(((D.gj 2).map jK).rootMultiplicity x:ℤ)+2
 ·exact Or.inl base
 let A:=(D.gj 2).map jK
 let B:=(D.gj 1).map jK
 let C0:=(D.gj 0).map jK
 let P:=p.map jK
 let Q:=q.map jK
 let R:=r.map jK
 let M:=Ndom.map jK
 let d:=data.d.map jK
 let e:=data.e.map jK
 let src:=data.source.map jK
 let v:=extend jK (planeValue S)
 let rho:=extend jK data.R
 have jn (u:L[X]) (hn:u≠0):J u≠0 :=
  fun z => hn ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have mne (u:K[X]) (hn:u≠0):u.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr hn
 have an:A≠0:=mne _ D.g2_ne_zero
 have bn':B≠0:=mne _ bn
 have qn':Q≠0:=mne _ qn
 have dn:d≠0:=mne _ data.d_ne
 have mu:M.eval x≠0:=map_locator_at x outside
 have mn:M≠0:=fun z => mu (by simp[z])
 have mord:ord x (J M)=0:=by rw[ord_algebraMap,rootMultiplicity_eq_zero mu,Nat.cast_zero]
 have rn:rho≠0:=(_root_.map_ne_zero (extend jK)).mpr data.R_ne

 let V:=v+J liftY
 let h:=A*liftY^4+B*liftY^2+C0
 have yBound:=actual.source_order.2
 have vn:V≠0:=by
  intro z
  have m:=actual.minimum_alternative
  change extend jK (planeValue S)+J liftY=0 at z
  rw[z,general_ord_zero x] at m
  clear * - m yBound base
  omega
 have srcEq:src=M*e^8+d^8:=by
  simpa only [src,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
   congrArg (Polynomial.map jK) data.source_form
 have lamN:jK (Ndom.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr locator_structure.2.1
 let third:=J A*(J M)^3*J src*rho^4/(J d)^8
 have cExpr:J C0=J A*v^4+J B*v^2+third:=by
  simpa only [C0,A,B,v,M,src,rho,d,third,map_add,map_mul,map_pow,map_div₀,extend_algebraMap] using
   congrArg (extend jK) data.quartic_value
 have cForm:J h=J A*V^4+J B*V^2+third:=by
  simp only[h,map_add,map_mul,map_pow,cExpr]
  rw[show V^4=v^4+(J liftY)^4 from add_pow_char_pow v (J liftY) 2 2,
   show V^2=v^2+(J liftY)^2 from add_pow_char v (J liftY) 2]
  ring
 have poles (pole:ord x rho<0) :
   3*(-ord x rho)≤(A.rootMultiplicity x:ℤ) ∨
   20*(-ord x rho)+3*(B.rootMultiplicity x:ℤ)-3*(src.rootMultiplicity x:ℤ)≤
      7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ):=by
  let lam:=J (C (jK (Ndom.coeff 1)))
  have lamNe:lam≠0:=jn _ (C_ne_zero.mpr lamN)
  have lamOrd:ord x lam=0:=by unfold lam; rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  have Md:rationalDerivative (J M)=lam:=by
   unfold M lam
   rw[rationalDerivative_algebraMap,derivative_map,locator_structure.1,Polynomial.map_C]
  have pwr:=actual.middle_wronskian_contact
  have qShape:=actual.wronskian_order
  have swr:5*(-ord x V)≤ ord x (J A)+ord x (J B)-(src.rootMultiplicity x:ℤ)+8*(d.rootMultiplicity x:ℤ):=by
   rw[ord_algebraMap,ord_algebraMap]
   unfold A B src
   unfold V v d
   clear * - pwr qShape
   omega
  have parity:(ord x (J A)+ord x (J B)-(src.rootMultiplicity x:ℤ))%2=0:=by
   rw[ord_algebraMap,ord_algebraMap]
   unfold A B src
   clear * - qShape
   omega
  have expanded:J h=J A*V^4+J B*V^2+J A*(J M)^3*(J M*(J e)^8+(J d)^8)*rho^4/(J d)^8:=by
   unfold third at cForm
   rw[srcEq] at cForm
   simpa only [map_add,map_mul,map_pow] using cForm
  have ordB:0≤ ord x (J B):=by rw[ord_algebraMap]; exact Int.natCast_nonneg _
  have ordh:0≤ ord x (J h):=by rw[ord_algebraMap]; exact Int.natCast_nonneg _
  have row:=beta_exterior_off_numerator_pole_strong x (J A) (J B) (J h) V (J M) (J d) (J e) rho lam
   (src.rootMultiplicity x) (d.rootMultiplicity x) (jn _ an) (jn _ bn') vn (jn _ mn) (jn _ dn) rn lamNe mord lamOrd Md ordB ordh
   pole expanded swr parity ⟨Int.natCast_nonneg _,by exact yBound⟩
  simpa only [BetaExteriorPoleBound,ord_algebraMap] using row

 have h₀:ord x rho<0:=by unfold rho;clear * - base;omega
 have h₁:=poles h₀
 unfold A B src d rho at h₁
 clear * - h₁ yBound base
 omega
end Native
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaExterior72
