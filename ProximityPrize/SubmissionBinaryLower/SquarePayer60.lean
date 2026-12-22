import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
theorem choose60 (f:Model u₀ u₁ q):
  ∃ S ⊆ eligible46 f,S.card=min 155000 (eligible46 f).card ∧
   min 155000 (tightOnes54 f).card≤(S ∩ tightOnes54 f).card:=by
 have h:tightOnes54 f⊆eligible46 f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 155000 (tightOnes54 f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card≤min 155000 (eligible46 f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def selected60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (choose60 f).choose
theorem selected60_sub:selected60 f ⊆ eligible46 f:=(choose60 f).choose_spec.1
theorem selected60_card:(selected60 f).card=min 155000 (eligible46 f).card:=
 (choose60 f).choose_spec.2.1
noncomputable def tightMarked60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected60 f ∩ tightOnes54 f
noncomputable def markedOnes60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected60 f ∩ shallowOnes f
noncomputable def markedTwos60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected60 f ∩ thinTwos46 f
noncomputable def wideMarked60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 markedOnes60 f \ tightMarked60 f
theorem tightSub60:tightMarked60 f ⊆ markedOnes60 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem wideCard60:(markedOnes60 f).card=(wideMarked60 f).card+(tightMarked60 f).card:=
 (Finset.card_sdiff_add_card_eq_card tightSub60).symm
theorem credit_union60:
  selected60 f=markedTwos60 f ∪ markedOnes60 f:=by
 rw[markedTwos60,markedOnes60,←Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr selected60_sub).symm
theorem credit_card60:
  (selected60 f).card=(markedTwos60 f).card+(markedOnes60 f).card:=by
 rw[credit_union60]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(mem_thinTwos46.mp (Finset.mem_inter.mp hi).2).1
 have one:=(mem_shallowOnes.mp (Finset.mem_inter.mp hj).2).1
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.SquarePayer60
open B6401Params (wY N)
open B6407IntFarkas (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407NativeLabelAssembly B6407HybridP64 P64LineOrder P64Caps.Weighted
open B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
private theorem sourcePrefix2071:
  affineMoments 1048575 2070 4906 2071 =
   ![2145556,2960867280,0,3104689927692360,4820807285224311990,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix4907:
  affineMoments 1048575 2070 4906 4907 =
   ![8017494,23445123702,0,24583963029402810,83878041660855994860,0,0,0]:=by
 apply extendPairReceipt 1048575 2070 4906 2071 1418 0 2070 0 2071 0 0 (by decide) _ _ sourcePrefix2071
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix6977:
  affineMoments 1048575 2070 4906 6977 =
   ![10159944,35435345817,1479362415,37156607227057590,
    154775632988260518405,9216198893710172865,8789262752055,1531510744065]:=by
 apply extendPairReceipt 1048575 2070 4906 4907 1035 1 2069 2 2069 2 (-2) (by decide) _ _ sourcePrefix4907
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source_moments:
  affineMoments 1048575 2070 4906 6977 =
   ![10159944,35435345817,1479362415,37156607227057590,
    154775632988260518405,9216198893710172865,8789262752055,1531510744065]:=
 sourcePrefix6977
private theorem cofactorPrefix2070:
  affineMoments 1048575 2069 4902 2070 =
   ![2143485,2956580310,0,3100194720268095,4811502205856083440,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix4902:
  affineMoments 1048575 2069 4902 4902 =
   ![8004309,23384483070,0,24520376795277519,83578915159773499440,0,0,0]:=by
 apply extendPairReceipt 1048575 2069 4902 2070 1416 0 2069 0 2070 0 0 (by decide) _ _ cofactorPrefix2070
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix4903:
  affineMoments 1048575 2069 4902 4903 =
   ![8006378,23394625308,0,24531011690349023,83631047415414012048,0,0,0]:=by
 rw[show 4903=4902+1 by decide,momentsNext,cofactorPrefix4902]
 decide +kernel
private theorem cofactorPrefix6971:
  affineMoments 1048575 2069 4902 6971 =
   ![10146758,35363985964,1477217896,37081781087916743,
    154350785250064818499,9195866247773843011,8769872007116,1528549880924]:=by
 apply extendPairReceipt 1048575 2069 4902 4903 1034 1 2069 2 2067 2 (-2) (by decide) _ _ cofactorPrefix4903
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix6972:
  affineMoments 1048575 2069 4902 6972 =
   ![10146759,35363992935,1477219965,37081788397530999,
    154350836205385797075,9195881371365738675,8769886430115,1528554161685]:=by
 rw[show 6972=6971+1 by decide,momentsNext,cofactorPrefix6971]
 decide +kernel
theorem cofactor_moments:
  affineMoments 1048575 2069 4902 6972 =
   ![10146759,35363992935,1477219965,37081788397530999,
    154350836205385797075,9195881371365738675,8769886430115,1528554161685]:=
 cofactorPrefix6972
open P64Caps.Weighted B6407IntFarkas
abbrev base:ℕ:=1571
abbrev slopeCap:ℕ:=2070
abbrev regularDepth:ℕ:=891
abbrev threeDepth:ℕ:=439
abbrev finiteDepth:ℕ:=206
abbrev ordinateCap:ℕ:=4906
abbrev priceDegree:ℕ:=13186
abbrev priceWeight:ℕ:=14273550861
abbrev priceGap:ℕ:=213934999
abbrev auxSeed (q:ℕ):=552750612*q
abbrev priceSeed (q:ℕ):=552837552*q
abbrev priceBudget (q:ℕ):=5646800000000000000*q
def priceWitness6430 (q:ℕ):CapWitness:=
 ⟨true,998,(if q=1 then 8229753460 else 6256867357),(if q=1 then 111 else 146),(if q=1 then 124 else 129),(if q=1 then 429402 else 429397),10213701059,(if q=1 then 8375461546 else 12563338608),0,0⟩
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
  (wf:WF≤5637500) (three:nFinite≤155000) (hv:nThree≤75650)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)):
  W≤ priceWeight:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three ⊢
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
 omega
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (full:nFinite≤ fitFinite+155000) (wf:1048574≤ WF)
  (gap:G<72501) (rootGap:G=(WF:ℤ)-1048574-charge)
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
open B6402HardFactor
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈selected60 f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈selected60 f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (selected60 f).card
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
 abstract_load (regular f) (selected60 f) (three f) Az (selected60 f) (all_three_fits d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k≤3)
  (eq:resultantOrder (1571+r+t+b) k slopeCap≤ l+2*r):
  (2*1571:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)≤ l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ selected60 f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) ≤
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈selected60 f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤ L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈selected60 f then finiteDepth else 0)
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
  (regular f).card*Fintype.card (B6402RegularSystem.Tests 2462 s 891 J (T+s*H)) +
  Fintype.card (ExceptionalRows49 (Site46 (wideMarked60 f).card (markedTwos60 f).card (tightMarked60 f).card) s (J+s) T H (fun _=> 206)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 (Site46 (wideMarked60 f).card (markedTwos60 f).card (tightMarked60 f).card) s (J+s) T H (fun _=> 206) auxDegree46)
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
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primary f i marks=2462∧missed f i marks=891:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ selected60 f:=by
  intro hi
  rcases Finset.mem_union.mp (selected60_sub hi) with ht | h₁
  ·exact h.2 (mem_thinTwos46.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (mem_shallowOnes.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem finite_site {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈selected60 f):missed f i marks=206:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (selected60_sub hit) with ht | h₁
  ·exact (mem_thinTwos46.mp ht).2.1
  ·exact (mem_shallowOnes.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem tests_const {R:Type} [Fintype R] (m:R→ℕ) (s J T:ℕ)
  (h: ∀ i,m i=2462):
  (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 891 J T)) =
   Fintype.card R*Fintype.card (B6402RegularSystem.Tests 2462 s 891 J T):=by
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
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (wideMarked60 f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (tightMarked60 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (markedTwos60 f)
 let e:Site46 (wideMarked60 f).card (markedTwos60 f).card (tightMarked60 f).card→I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (wideMarked60 f).card (markedTwos60 f).card (tightMarked60 f).card):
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
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 891 J (T+s*H))) +
    Fintype.card (ExceptionalRows49 (Site46 (wideMarked60 f).card (markedTwos60 f).card (tightMarked60 f).card) s (J+s) T H (fun _=> 206)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns49 (Site46 (wideMarked60 f).card (markedTwos60 f).card (tightMarked60 f).card) s (J+s) T H (fun _=> 206) auxDegree46):=by
  rw[tests_const _ s J _ (fun i=> (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i∧(891:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i∧891=missed f i marks)∨(∃ j,e j=i∧206=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(regular_site (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈selected60 f
  ·have hmiss:=(finite_site (marks:=marks) f i hf).symm
   rw[credit_union60] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈tightMarked60 f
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
  (fun _=> 891) (fun _=> 206) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (B6402RegularSystem.Tests 2462 s 891 J (T+s*H)) +
  Fintype.card (ExceptionalRows49 (Site46 (wideMarked60 f).card (markedTwos60 f).card (tightMarked60 f).card) s (J+s) T H (fun _=> 206)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 (Site46 (wideMarked60 f).card (markedTwos60 f).card (tightMarked60 f).card) s (J+s) T H (fun _=> 206) auxDegree46)
 (rhs:ℤ)-lhs
theorem surplus_iff_positive {u₀ u₁:I→K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < marginAtWith f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt marginAtWith
 simp only[sub_pos,Int.ofNat_lt,gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2070:ℤ)*(T+1)-q*localMoment m 2070 -
  ((rankKerD (m-k) 2069:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2069)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1571 2
 let a:=primaryCost q T H 1571 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1571 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2010 3-c)+nReg*(primaryCost q T H 2462 2-c) +
  nFin*(primaryCost q T H 1777 2-c)+nSh*(primaryCost q T H 1777 1-a)
theorem primary_grouped {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (markedTwos60 f).card (markedOnes60 f).card:=by
 let c:=primaryCost q T H 1571 2
 let a:=primaryCost q T H 1571 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1571 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2010 3-c else 0) +
    (if i∈regular f then primaryCost q T H 2462 2-c else 0) +
    (if i∈markedTwos60 f then primaryCost q T H 1777 2-c else 0) +
    (if i∈markedOnes60 f then primaryCost q T H 1777 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈markedTwos60 f
  ·obtain ⟨kd,ex,_⟩:=mem_thinTwos46.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ markedOnes60 f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (mem_shallowOnes.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,credit_union60,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈markedOnes60 f
  ·obtain ⟨kd,ex,_⟩:=mem_shallowOnes.mp (Finset.mem_inter.mp sh).2
   simp[primary,credit_union60,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,credit_union60,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H≤ T)
  (p:q*(2070+2*m)≤ T+1) (c:q*(2069+2*(m-k))≤ T-H+1):
  (Fintype.card (Seeds m 2070 q T):ℤ)-Fintype.card (Seeds (m-k) 2069 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=seeds_exact m 2070 q T p
 have b:=seeds_exact (m-k) 2069 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem primary_rows_exact {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2070 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2069 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (markedTwos60 f).card (markedOnes60 f).card:=by
 intro T
 have wide:30000*q≤ T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m≤12000):
   H≤ T∧q*(2070+2*m)≤ T+1∧q*(2069+2*(m-k))≤ T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2070 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2069 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks≤12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← primary_grouped (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem tail_col_sum:(∑ i∈Finset.range 206,((2070:ℤ)+2*i+1))=468856:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 206,((2070:ℤ)+2*i+1)*(3*(i:ℤ)+6976+5*i+1))=3667325712:=by
 decide +kernel
private theorem tail_debt3 (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2070 6976 T H (fun _=> 206)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2070 6976 T H (fun _=> 206) (fun _=> 3)) ≤
   n*(1406568*((T:ℤ)+1)+3667325712*H):=by
 have single:
   (∑ i:Fin 206,(((testBox49 2070 6976 T H i.val).card:ℤ)-(auxBox49 2070 6976 T H 3 i.val).card)) ≤
    1406568*((T:ℤ)+1)+3667325712*H:=by
  have hsum:(∑ i∈Finset.range 206,((2070:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6976+5*(i:ℤ)+1)*H)) =
    1406568*((T:ℤ)+1)+3667325712*H:=by
   have hsplit:(∑ i∈Finset.range 206,((2070:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6976+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 206,((2070:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 206,((2070:ℤ)+2*i+1)*(3*(i:ℤ)+6976+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3≤6976+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2070:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2070 6976 T H (fun _=> 206)):ℤ) =
   (n:ℤ)*(∑ i:Fin 206,((testBox49 2070 6976 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2070 6976 T H (fun _=> 206) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 206,((auxBox49 2070 6976 T H 3 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_spec_sum1:
  (∑ i∈Finset.range 206,((2070:ℤ)+2*i+1)*(1*(i:ℤ)+6976+5*i+1))=3568296362:=by
 decide +kernel
private theorem tail_debt1 (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2070 6976 T H (fun _=> 206)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2070 6976 T H (fun _=> 206) (fun _=> 1)) ≤
   n*(468856*((T:ℤ)+1)+3568296362*H):=by
 have single:
   (∑ i:Fin 206,(((testBox49 2070 6976 T H i.val).card:ℤ)-(auxBox49 2070 6976 T H 1 i.val).card)) ≤
    468856*((T:ℤ)+1)+3568296362*H:=by
  have hsum:(∑ i∈Finset.range 206,((2070:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6976+5*(i:ℤ)+1)*H)) =
    468856*((T:ℤ)+1)+3568296362*H:=by
   have hsplit:(∑ i∈Finset.range 206,((2070:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6976+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 206,((2070:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 206,((2070:ℤ)+2*i+1)*(1*(i:ℤ)+6976+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum1];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤6976+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2070:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2070 6976 T H (fun _=> 206)):ℤ) =
   (n:ℤ)*(∑ i:Fin 206,((testBox49 2070 6976 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2070 6976 T H (fun _=> 206) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 206,((auxBox49 2070 6976 T H 1 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Site46 n₁ n₂ n₄) 2070 6976 T H (fun _=> 206)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Site46 n₁ n₂ n₄) 2070 6976 T H (fun _=> 206) auxDegree46) ≤
   n₁*(1406568*((T:ℤ)+1)+3667325712*H) +
   n₂*(468856*((T:ℤ)+1)+3568296362*H) +
   n₄*(468856*((T:ℤ)+1)+3568296362*H):=by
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
 8381318205-1782*(n₀+n₁+E)-904*n₃+412*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=552750612*q
 (W+1)*((T+1)*10159944-q*35435345817-h*1479362415) -
  (T+1)*37156607227057590+q*154775632988260518405+h*9216198893710172865 -
  tau*((T+1)*1479362415-q*8789262752055-h*1531510744065)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=552750612*q
 (W-WF+2)*((T-H+1)*10146759-q*35363992935-h*1477219965) -
  (T-H+1)*37081788397530999+q*154350836205385797075+h*9195881371365738675 -
  tau*((T-H+1)*1477219965-q*8769886430115-h*1528554161685)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=552750612*q
 let c:=primaryCost q T H 1571 2
 let a:=primaryCost q T H 1571 1
 2097152*c+n₀*(primaryCost q T H 1571 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2010 3-c)+nReg*(primaryCost q T H 2462 2-c) +
  f*(primaryCost q T H 1777 1-a) +
  nReg*2622213*((T:ℤ)+2070*H+1)+f*(1406568*((T:ℤ)+1)+3667325712*H)-r₄*(937712*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(4906+2070)+2070*tau≤ affineWeight n₀ n₁ n₃ E f) ∧
 (1048575*(4906+2070-5)+2069*tau≤ affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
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
  (exceptionalCount f) (selected60 f).card (tightMarked60 f).card tau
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
  1048575*(4906+2070)+2070*tau≤ W∧1048575*(4902+2069)+2069*tau≤ W-WF∧WF≤ W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1∨q=2) (height:H≤42*q) (bound:h+5*q≤ H):
  q*(4906+2070)+h*2070≤ auxSeed q+1∧q*(4906+2070-5)+h*2069≤ auxSeed q-H+1∧H≤ auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem source_linear (q h W tau:ℕ):
  rectangleDimension 1048575 W 2070 q (auxSeed q) 4906 tau h 1=sourcePart q h W tau:=by
 rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[source_moments]
 norm_num[sourcePart,auxSeed]
private theorem cofactor_linear (q H h W WF tau:ℕ) (hWF:WF≤ W) (hH:H≤ auxSeed q):
  rectangleDimension 1048575 (W-WF) 2069 q (auxSeed q-H) 4902 tau h 2 =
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
  rankKerD 1569 2069=3193296790∧localMoment 1569 2069=6059843119375:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1:
  rankKerD 1570 2069=3197778355∧localMoment 1570 2069=6070236716410:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 1571 2069=3202263560∧localMoment 1571 2069=6080642651225:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 1571 2070=3203498366∧localMoment 1571 2070=6084491129925:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2:
  rankKerD 2460 2069=8737145010∧localMoment 2460 2069=21307073716315:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 2462 2070=8756347458∧localMoment 2462 2070=21368643973507:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS:
  rankKerD 2010 2070=5539038070∧localMoment 2010 2070=11977645025760:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC:
  rankKerD 2007 2069=5518490016∧localMoment 2007 2069=11920646045226:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localForcedS:
  rankKerD 1777 2070=4206882239∧localMoment 1777 2070=8505770872473:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localForcedC:
  rankKerD 1775 2069=4194793600∧localMoment 1775 2069=8474363379700:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localShallowC:
  rankKerD 1776 2069=4200046120∧localMoment 1776 2069=8487489755740:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem worst_extra45 (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q):
  let T:=auxSeed q
  primaryCost q T H 1777 2-primaryCost q T H 1571 2 +
   (468856*((T:ℤ)+1)+3568296362*H) ≤
  primaryCost q T H 1777 1-primaryCost q T H 1571 1 +
   (1406568*((T:ℤ)+1)+3667325712*H):=by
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
 let n₄:=(tightMarked60 f).card
 let nF:=(selected60 f).card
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
 have src:=(rectangle_bounds 1048575 wt 2070 q T 4906 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(rectangle_bounds 1048575 (wt-f.WF) 2069 q (T-H) 4902 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[source_linear] at src
 rw[cofactor_linear _ _ _ _ _ _ hW hT] at cof
 have p:=primary_rows_exact (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (wideMarked60 f).card (markedTwos60 f).card (tightMarked60 f).card T H hT
 have rr:(Fintype.card (B6402RegularSystem.Tests 2462 2070 891 4906 (T+2070*H)):ℤ)
   = 2622213*((T:ℤ)+2070*H+1):=by
  rw[B6402RegularSystem.card_tests 2462 2070 891 4906 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,Nat.cast_mul,Nat.cast_add]
 have zt:0≤ t:=by dsimp[t];omega
 have positive:=raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← total_linear (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (surplus_iff_positive f d).mpr
 unfold marginAtWith
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2070-1=2069 by decide,show 4906-4=4902 by decide,
  show 4906+2070=6976 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (worst_extra45 q H hq Hhi)
  (Int.natCast_nonneg (markedTwos60 f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[credit_card60,Nat.cast_add] at positive
 rw[rr]
 rw[wideCard60,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (tightMarked60 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def encodedCorner42 (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD localMoment in
theorem conservative_of_encodedCorner42 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau:0≤ tau)
  (hf:0≤ f) (hr:0≤ r₄) (hfail:encodedCorner42 q corner t n₀ n₁ n₃ E f r₄ tau≤0):
  -261531991962+1000000*t+1742842*n₀+858774*n₁-923045*n₃-211156*tau+38079*f+184500*r₄-24577*E≤0:=by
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
  (hh:3991800*262144+10000000+844624*tau≤4000000*t+6971368*n₀+3435096*n₁-3692180*n₃+152316*f+738000*r₄-98308*E):0<encodedCorner42 q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=conservative_of_encodedCorner42 q hq corner hn0 hn1 hn3 hE htau hf hr bad
 linarith only[hc,hh,htau,hf,hn3]
theorem affinePass_of_common (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0≤ t) (hthi:t≤394626)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau0:0≤ tau)
  (h01:t+2*(n₀+n₁)≤496600) (hEn3:E+n₃≤226950) (htau_le:tau≤ t)
  (hf:0≤ f) (hr:0≤ r₄) (mid47:1000*t+1360*(n₀+n₁)≤318550000+1051*n₃) (ev47:E+3*n₃ ≤226950)
  (hineq:3991800*262144+10000000+844624*tau≤4000000*t+6971368*n₀+3435096*n₁-3692180*n₃+152316*f+738000*r₄-98308*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight; omega
 ·unfold affineWeight; omega
 ·exact ⟨paid42 q hq 0 hn0 hn1 hn3 hE htau0 hf hr hineq,
   paid42 q hq 1 hn0 hn1 hn3 hE htau0 hf hr hineq,
   paid42 q hq 2 hn0 hn1 hn3 hE htau0 hf hr hineq⟩
private theorem reserved_room {u₀ u₁:I→K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q ≤
   5647000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only[priceBudget]
 omega
private theorem card_regular {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card≤2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem payment_6430_of_surplus {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5637500)
  (height:mixed q f.F≤42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤226950)
  (smallOnes:count f.k 1≤248300)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5647000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have many: ∀ z∈S,A6430≤(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430≤ B6407HybridP64.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H≤ auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=model_capture f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(selected60 f).card≤155000:=by
  rw[selected60_card]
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
  have eq:(selected60 f).card≤(Az z ∩ selected60 f).card+155000:=by omega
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
