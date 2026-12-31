import ProximityPrize.SubmissionBinaryLower.BPRowsOneFb879
import ProximityPrize.SubmissionBinaryLower.BPSplice78
import ProximityPrize.SubmissionBinaryLower.BPSplitDeep78
import ProximityPrize.SubmissionBinaryLower.BPRowsB378b
import ProximityPrize.SubmissionBinaryLower.BPRowsB378
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x4
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x5
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyZero76
import ProximityPrize.SubmissionBinaryLower.CrossPrelude76
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADf
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ
open udR
open ucF (cut)
open udH (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem uDcB:
  affineMoments 1048575 2258 4504 2259 =
   ![2552670,3842619240,0,4029272548273380,6824580378638037375,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDce:
  affineMoments 1048575 2258 4504 4505 =
   ![7625261,20995586268,0,22015439223971108,69880782939517903440,0,0,0]:=by
 apply udB 1048575 2258 4504 2259 1123 0 2258 0 2259 0 0 (by decide) _ _ uDcB
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDci:
  affineMoments 1048575 2258 4504 6763 =
   ![10174543,34397587375,1920034979,36068438697224086,144516916363653291130,11341423796603974778,10816038001997,2168200456581]:=by
 apply udB 1048575 2258 4504 4505 1129 1 2257 2 2257 2 (-2) (by decide) _ _ uDce
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2258 4504 6763 =
   ![10174543,34397587375,1920034979,36068438697224086,144516916363653291130,11341423796603974778,10816038001997,2168200456581]:=
 uDci
private theorem uBew:
  affineMoments 1048575 2257 4500 2258 =
   ![2550411,3837518418,0,4023923956395141,6812503258176973713,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBfQ:
  affineMoments 1048575 2257 4500 4500 =
   ![7611726,20937171706,0,21954187192430812,69612967602938819488,0,0,0]:=by
 apply udB 1048575 2257 4500 2258 1121 0 2257 0 2258 0 0 (by decide) _ _ uBew
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfR:
  affineMoments 1048575 2257 4500 4501 =
   ![7613983,20947328206,0,21964837041872416,69660891925426037488,0,0,0]:=by
 rw[show (4501:ℕ)=4500+1 by decide,momentsNext,uBfQ]
 decide +kernel
private theorem uBfY:
  affineMoments 1048575 2257 4500 6757 =
   ![10161007,34326419646,1917483440,35993814016148304,144108589979552758484,11317301669885224996,10793033321856,2164357841856]:=by
 apply udB 1048575 2257 4500 4501 1128 1 2257 2 2255 2 (-2) (by decide) _ _ uBfR
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfZ:
  affineMoments 1048575 2257 4500 6758 =
   ![10161008,34326426403,1917485697,35993821101367322,144108637854377663110,11317317661224548622,10793048572405,2164362935905]:=by
 rw[show (6758:ℕ)=6757+1 by decide,momentsNext,uBfY]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2257 4500 6758 =
   ![10161008,34326426403,1917485697,35993821101367322,144108637854377663110,11317317661224548622,10793048572405,2164362935905]:=
 uBfZ
open ucT.Weighted udo
abbrev base:ℕ:=1410
abbrev slopeCap:ℕ:=2258
abbrev regularDepth:ℕ:=1002
abbrev threeDepth:ℕ:=842
abbrev finiteDepth:ℕ:=120
abbrev ordinateCap:ℕ:=4504
abbrev priceDegree:ℕ:=13536
abbrev priceWeight:ℕ:=14782301197
abbrev priceGap:ℕ:=202729999
abbrev auxSeed (q:ℕ):=777648498*q
abbrev priceSeed (q:ℕ):=777743334*q
abbrev priceBudget (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,634,10874335750,87,184,427821,6509703894,(if q=1 then 17366771502 else 31487353322),0,0⟩
theorem uzE (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H≤42*q):
  auxSeed q+slopeCap*H≤ priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF≤5673535) (three:nFinite≤45000) (hv:nThree≤97615)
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
theorem ufv (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (full:nFinite≤ fitFinite+45000) (wf:1048574≤ WF)
  (gap:G<85001) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤ lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))≤ priceGap:=by
 have sp:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=by
  simp only[base,A6430,regularDepth,threeDepth,finiteDepth]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,threeDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
 omega
open uld (finiteOnes uAAl)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open udC ueF
open ucb ucF uby
open uda
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
open udH (udb)
open ueS ucV
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈uhD f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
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
theorem fit_load {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430≤ Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k≤3)
  (eq:resultantOrder (1410+r+t+b) k slopeCap≤ l+2*r):
  (2*1410:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)≤ l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ uhD f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) ≤
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈uhD f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤ L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈uhD f then finiteDepth else 0)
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
def ui7 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄→ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def SurplusAt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2412 s 1002 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120) ui7)
def NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card→J,(∀ r,reg r∈S)∧∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 ∧
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primary f i marks=2412∧missed f i marks=1002:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):missed f i marks=120:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R→ℕ) (s J T:ℕ)
  (h: ∀ i,m i=2412):
  (∑ i,Fintype.card (ubo.Tests (m i) s 1002 J T)) =
   Fintype.card R*Fintype.card (ubo.Tests 2412 s 1002 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 3 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=uABz f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1≤ s) (hH:H≤ T) (room:4≤ J+s)
  (height:mixed q f.F≤ H) (wf:wY-1≤ f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤(regular f).card*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ubm Q wY+2*regularDepth*(regular f).card≤ W f marks+s*(f.WF-(wY-1)) ∧
   (∀ i,resultantOrder (primary f i marks) (f.k i) s≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0)) ∧
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY→evalContact (ubu f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:Site46 (ukc f).card (uiB f).card (uh6 f).card→I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (ui7 i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=> exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=> cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=uACU f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=> exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (ubo.Tests (primary f (r j) marks) s 1002 J (T+s*H))) +
    Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120) ui7):=by
  rw[uzc _ s J _ (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i∧(1002:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i∧1002=missed f i marks)∨(∃ j,e j=i∧120=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uh6 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1002) (fun _=> 120) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=> (ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=> by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=> exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=> cases t with
    | inr c=> exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=> exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at loss
 exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩
noncomputable def uo2 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2412 s 1002 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I→K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2258:ℤ)*(T+1)-q*localMoment m 2258 -
  ((rankKerD (m-k) 2257:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2257)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1410 2
 let a:=primaryCost q T H 1410 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1410 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2252 3-c)+nReg*(primaryCost q T H 2412 2-c) +
  nFin*(primaryCost q T H 1530 2-c)+nSh*(primaryCost q T H 1530 1-a)
theorem uzF {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=primaryCost q T H 1410 2
 let a:=primaryCost q T H 1410 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1410 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2252 3-c else 0) +
    (if i∈regular f then primaryCost q T H 2412 2-c else 0) +
    (if i∈uiB f then primaryCost q T H 1530 2-c else 0) +
    (if i∈uno f then primaryCost q T H 1530 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈uno f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H≤ T)
  (p:q*(2258+2*m)≤ T+1) (c:q*(2257+2*(m-k))≤ T-H+1):
  (Fintype.card (Seeds m 2258 q T):ℤ)-Fintype.card (Seeds (m-k) 2257 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 2258 q T p
 have b:=udb (m-k) 2257 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2258 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2257 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q≤ T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m≤12000):
   H≤ T∧q*(2258+2*m)≤ T+1∧q*(2257+2*(m-k))≤ T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2258 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2257 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks≤12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1))=285360:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*(i:ℤ)+6762+5*i+1))=2068024880:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=> 120)):ℤ) -
   Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=> 120) (fun _=> 3)) ≤
   n*(856080*((T:ℤ)+1)+2068024880*H):=by
 have single:
   (∑ i:Fin 120,(((ugH 2258 6762 T H i.val).card:ℤ)-(ugN 2258 6762 T H 3 i.val).card)) ≤
    856080*((T:ℤ)+1)+2068024880*H:=by
  have hsum:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
    856080*((T:ℤ)+1)+2068024880*H:=by
   have hsplit:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*(i:ℤ)+6762+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3≤6762+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2258:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=> 120)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugH 2258 6762 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=> 120) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugN 2258 6762 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*(i:ℤ)+6762+5*i+1))=2033491080:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=> 120)):ℤ) -
   Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=> 120) (fun _=> 1)) ≤
   n*(285360*((T:ℤ)+1)+2033491080*H):=by
 have single:
   (∑ i:Fin 120,(((ugH 2258 6762 T H i.val).card:ℤ)-(ugN 2258 6762 T H 1 i.val).card)) ≤
    285360*((T:ℤ)+1)+2033491080*H:=by
  have hsum:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
    285360*((T:ℤ)+1)+2033491080*H:=by
   have hsplit:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*(i:ℤ)+6762+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤6762+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2258:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=> 120)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugH 2258 6762 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=> 120) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugN 2258 6762 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 2258 6762 T H (fun _=> 120)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 2258 6762 T H (fun _=> 120) ui7) ≤
   n₁*(856080*((T:ℤ)+1)+2068024880*H) +
   n₂*(285360*((T:ℤ)+1)+2033491080*H) +
   n₄*(285360*((T:ℤ)+1)+2033491080*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=> rhs;rw[Fintype.card_sigma]
 conv_lhs=> lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Site46,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[←add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 8366648207-2004*(n₀+n₁+E)-320*n₃+240*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=777648498*q
 (W+1)*((T+1)*10174543-q*34397587375-h*1920034979) -
  (T+1)*36068438697224086+q*144516916363653291130+h*11341423796603974778 -
  tau*((T+1)*1920034979-q*10816038001997-h*2168200456581)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=777648498*q
 (W-WF+2)*((T-H+1)*10161008-q*34326426403-h*1917485697) -
  (T-H+1)*35993821101367322+q*144108637854377663110+h*11317317661224548622 -
  tau*((T-H+1)*1917485697-q*10793048572405-h*2164362935905)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=777648498*q
 let c:=primaryCost q T H 1410 2
 let a:=primaryCost q T H 1410 1
 2097152*c+n₀*(primaryCost q T H 1410 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2252 3-c)+nReg*(primaryCost q T H 2412 2-c) +
  f*(primaryCost q T H 1530 1-a) +
  nReg*2945880*((T:ℤ)+2258*H+1)+f*(856080*((T:ℤ)+1)+2068024880*H)-r₄*(570720*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(4504+2258)+2258*tau≤ affineWeight n₀ n₁ n₃ E f) ∧
 (1048575*(4504+2258-5)+2257*tau≤ affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1∨q=2)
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
  (exceptionalCount f) (uhD f).card (uh6 f).card tau
private theorem uf1 (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1≤2*(base*A6430+(regularDepth*r+threeDepth*n₃)+finiteDepth*f):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth]
 omega
private theorem uzg (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(4504+2258)+2258*tau≤ W∧1048575*(4500+2257)+2257*tau≤ W-WF∧WF≤ W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1∨q=2) (height:H≤42*q) (bound:h+5*q≤ H):
  q*(4504+2258)+h*2258≤ auxSeed q+1∧q*(4504+2258-5)+h*2257≤ auxSeed q-H+1∧H≤ auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 2258 q (auxSeed q) 4504 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF≤ W) (hH:H≤ auxSeed q):
  rectangleDimension 1048575 (W-WF) 2257 q (auxSeed q-H) 4500 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card≤ count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1408 2257=2705009472∧localMoment 1408 2257=5119566692064:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1409 2257=2709182930∧localMoment 1409 2257=5129033268505:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 1410 2257=2713360055∧localMoment 1410 2257=5138511733360:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 1410 2258=2714354810∧localMoment 1410 2258=5141692296680:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 2410 2257=8892388651∧localMoment 2410 2257=22152670509500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 2412 2258=8911990203∧localMoment 2412 2258=22216442870532:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2252 2258=7634311528∧localMoment 2252 2258=18284179914877:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2249 2257=7608929250∧localMoment 2249 2257=18206034799875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 1530 2258=3242703930∧localMoment 1530 2258=6368683792290:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 1528 2257=3232287652∧localMoment 1528 2257=6342919449614:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 1529 2257=3236908290∧localMoment 1529 2257=6353875910415:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q):
  let T:=auxSeed q
  primaryCost q T H 1530 2-primaryCost q T H 1410 2 +
   (285360*((T:ℤ)+1)+2033491080*H) ≤
  primaryCost q T H 1530 1-primaryCost q T H 1410 1 +
   (856080*((T:ℤ)+1)+2068024880*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[auxSeed,primaryCost,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,localBaseS.1,localBaseS.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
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
 let n₄:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H≤42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(ufl 1048575 wt 2258 q T 4504 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2257 q (T-H) 4500 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.Tests 2412 2258 1002 4504 (T+2258*H)):ℤ)
   = 2945880*((T:ℤ)+2258*H+1):=by
  rw[ubo.card_tests 2412 2258 1002 4504 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,Nat.cast_mul,Nat.cast_add]
 have zt:0≤ t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2258-1=2257 by decide,show 4504-4=4500 by decide,
  show 4504+2258=6762 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[uASu,Nat.cast_add] at positive
 rw[rr]
 rw[uAX7,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def uos (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD localMoment in
theorem ux3 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau:0≤ tau)
  (hf:0≤ f) (hr:0≤ r₄) (tauCap:tau≤430661) (hfail:uos q corner t n₀ n₁ n₃ E f r₄ tau≤0):
  -1052772996934+4000000*t+6291243*n₀+3002490*n₁-3936928*n₃-1003588*tau+113583*f+449343*r₄-283376*E≤0:=by
 rcases hq with rfl | rfl<;>fin_cases corner <;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,
   usO.1,usO.2,usN.1,usN.2] at hfail <;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr,tauCap]
private theorem paid42 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E)
  (htau:0≤ tau) (hf:0≤ f) (hr:0≤ r₄)
  (tauCap:tau≤430661)
  (hh:4015973*262144+10000000+1003588*tau≤4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=ux3 q hq corner hn0 hn1 hn3 hE htau hf hr tauCap bad
 linarith only[hc,hh,htau,hf,hr,hE,hn0,hn1,hn3,tauCap]
theorem uxc (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0≤ t) (hthi:t≤430661)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau0:0≤ tau)
  (h01:t+2*(n₀+n₁)≤533485) (hEn3:E+n₃≤292845) (htau_le:tau≤ t)
  (hf:0≤ f) (hr:0≤ r₄) (hr_le:r₄≤ f)
  (mid47:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (ev47:E+3*n₃ ≤292845)
  (hineq:4015973*262144+10000000+1003588*tau≤4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight; omega
 ·unfold affineWeight; omega
 ·exact ⟨paid42 q hq 0 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq,
   paid42 q hq 1 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq,
   paid42 q hq 2 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq⟩
private theorem uzL {u₀ u₁:I→K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q ≤
   5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only[priceBudget]
 omega
private theorem uxt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card≤2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535)
  (height:mixed q f.F≤42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (smallOnes:count f.k 1≤262535)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have many: ∀ z∈S,A6430≤(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430≤ ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H≤ auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card≤45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY≤ priceWeight:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree≤ priceSeed q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree≤ wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[← d.message,← d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (ubm Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))≤ priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have eq:(uhD f).card≤(Az z ∩ uhD f).card+45000:=by omega
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)≤(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)≤2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=> van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=> S \ E',fun _=> priceBudget q,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADf

end
section
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn
open J60

inductive EarlyInvoice76 (t n₀ n₁ n₃ tau E F r₄:ℤ):Prop
 | one
   (paid:boostedPaid76 rateOne76 4001610 1000 t n₀ n₁ n₃ tau E F r₄)
   (flat:boostedPaid76 rateOneBoost76 4017610 1000 t n₀ n₁ n₃ tau E F r₄)
   (xo0:boostedPaid76 bxRone0 4200000 0 t n₀ n₁ n₃ tau E F r₄)
   (xo2:boostedPaid76 bxRone2 4200001 0 t n₀ n₁ n₃ tau E F r₄)
   (xo3:boostedPaid76 bxRone3 4199996 0 t n₀ n₁ n₃ tau E F r₄)
 | twoZero
   (flat:boostedPaid76 rateTwoJ0Flat76 4006410 1000 t n₀ n₁ n₃ tau E F r₄)
   (bz0:boostedPaid76 bpRzero0 4199997 0 t n₀ n₁ n₃ tau E F r₄)
   (bz1:boostedPaid76 bpRzero1 4200000 0 t n₀ n₁ n₃ tau E F r₄)
 | twoFirst
   (bj0:boostedPaid76 bpRj10 4200003 0 t n₀ n₁ n₃ tau E F r₄)
   (xj0:boostedPaid76 bxRj10 4199998 0 t n₀ n₁ n₃ tau E F r₄)
 | twoDeep
   (bd0:boostedPaid76 bpRdeep0 3999978 0 t n₀ n₁ n₃ tau E F r₄)
   (bd1:boostedPaid76 bpRdeep1 3999979 0 t n₀ n₁ n₃ tau E F r₄)
   (bd2:boostedPaid76 bpRdeep2 3999980 0 t n₀ n₁ n₃ tau E F r₄)
   (bd3:boostedPaid76 bpRdeep3 3999979 0 t n₀ n₁ n₃ tau E F r₄)
   (xd0:boostedPaid76 bxRdeep0 3999978 0 t n₀ n₁ n₃ tau E F r₄)

end ProximityPrize.SubmissionBinaryLower.ufn

namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ucZ ucV ucK ubY ubQ
open ucg ucb udR uby ucu J60
open udD (G_val)
open udj (three)
open scoped Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 6500
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem noFirst79 {t n₀ n₁ n₃ tau E F r₄:ℤ}
 (hn0:0≤n₀) (hn1:0≤n₁) (hE:0≤E) (hf:0≤F) (hr:0≤r₄)
 (hSh:1000*t+1278*(2*n₀+n₁)≤318431000+1210*n₃)
 (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*F+449342*r₄≤
     3936928*n₃+283376*E+1003588*tau+1052773226111)
 (bj0:boostedPaid76 bpRj10 4200003 0 t n₀ n₁ n₃ tau E F r₄)
 (xj0:boostedPaid76 bxRj10 4199998 0 t n₀ n₁ n₃ tau E F r₄):False:=by
 simp only[boostedPaid76,bpRj10,bxRj10] at bj0 xj0
 linarith only[hn0,hn1,hE,hf,hr,hSh,hNoDirect,bj0,xj0]

theorem payEarly76 {u₀ u₁:I→Fld} {q:ℕ} (hq:q=1∨q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5673535)
 (height:mixed q f.F≤42*q) (cap:∀ i,f.k i≤3)
 (ev38:exceptionalCount f+3*(three f).card≤292845)
 (ones:count f.k 1≤262535)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤533485)
 (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)≤318431000+1210*count f.k 3)
 (middle38:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤323375000+1145*count f.k 3)
 (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<335856001+1053*count f.k 3)
 (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset I)
 (native:∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap:∀ z∈S,G_val f.WF f.k (Az z)<85001)
 :
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:ℤ:=count f.k 0
 let n₁:ℤ:=count f.k 1
 let n₃:ℤ:=count f.k 3
 let E:ℤ:=exceptionalCount f
 let F:ℤ:=(uhD f).card
 let r₄:ℤ:=(uh6 f).card
 let tau:ℤ:=den.natDegree
 let gapMax:=t+4*n₀+2*n₁-2*n₃-235440
 (noPay:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999) →
 (geo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁) →
 (wideGeo:4*E+31*n₃+4194354≤17*t+26*n₀+16*n₁+tau) →
 (sites:2*E≤t+tau) →
 (markCount:F≤n₁+E) →
 (fourthCount:r₄≤n₁) →
 (tauLe:tau≤t) →
 (hUncap:F<45000) →
 (legacy:Rate.paid ulU 3997610 t n₀ n₁ n₃ tau E F r₄) →
 (invoice:EarlyInvoice76 t n₀ n₁ n₃ tau E F r₄) →
 (hiGap:30000<gapMax) →
 FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 intro t n₀ n₁ n₃ E F r₄ tau gapMax noPay geo wideGeo sites markCount fourthCount tauLe hUncap legacy invoice hiGap
 have hn0:0≤n₀:=Int.natCast_nonneg _
 have hn1:0≤n₁:=Int.natCast_nonneg _
 have hn3:0≤n₃:=Int.natCast_nonneg _
 have hE:0≤E:=Int.natCast_nonneg _
 have hf:0≤F:=Int.natCast_nonneg _
 have hr:0≤r₄:=Int.natCast_nonneg _
 have htau0:0≤tau:=Int.natCast_nonneg _
 have hr_le:r₄≤F:=Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)
 have hfhi:F≤45000:=le_of_lt hUncap
 have ht0:0≤t:=by clear * - wfLo;dsimp only[t];omega
 have hthi:t≤430661:=by clear * - wfHi;dsimp only[t];omega
 have h01:t+2*(n₀+n₁)≤533485:=by clear * - wfLo plane;dsimp only[t,n₀,n₁];omega
 have hSh:1000*t+1278*(2*n₀+n₁)≤318431000+1210*n₃:=by clear * - wfLo sh69;dsimp only[t,n₀,n₁,n₃];omega
 have mid47:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃:=by clear * - wfLo middle38;dsimp only[t,n₀,n₁,n₃];omega
 have hD:1000*t+1360*(n₀+n₁)≤335856000+1053*n₃:=by clear * - wfLo deriv;dsimp only[t,n₀,n₁,n₃];omega
 have ev47:E+3*n₃≤292845:=by
  have eq:(three f).card=count f.k 3:=rfl
  clear * - eq ev38
  dsimp only[E,n₃]
  omega
 by_cases direct:4015973*262144+10000000+1003588*tau+3936928*n₃+283376*E≤
     4000000*t+6291243*n₀+3002490*n₁+113582*F+449342*r₄
 ·have price:4015973*262144+10000000+1003588*tau≤4000000*t+6291243*n₀+3002490*n₁-
       3936928*n₃+113582*F+449342*r₄-283376*E:=by linarith only[direct]
  have pass:uADf.AffinePassFor f den.natDegree false:=
   uADf.uxc (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    ht0 hthi hn0 hn1 hn3 hE htau0 h01 (by clear * - ev47 hn3;omega)
    tauLe hf hr hr_le mid47 ev47 price
  exact uADf.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native gap (uADf.uzX hq f wfLo height cap den red pass)
 have hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*F+449342*r₄≤
     3936928*n₃+283376*E+1003588*tau+1052773226111:=by clear * - direct;omega
 have hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840≤
     4000000*t+6291243*n₀+3002490*n₁+56791*F+224671*r₄:=by
  simp only[Rate.paid,ulU] at legacy
  linarith only[legacy]
 have realGap (z:Fld) (hz:z∈S):G_val f.WF f.k (Az z)≤gapMax:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.A6430≤(Az z).card:=(by decide:ueX.A6430≤ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  -- The simpler gap bound follows by counting the fitted order-class sites.
  have split (i:I):
     2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
       (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
   have hi:=cap i
   interval_cases f.k i <;> decide
  have forced:=uADf.upI d
  have one (k:ℕ):((Az z).filter (fun i=> f.k i=k)).card≤count f.k k:=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have third:(Az z).filter (fun i=> f.k i=3)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   exact ⟨And.right,fun hi=>⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
  have charge:=uld.uz9 d cap
  rw[charge]
  simp_rw[split]
  rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
   third,show (three f).card=count f.k 3 from rfl]
  have manyZ:(1476580:ℤ)≤(Az z).card:=by exact_mod_cast many
  have h0:(((Az z).filter (fun i=> f.k i=0)).card:ℤ)≤count f.k 0:=by exact_mod_cast one 0
  have h1:(((Az z).filter (fun i=> f.k i=1)).card:ℤ)≤count f.k 1:=by exact_mod_cast one 1
  dsimp [gapMax,t,n₀,n₁,n₃]
  linarith only[manyZ,h0,h1]
 have markedGap (z:Fld) (hz:z∈S):
   G_val f.WF f.k (Az z)+2*((uhD f).card:ℤ)-2*((Az z ∩ uhD f).card:ℤ)≤gapMax+2*E:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.A6430≤(Az z).card:=(by decide:ueX.A6430≤ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  exact gapMarkedCap76 d cap many
 have creditAt {width depth limit eMax:ℤ} (hd:0≤depth) (hw:depth≤width)
     (hg:gapMax≤limit) (he:E≤eMax) (z:Fld) (hz:z∈S):
     width*G_val f.WF f.k (Az z)+2*depth*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤
       (width-depth)*limit+depth*(limit+2*eMax):=by
  have ag:= (realGap z hz).trans hg
  have jg:=markedGap z hz
  have joined:G_val f.WF f.k (Az z)+2*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤limit+2*eMax:=by
   linarith only[jg,hg,he]
  exact weightedGapCredit76 ag joined hd hw
 by_cases cell0:gapMax≤50000 ∧ E≤8000
 ·have pass:uADfEarlydirectrefund076.AffinePassFor f den.natDegree false:=by
   cases invoice with
   | one paid flat xo0 xo2 xo3=>
    have hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateOne76] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateOneBoost76] at flat
     linarith only[flat]
    exact uADfEarlydirectrefund076.paid_oneBoost76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear * - cell0 hiGap;dsimp only [gapMax] at *;omega) (by clear * - cell0 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hf hr (by clear * - cell0 hUncap;omega) hNoDirect hInvoice hTrade fourthCount hn3
   | twoZero flat bz0 bz1=>
    have hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateTwoJ0Flat76] at flat
     linarith only[flat]
    exact uADfEarlydirectrefund076.paid_twoZero76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear * - cell0 hiGap;dsimp only [gapMax] at *;omega) (by clear * - cell0 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hf hr htau0 (by clear * - cell0 hUncap;omega) hNoDirect hTrade fourthCount (by simp only[boostedPaid76,bpRzero0] at bz0; linarith only[bz0]) (by simp only[boostedPaid76,bpRzero1] at bz1; linarith only[bz1])
   | twoFirst bj0 xj0=>exact (noFirst79 hn0 hn1 hE hf hr hSh hNoDirect bj0 xj0).elim
   | twoDeep bd0 bd1 bd2 bd3 xd0=>
    exact uADfEarlydirectrefund076.paid_deepTrade76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay markCount (by clear * - cell0 hiGap;dsimp only [gapMax] at *;omega) (by clear * - cell0 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hf hr (by clear * - cell0 hUncap;omega) fourthCount (by simp only[boostedPaid76,bpRdeep0] at bd0; linarith only[bd0]) (by simp only[boostedPaid76,bpRdeep1] at bd1; linarith only[bd1]) (by simp only[boostedPaid76,bpRdeep2] at bd2; linarith only[bd2]) (by simp only[boostedPaid76,bpRdeep3] at bd3; linarith only[bd3]) (by simp only[boostedPaid76,bxRdeep0] at xd0; linarith only[xd0])
  have credit (z:Fld) (hz:z∈S):(3172:ℤ)*G_val f.WF f.k (Az z)+2*130*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤160680000:=
   creditAt (width:=3172) (depth:=130) (limit:=50000) (eMax:=8000) (by decide) (by decide) (by clear * - cell0;omega) (by clear * - cell0;omega) z hz
  exact uADfEarlydirectrefund076.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native (fun z hz => (credit z hz).trans (by decide)) (uADfEarlydirectrefund076.uzX hq f wfLo height cap den red pass)
 by_cases cell1:gapMax≤50000 ∧ 45000≤E
 ·have pass:uADfEarlydirectrefund376.AffinePassFor f den.natDegree false:=by
   cases invoice with
   | one paid flat xo0 xo2 xo3=>
    have hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateOne76] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateOneBoost76] at flat
     linarith only[flat]
    exact uADfEarlydirectrefund376.paid_oneBoost76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay sites geo hn0 hn1 hf hr (by clear * - cell1 hUncap;omega) hNoDirect hInvoice hTrade fourthCount hUncap hn3 hr_le htau0 (by simp only[boostedPaid76,bxRone0] at xo0; linarith only[xo0]) (by clear * - cell1; dsimp only [gapMax] at *; omega)
   | twoZero flat bz0 bz1=>
    have hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateTwoJ0Flat76] at flat
     linarith only[flat]
    exact uADfEarlydirectrefund376.paid_twoZero76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le noPay geo (by clear * - cell1 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hf (by clear * - cell1 hUncap;omega) hNoDirect hTrade fourthCount (by simp only[boostedPaid76,bpRzero0] at bz0; linarith only[bz0]) (by simp only[boostedPaid76,bpRzero1] at bz1; linarith only[bz1])
   | twoFirst bj0 xj0=>exact (noFirst79 hn0 hn1 hE hf hr hSh hNoDirect bj0 xj0).elim
   | twoDeep bd0 bd1 bd2 bd3 xd0=>
    exact uADfEarlydirectrefund376.paid_deepTrade76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay geo hn0 hn1 hn3 hf (by clear * - cell1 hUncap;omega) hNoDirect fourthCount (by simp only[boostedPaid76,bpRdeep0] at bd0; linarith only[bd0]) (by simp only[boostedPaid76,bpRdeep1] at bd1; linarith only[bd1]) (by simp only[boostedPaid76,bpRdeep2] at bd2; linarith only[bd2]) (by simp only[boostedPaid76,bpRdeep3] at bd3; linarith only[bd3])
  have credit (z:Fld) (hz:z∈S):(3104:ℤ)*G_val f.WF f.k (Az z)+2*83*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤162670000:=
   by have ag:=(realGap z hz).trans (show gapMax≤50000 by clear * - cell1;omega)
      have hm:((uhD f).card:ℤ)-(Az z∩uhD f).card≤45000:=
       (sub_le_self _ (Int.natCast_nonneg _)).trans hfhi
      linarith only[ag,hm]
  exact uADfEarlydirectrefund376.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native (fun z hz => (credit z hz).trans (by decide)) (uADfEarlydirectrefund376.uzX hq f wfLo height cap den red pass)
 by_cases cell2:gapMax≤50000 ∧ 8000≤E ∧ E≤45000
 ·have pass:uADfEarlynewdirectrefund076.AffinePassFor f den.natDegree false:=by
   cases invoice with
   | one paid flat xo0 xo2 xo3=>
    have hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateOne76] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateOneBoost76] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund076.paid_oneBoost76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay geo (by clear * - cell2 hiGap;dsimp only [gapMax] at *;omega) (by clear * - cell2 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hf hr (by clear * - cell2 hUncap;omega) hNoDirect hInvoice hTrade fourthCount hUncap hn3 hr_le (by simp only[boostedPaid76,bxRone0] at xo0; linarith only[xo0])
   | twoZero flat bz0 bz1=>
    have hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateTwoJ0Flat76] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund076.paid_j0Boost76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le noPay geo (by clear * - cell2 hiGap;dsimp only [gapMax] at *;omega) (by clear * - cell2 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 (by clear * - cell2 hUncap;omega) hNoDirect hTrade fourthCount (by simp only[boostedPaid76,bpRzero0] at bz0; linarith only[bz0]) (by simp only[boostedPaid76,bpRzero1] at bz1; linarith only[bz1]) hf
   | twoFirst bj0 xj0=>exact (noFirst79 hn0 hn1 hE hf hr hSh hNoDirect bj0 xj0).elim
   | twoDeep bd0 bd1 bd2 bd3 xd0=>
    exact uADfEarlynewdirectrefund076.paid_deepY76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le geo hn0 hn3 hf hr (by clear * - cell2 hUncap;omega) hNoDirect (by simp only[boostedPaid76,bpRdeep0] at bd0; linarith only[bd0]) (by simp only[boostedPaid76,bpRdeep1] at bd1; linarith only[bd1]) (by simp only[boostedPaid76,bpRdeep2] at bd2; linarith only[bd2]) (by simp only[boostedPaid76,bpRdeep3] at bd3; linarith only[bd3]) hn1 hthi (by simp only[boostedPaid76,bxRdeep0] at xd0; linarith only[xd0])
  have credit (z:Fld) (hz:z∈S):(3044:ℤ)*G_val f.WF f.k (Az z)+2*79*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤159310000:=
   creditAt (width:=3044) (depth:=79) (limit:=50000) (eMax:=45000) (by decide) (by decide) (by clear * - cell2;omega) (by clear * - cell2;omega) z hz
  exact uADfEarlynewdirectrefund076.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native (fun z hz => (credit z hz).trans (by decide)) (uADfEarlynewdirectrefund076.uzX hq f wfLo height cap den red pass)
 by_cases cell4lo:50000≤gapMax ∧ gapMax≤66000 ∧ E≤45000
 ·cases invoice with
  | one paid flat xo0 xo2 xo3=>
   have pass:uADfEarlynewdirectrefund276lo.AffinePassFor f den.natDegree false:=by
    have hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateOneBoost76] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund276lo.paid_oneBoost76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear * - cell4lo hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hf hr (by clear * - cell4lo hUncap;omega) hNoDirect hTrade fourthCount (by clear * - cell4lo;dsimp only [gapMax] at *;omega) hE hn3 htau0 (by simp only[boostedPaid76,bxRone0] at xo0; linarith only[xo0]) (by simp only[boostedPaid76,bxRone2] at xo2; linarith only[xo2]) (by simp only[boostedPaid76,bxRone3] at xo3; linarith only[xo3])
   have credit (z:Fld) (hz:z∈S):(2912:ℤ)*G_val f.WF f.k (Az z)+2*89*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤200202000:=
    creditAt (width:=2912) (depth:=89) (limit:=66000) (eMax:=45000) (by decide) (by decide) (by clear * - cell4lo;omega) (by clear * - cell4lo;omega) z hz
   exact uADfEarlynewdirectrefund276lo.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz => (credit z hz).trans (by decide)) (uADfEarlynewdirectrefund276lo.uzX hq f wfLo height cap den red pass)
  | twoZero flat bz0 bz1=>
   have hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
    simp only[boostedPaid76,rateTwoJ0Flat76] at flat
    linarith only[flat]
   have pass79:=uADfFourstrongdenrefund776.paidJ0Both79 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay (by clear * - cell4lo hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 (by clear * - cell4lo hUncap;omega) hNoDirect hTrade (by simp only[boostedPaid76,bpRzero0] at bz0; linarith only[bz0]) (by simp only[boostedPaid76,bpRzero1] at bz1; linarith only[bz1]) hr
   have credit (z:Fld) (hz:z∈S):(2740:ℤ)*G_val f.WF f.k (Az z)+2*107*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤237716860+1:=
    (creditAt (width:=2740) (depth:=107) (limit:=82130) (eMax:=45000) (by decide) (by decide)
     (by clear * - cell4lo;omega) (by clear * - cell4lo;omega) z hz).trans (by decide)
   exact uADfFourstrongdenrefund776.uzB (marks:=false) hq f wfLo wfHi height den red cap ev38 ones
    S P Az native credit (uADfFourstrongdenrefund776.uzX (marks:=false) hq f wfLo height cap den red pass79)
  | twoFirst bj0 xj0=>exact (noFirst79 hn0 hn1 hE hf hr hSh hNoDirect bj0 xj0).elim
  | twoDeep bd0 bd1 bd2 bd3 xd0=>
   have pass79:=uADfFourstrongdenrefund376.paidDeepBoth79 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le (by clear * - cell4lo hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hr hNoDirect (by simp only[boostedPaid76,bpRdeep1] at bd1; linarith only[bd1]) (by simp only[boostedPaid76,bxRdeep0] at xd0; linarith only[xd0])
   have budget79:2740*gapMax+266*E≤204775924:=uADfFourstrongdenrefund376.deepBudgetBoth79 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau)
    hr_le hn0 hn3 hE hr hNoDirect (by simp only[boostedPaid76,bpRdeep1] at bd1; linarith only[bd1]) (by simp only[boostedPaid76,bxRdeep0] at xd0; linarith only[xd0])
   have credit (z:Fld) (hz:z∈S):(2740:ℤ)*G_val f.WF f.k (Az z)+2*133*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤204775923+1:=by
    linarith only[realGap z hz,markedGap z hz,budget79]
   exact uADfFourstrongdenrefund376.uzB (marks:=false) hq f wfLo wfHi height den red cap ev38 ones
    S P Az native credit (uADfFourstrongdenrefund376.uzX (marks:=false) hq f wfLo height cap den red pass79)
 by_cases cell4hi:66000≤gapMax ∧ gapMax≤82130 ∧ E≤45000
 ·cases invoice with
  | one paid flat xo0 xo2 xo3=>
   have pass:uADfEarlynewdirectrefund276hi.AffinePassFor f den.natDegree false:=by
    have hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateOneBoost76] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund276hi.paid_oneBoost76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear * - cell4hi hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hf hr (by clear * - cell4hi hUncap;omega) hNoDirect hTrade fourthCount (by clear * - cell4hi;dsimp only [gapMax] at *;omega) hE hn3 hr_le (by simp only[boostedPaid76,bxRone2] at xo2; linarith only[xo2]) (by simp only[boostedPaid76,bxRone3] at xo3; linarith only[xo3])
   have credit (z:Fld) (hz:z∈S):(2827:ℤ)*G_val f.WF f.k (Az z)+2*78*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤239201510:=
    creditAt (width:=2827) (depth:=78) (limit:=82130) (eMax:=45000) (by decide) (by decide) (by clear * - cell4hi;omega) (by clear * - cell4hi;omega) z hz
   exact uADfEarlynewdirectrefund276hi.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz => (credit z hz).trans (by decide)) (uADfEarlynewdirectrefund276hi.uzX hq f wfLo height cap den red pass)
  | twoZero flat bz0 bz1=>
   have hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
    simp only[boostedPaid76,rateTwoJ0Flat76] at flat
    linarith only[flat]
   have pass79:=uADfFourstrongdenrefund776.paidJ0Both79 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay (by clear * - cell4hi hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 (by clear * - cell4hi hUncap;omega) hNoDirect hTrade (by simp only[boostedPaid76,bpRzero0] at bz0; linarith only[bz0]) (by simp only[boostedPaid76,bpRzero1] at bz1; linarith only[bz1]) hr
   have credit (z:Fld) (hz:z∈S):(2740:ℤ)*G_val f.WF f.k (Az z)+2*107*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤237716860+1:=
    (creditAt (width:=2740) (depth:=107) (limit:=82130) (eMax:=45000) (by decide) (by decide)
     (by clear * - cell4hi;omega) (by clear * - cell4hi;omega) z hz).trans (by decide)
   exact uADfFourstrongdenrefund776.uzB (marks:=false) hq f wfLo wfHi height den red cap ev38 ones
    S P Az native credit (uADfFourstrongdenrefund776.uzX (marks:=false) hq f wfLo height cap den red pass79)
  | twoFirst bj0 xj0=>exact (noFirst79 hn0 hn1 hE hf hr hSh hNoDirect bj0 xj0).elim
  | twoDeep bd0 bd1 bd2 bd3 xd0=>
   have pass79:=uADfFourstrongdenrefund376.paidDeepBoth79 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le (by clear * - cell4hi hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hr hNoDirect (by simp only[boostedPaid76,bpRdeep1] at bd1; linarith only[bd1]) (by simp only[boostedPaid76,bxRdeep0] at xd0; linarith only[xd0])
   have budget79:2740*gapMax+266*E≤204775924:=uADfFourstrongdenrefund376.deepBudgetBoth79 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau)
    hr_le hn0 hn3 hE hr hNoDirect (by simp only[boostedPaid76,bpRdeep1] at bd1; linarith only[bd1]) (by simp only[boostedPaid76,bxRdeep0] at xd0; linarith only[xd0])
   have credit (z:Fld) (hz:z∈S):(2740:ℤ)*G_val f.WF f.k (Az z)+2*133*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤204775923+1:=by
    linarith only[realGap z hz,markedGap z hz,budget79]
   exact uADfFourstrongdenrefund376.uzB (marks:=false) hq f wfLo wfHi height den red cap ev38 ones
    S P Az native credit (uADfFourstrongdenrefund376.uzX (marks:=false) hq f wfLo height cap den red pass79)
 by_cases cell5:50000≤gapMax ∧ gapMax≤82130 ∧ 45000≤E
 ·have pass:uADfEarlynewdirectrefund376.AffinePassFor f den.natDegree false:=by
   cases invoice with
   | one paid flat xo0 xo2 xo3=>
    have hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateOneBoost76] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund376.paid_oneBoost76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear * - cell5 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hf hr (by clear * - cell5 hUncap;omega) hNoDirect hTrade fourthCount hn3 htau0 (by simp only[boostedPaid76,bxRone0] at xo0; linarith only[xo0])
   | twoZero flat bz0 bz1=>
    have hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateTwoJ0Flat76] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund376.paid_j0Boost76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le noPay sites (by clear * - cell5 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hr (by clear * - cell5 hUncap;omega) hNoDirect hTrade fourthCount geo hUncap hf htau0 (by simp only[boostedPaid76,bpRzero0] at bz0; linarith only[bz0]) (by simp only[boostedPaid76,bpRzero1] at bz1; linarith only[bz1])
   | twoFirst bj0 xj0=>exact (noFirst79 hn0 hn1 hE hf hr hSh hNoDirect bj0 xj0).elim
   | twoDeep bd0 bd1 bd2 bd3 xd0=>
    exact uADfEarlynewdirectrefund376.paid_deepY76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     (by clear * - cell5 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hf hr (by clear * - cell5 hUncap;omega) hNoDirect (by simp only[boostedPaid76,bpRdeep1] at bd1; linarith only[bd1]) hUncap htau0 (by simp only[boostedPaid76,bpRdeep0] at bd0; linarith only[bd0])
  have credit (z:Fld) (hz:z∈S):(2972:ℤ)*G_val f.WF f.k (Az z)+2*81*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤251380360:=
   by have ag:=(realGap z hz).trans (show gapMax≤82130 by clear * - cell5;omega)
      have hm:((uhD f).card:ℤ)-(Az z∩uhD f).card≤45000:=
       (sub_le_self _ (Int.natCast_nonneg _)).trans hfhi
      linarith only[ag,hm]
  exact uADfEarlynewdirectrefund376.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native (fun z hz => (credit z hz).trans (by decide)) (uADfEarlynewdirectrefund376.uzX hq f wfLo height cap den red pass)
 by_cases cell6:82130≤gapMax
 ·have pass:uADfEarlynewdirecthigh476.AffinePassFor f den.natDegree false:=by
   cases invoice with
   | one paid flat xo0 xo2 xo3=>
    have hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateOneBoost76] at flat
     linarith only[flat]
    exact uADfEarlynewdirecthigh476.paid_oneBoost76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear * - cell6 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hf hr hNoDirect hTrade geo hn1 htau0 (by simp only[boostedPaid76,bxRone3] at xo3; linarith only[xo3])
   | twoZero flat bz0 bz1=>
    have hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[boostedPaid76,rateTwoJ0Flat76] at flat
     linarith only[flat]
    exact uADfEarlynewdirecthigh476.paid_j0Boost76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear * - cell6 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hf hr hNoDirect hTrade geo hn1 htau0 (by simp only[boostedPaid76,bpRzero0] at bz0; linarith only[bz0]) (by simp only[boostedPaid76,bpRzero1] at bz1; linarith only[bz1])
   | twoFirst bj0 xj0=>exact (noFirst79 hn0 hn1 hE hf hr hSh hNoDirect bj0 xj0).elim
   | twoDeep bd0 bd1 bd2 bd3 xd0=>
    exact uADfEarlynewdirecthigh476.paid_deepY76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     (by clear * - cell6 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hf hr hNoDirect (by simp only[boostedPaid76,bpRdeep2] at bd2; linarith only[bd2]) htau0 hthi (by simp only[boostedPaid76,bpRdeep0] at bd0; linarith only[bd0]) (by simp only[boostedPaid76,bpRdeep1] at bd1; linarith only[bd1]) (by simp only[boostedPaid76,bpRdeep3] at bd3; linarith only[bd3])
  exact uADfEarlynewdirecthigh476.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native gap (uADfEarlynewdirecthigh476.uzX hq f wfLo height cap den red pass)
 exfalso
 clear * - hiGap cell0 cell1 cell2 cell4lo cell4hi cell5 cell6
 omega

end ProximityPrize.SubmissionBinaryLower.ufn
end
section ProofsBetaClose62
section UnitBetaResult60
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes ubQ.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r} {g:Fld}
section
open ucb ucg udD udj ucZ ucV ucK ucu
local notation "K" => BinaryIRSProfile.Field
inductive EarlyRates76 (order:ℕ) (W n0 n1 v den E i m:ℤ):Prop
 | one (ord:order=0) (paid:boostedPaid76 rateOne76 4001610 1000 W n0 n1 v den E i m) (boosted:boostedPaid76 rateOneBoost76 4017610 1000 W n0 n1 v den E i m) (xo0:boostedPaid76 bxRone0 4200000 0 W n0 n1 v den E i m) (xo2:boostedPaid76 bxRone2 4200001 0 W n0 n1 v den E i m) (xo3:boostedPaid76 bxRone3 4199996 0 W n0 n1 v den E i m)
 | twoZero (ord:order=1) (flat:boostedPaid76 rateTwoJ0Flat76 4006410 1000 W n0 n1 v den E i m) (bz0:boostedPaid76 bpRzero0 4199997 0 W n0 n1 v den E i m) (bz1:boostedPaid76 bpRzero1 4200000 0 W n0 n1 v den E i m)
 | twoFirst (ord:order=1) (bj0:boostedPaid76 bpRj10 4200003 0 W n0 n1 v den E i m) (xj0:boostedPaid76 bxRj10 4199998 0 W n0 n1 v den E i m)
 | twoDeep (ord:order=1) (bd0:boostedPaid76 bpRdeep0 3999978 0 W n0 n1 v den E i m) (bd1:boostedPaid76 bpRdeep1 3999979 0 W n0 n1 v den E i m) (bd2:boostedPaid76 bpRdeep2 3999980 0 W n0 n1 v den E i m) (bd3:boostedPaid76 bpRdeep3 3999979 0 W n0 n1 v den E i m) (xd0:boostedPaid76 bxRdeep0 3999978 0 W n0 n1 v den E i m)

theorem earlyRates76 (F:NativeRootLevel data) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (early:F.j≤1):
 EarlyRates76 F.j (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨g,c,_⟩:=data.rootK_form
 obtain ⟨T⟩:=tower (alpha data) (temp data g)
 obtain ⟨A,R,H,Y₀,S₀,U,C,B,bnd,uc,_,invoice⟩:=nativeCharge76 F T c G M p0 m21
 have lev:level F T=5:=by simp only[level,ite_eq_right (by omega:¬2≤F.j)]
 by_cases one:F.j=0
 ·have ord:(F.order:ℤ)=1:=by rw[NativeRootLevel.order,one];rfl
  apply EarlyRates76.one one
  ·apply uBYhEnvelope76 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact uBYh76 trivial s dv pol.1 info
  ·apply uBYhBoostEnvelope76 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact uBYhBoost76 trivial s dv pol.1 info
  ·apply bxEone0 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bxCone0 trivial s dv pol.1 info
  ·apply bxEone2 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bxCone2 trivial s dv pol.1 info
  ·apply bxEone3 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bxCone3 trivial s dv pol.1 info
 have two:F.j=1:=by omega
 have ord:(F.order:ℤ)=2:=by rw[NativeRootLevel.order,two];rfl
 rcases (show T.j=0∨T.j=1∨2≤T.j by omega) with z|o|large
 ·apply EarlyRates76.twoZero two
  ·apply uBYXFlatEnvelope76 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact uBYXFlat76 z s dv pol.1 info
  ·apply bpEzero0 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bpCzero0 z s dv pol.1 info
  ·apply bpEzero1 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bpCzero1 z s dv pol.1 info
 ·apply EarlyRates76.twoFirst two
  ·apply bpEj10 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bpCj10 o s dv pol.1 info
  ·apply bxEj10 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bxCj10 o s dv pol.1 info
 ·apply EarlyRates76.twoDeep two
  ·apply bpEdeep0 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bpCdeep0 large s dv pol.1 info
  ·apply bpEdeep1 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bpCdeep1 large s dv pol.1 info
  ·apply bpEdeep2 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bpCdeep2 large s dv pol.1 info
  ·apply bpEdeep3 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bpCdeep3 large s dv pol.1 info
  ·apply bxEdeep0 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact bxCdeep0 large s dv pol.1 info


theorem uCha (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (five:F.j=5) (three:level F D₁=3):
 Rate.paid uka 4121358 (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 have bnd:Bounds (betaWeight D) (D.gj 2).natDegree (spatialDegree data.R)
  (∑ x∈s,middleOrder D x) (∑ x∈s,sourceOrder data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ))) (∑ x∈s,amount F D₁ x):=
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uAtE F,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩
 have levelEq:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
 let b:=mix15
 let w:=uka
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))≤
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i)+2001417*sourceOrder data (uh4 i):=
  node15 (atNode F D₁ c G M i) (M.cap i) levelEq (F.u45 _) three (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=uAVe data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[uAVl,uAi3,uAGs,uAi2 D G.middle]
   exact h)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,raw72⟩:=uAim data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
   rw[uAeI D G.middle x hout]
   exact raw72
  exact uCdT (outside F D₁ c G x hout) levelEq (F.u45 x) three pole
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have hyMark:(∑ i:I,2001417*sourceOrder data (uh4 i))=
   2001417*∑ i:I,sourceOrder data (uh4 i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+
     2001417*(∑ i:I,sourceOrder data (uh4 i)):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 have sr:=source_residue_bound F
 rw[show F.order=32 from by unfold NativeRootLevel.order;rw[five];rfl] at sr
 have srcGap:8*(data.e.natDegree:ℤ)+128≤data.source.natDegree:=by exact_mod_cast sr
 exact cost15 bnd (uCRS F five) srcGap all
end
section
section
def other (D:ubN):Prop:=
 285458*1000000≤1000000*betaWeight D+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)
private theorem uBO2 (F:NativeRootLevel data) (h:6≤F.j):(64:ℤ)∣(F.order:ℤ):=by
 have hh:64∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 h
 exact_mod_cast hh
theorem choose (F:NativeRootLevel data) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (no:¬other D):
 Geo76 (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card ∧
 ((F.j≤2 ∧ ((Rate.paid ulU 3997610
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card ∧
    (F.j=2 → FourRates76 (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card) ∧
    (F.j≤1 → EarlyRates76 F.j (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card)) ∨
   paid74
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card)) ∨
 (¬F.j≤2 ∧ (Rate.paid tall 4101478
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card ∨
   Rate.paid uka 4121358
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card))):=by
 obtain ⟨g,c,_⟩:=data.rootK_form
 obtain ⟨T⟩:=tower (alpha data) (temp data g)
 let A₁:ℤ:=(D.gj 2).natDegree
 obtain ⟨R₁,H₁,Y₁,s₁,U₁,C₁,B₁,b₁,sourceGap,strong⟩:=uBTL F T c G M p0 m21
 have invoice₁:∀ (p:Mix) (r:Rate),uik p r F.order (level F T)→
    r.total (p.eval (8*A₁+20*R₁-8*(262144+U₁)) H₁ A₁ Y₁ (262144+U₁) C₁ B₁) D.n0 D.n1 D.n3
     (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=
   fun p r h=>strong p r (fun x dv _ _ _=>h x dv)
 refine ⟨invoiceGeo76 b₁ (exceptionalLeadExact76 data G p0 m21) strong,?_⟩
 by_cases sm:F.j≤1
 ·left
  have h:(F.order:ℤ)=1∨(F.order:ℤ)=2:=by
   unfold NativeRootLevel.order
   interval_cases F.j<;>decide
  refine ⟨by omega,?_⟩
  left
  refine ⟨?_,(fun h=>by omega),earlyRates76 F G M p0 m21⟩
  exact uChU b₁ (fun p r g=>strong p r (fun x dv pole i _=>g x dv pole.1 i)) h (by simp only[level,ite_eq_right (by omega:¬2≤F.j)])
 have cap:level F T≤4:=by rw[level,ite_eq_left (by omega:2≤F.j)];exact T.cap
 by_cases four:F.j=2
 ·left
  have h:(F.order:ℤ)=4:=by rw[NativeRootLevel.order,four];rfl
  refine ⟨by omega,?_⟩
  have invoice9:∀ (p:Mix) (r:Rate),uik9 p r F.order (level F T)→
    r.total (p.eval (8*A₁+20*R₁-8*(262144+U₁)) H₁ A₁ Y₁ (262144+U₁) C₁ B₁) D.n0 D.n1 D.n3
     (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=
    fun p r h=>strong p r (fun x dv _ early _=>h x dv (by simpa [level,four] using early))
  by_cases active:level F T≤2
  ·right
   rcases b₁.alt with h0|h1
   ·by_cases ll:level F T=0
    ·exact pay9a b₁ invoice9 h ll h0
    exact pay9b b₁ invoice9 h (by omega) h0
   by_cases ll:level F T=0
   ·exact pay10 b₁ invoice9 h ll h1
   exact pay10b b₁ invoice9 h (by omega) h1
  left
  refine ⟨?_,(fun _=>fourRates76 F T c G M p0 m21 h (by omega)),(fun h=>by omega)⟩
  rcases b₁.alt with h0|h1
  ·exact pay0 b₁ invoice₁ h (by omega) h0
  exact pay1 b₁ invoice₁ h (by omega) h1
 have notSmall:¬F.j≤2:=by omega
 right
 refine ⟨notSmall,?_⟩
 obtain ⟨A,R,H,Y₀,s,U,C₀,B,b,invoice⟩:=aggregate F T c G M p0 m21
 have div8:(8:ℤ)∣(F.order:ℤ):=by
  have dd:8∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 (by omega:3≤F.j)
  exact_mod_cast dd
 by_cases z:level F T=0
 ·left;exact uCiF b invoice div8 z
 by_cases one:level F T=1
 ·left;exact uCiG b invoice div8 one
 by_cases two:level F T=2
 ·left;exact uCiH b invoice (if j3:F.j=3 then Or.inl (by rw[NativeRootLevel.order,j3];rfl) else Or.inr (by have dd:16∣F.order:=(by unfold NativeRootLevel.order;exact pow_dvd_pow 2 (by omega:4≤F.j));exact_mod_cast dd)) two
 by_cases eight:F.j=3
 ·have h:(F.order:ℤ)=8:=by rw[NativeRootLevel.order,eight];rfl
  left;exact uChr b invoice h (by omega)
 by_cases lev:F.j=4
 ·have h:(F.order:ℤ)=16:=by rw[NativeRootLevel.order,lev];rfl
  left;exact uChp b invoice h (by omega)
 by_cases u:level F T=3
 ·by_cases five:F.j=5
  ·right;exact uCha F T c G M p0 m21 five u
  have div64:=uBO2 F (by omega)
  have hp:(0:ℤ)<F.order:=by unfold NativeRootLevel.order;positivity
  have large:64≤(F.order:ℤ):=by obtain ⟨m,e⟩:=div64;omega
  right
  exact uCiI b₁ (by omega) (fun p r h=>strong p r (fun x dv pole _ slope=>h x dv pole slope)) div64 u
 have fourL:level F T=4:=by omega
 by_cases five:F.j=5
 ·have h:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
  right;exact uChq b₁ (fun p r h=>strong p r (fun x dv pole _ _=>h x dv pole)) h fourL (by rw[h] at sourceGap;exact sourceGap)
 have div64:=uBO2 F (by omega)
 have hp:(0:ℤ)<F.order:=by unfold NativeRootLevel.order; positivity
 have h5:¬(5:ℤ)∣(F.order:ℤ):=by
  unfold NativeRootLevel.order
  intro h
  have hn:5∣2^F.j:=Int.ofNat_dvd.mp h
  have bad:=Nat.Prime.dvd_of_dvd_pow (by decide:Nat.Prime 5) hn
  omega
 right
 exact sourcePaid78 F T c G M p0 m21 div64 hp h5 (by omega) fourL
end
end
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaResult60

section UnitBetaClose62
section
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ucV ucZ ucK ubY ubQ
open ucb udR uby
open udD (G_val)
open udj (three)
open ucg (count ueQ)
open ucu (exceptionalCount)
open BetaKernel.NativeTypes
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uDGv {u₀ u₁:I→Fld} {q:ℕ}
  (f:Model u₀ u₁ q) (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
  (den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=by
 have part:=ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
 have w:=part.2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 omega
/-  We only request the credit on the sites that use a high multiplicity of Q.
The degree budget then fits inside the fixed cap selected before specialization. -/
private theorem uAhy {D:ubN} {p Q r:Fld[X]}
  (G:PlaceInputs D p Q r) (T:Finset I) (wf:D.W_F≤5634299+T.card)
  (ht:∀ i∈T,1≤Q.rootMultiplicity (BinaryIRSProfile.domain i))
  (J:Finset I) (sep:Disjoint J T) (b:ℕ)
  (many:∀ i∈J,b≤Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card*b≤1440000:=by
 have limits:=uj9 Q ((J∪T).map BinaryIRSProfile.domain)
 rw[Finset.sum_map,Finset.sum_union sep] at limits
 have low:=Finset.sum_le_sum (s:=J) (fun i hi=>many i hi)
 have high:=Finset.sum_le_sum (s:=T) (fun i hi=>ht i hi)
 rw[Finset.sum_const,nsmul_eq_mul] at low high
 have points:=le_trans (Nat.add_le_add low high) limits
 simp only[Nat.cast_id,mul_one] at points
 have qdeg:2*Q.natDegree≤(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw[← natDegree_pow,G.qSquare]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.uh3 2
 have f1:=D.uh3 1
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at f2
 change (D.gj 1).natDegree≤ D.W_F+1-3145725 at f1
 omega
private def uAW0:J60.Rate:=⟨8990289,4494195,4447079,441041,242886,0,719648⟩
private def uBFx:J60.Rate:=⟨6291243,3002490,3936928,1003588,113582,283376,449342⟩
private theorem uDIU {w n₀ n₁ n₃ tau E f r:ℤ}
 (hn:0≤n₀) (hm:0≤n₁) (cap:n₃≤97615) (he:0≤E) (hf:0≤f) (hr:0≤r)
 (paid:J60.Rate.paid J60.tall 4101478 w n₀ n₁ n₃ tau E f r ∨
       J60.Rate.paid J60.uka 4121358 w n₀ n₁ n₃ tau E f r):
 (tau≤265000 ∧ J60.Rate.paid J60.tall 4101478 w n₀ n₁ n₃ tau E f r) ∨
 J60.Rate.paid J60.uka 4121358 w n₀ n₁ n₃ tau E f r:=by
 rcases paid with h|h
 ·by_cases small:tau≤265000
  ·exact Or.inl ⟨small,h⟩
  right
  simp only[J60.Rate.paid,J60.tall,J60.uka] at h ⊢
  omega
 ·exact Or.inr h
theorem markBoundWhenUncapped76 {u₀ u₁:I→Fld} {q:ℕ} (f:Model u₀ u₁ q)
  {J J₄:Finset I} (sub:J⊆umK f) (sub₄:J₄⊆utI f) (small:(uhD f).card<45000):
  J.card≤(uhD f).card ∧ J₄.card≤(uh6 f).card:=by
  have eq:(uhD f).card=(umK f).card:=by
    rw[u2x] at small ⊢
    omega
  have subT:utI f⊆umK f:=fun i hi=>
    Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
  have smallT:(utI f).card≤45000:=(Finset.card_le_card subT).trans
    (eq ▸ Nat.le_of_lt small)
  have c:=uDit (f:=f)
  rw[min_eq_right smallT] at c
  exact ⟨(Finset.card_le_card sub).trans eq.ge,(Finset.card_le_card sub₄).trans c⟩
theorem markedAll78 {u₀ u₁:I→Fld} {q:ℕ} {f:Model u₀ u₁ q}
  {x:Fld} {P:Fld[X]} {Az:Finset I} (d:NativeAt f x P Az):
  (umK f).card≤count f.k 1+exceptionalCount f:=by
  have side₂:(udc f).card≤ucu.nativeExceptional d.D:=by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hk,he,_⟩:=ukj.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      d.orders.symm ▸ hk,(d.slopeFibre i).mpr he⟩
  have side₁:(shallowOnes f).card≤count f.k 1:=by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp hi).1⟩
  have joined: (umK f).card≤(udc f).card+(shallowOnes f).card:=
    Finset.card_union_le _ _
  rw[←ucu.uss d] at side₂
  omega
theorem markedCount76 {u₀ u₁:I→Fld} {q:ℕ} {f:Model u₀ u₁ q}
  {x:Fld} {P:Fld[X]} {Az:Finset I} (d:NativeAt f x P Az):
  (uhD f).card≤count f.k 1+exceptionalCount f:=by
  exact (Finset.card_le_card (u2y (f:=f))).trans (markedAll78 d)
theorem markedFourthCount76 {u₀ u₁:I→Fld} {q:ℕ} (f:Model u₀ u₁ q):
  (uh6 f).card≤count f.k 1:=by
  apply Finset.card_le_card
  intro i hi
  have ho: i∈shallowOnes f:= (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp ho).1⟩

set_option maxHeartbeats 6500000 in
theorem uBVA {u₀ u₁:I→Fld} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535) (height:mixed q f.F≤42*q)
  (cap: ∀ i,f.k i≤3)
  (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)≤318431000+1210*count f.k 3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤533485)
  (middle38:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤323375000+1145*count f.k 3)
  (ev38:exceptionalCount f+3*(three f).card≤292845)
  (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<335856001+1053*count f.k 3)
  (h01:count f.k 0+count f.k 1≤262535)
  (hEn3:exceptionalCount f+(three f).card≤292845)
  (hn3:(three f).card≤97615)
  (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  {z:Fld} (d:NativeAt f z (P z) (Az z))
  (s:ubh d.D) (p0:s.P0=0) (m21:s.M21≠0)
  {p Q r:Fld[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬J60.other d.D):

  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have capD: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ cap i
 have sc:=ueQ d cap
 have hwt:betaWeight d.D=(f.WF:ℤ)-5242874:=by
  unfold betaWeight;rw[d.weight]
 have hn0_eq:(d.D.n0:ℤ)=(count f.k 0:ℤ):=by exact_mod_cast sc.1
 have hn1_eq:(d.D.n1:ℤ)=(count f.k 1:ℤ):=by exact_mod_cast sc.2.1
 have hn3_eq:(d.D.n3:ℤ)=(count f.k 3:ℤ):=by exact_mod_cast sc.2.2.2
 have htau_le:(den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=uDGv f den red
 have hthree_eq:(three f).card=count f.k 3:=rfl
 obtain ⟨F⟩:=uCaf data
 let threshold:=if F.j≤2 then 16 else 32
 let chosen (U:Finset I):Finset I:=U.filter (fun i=>threshold≤Q.rootMultiplicity (BinaryIRSProfile.domain i))
 let J:=chosen (umK f)
 let J₄:=chosen (utI f)
 have threeQ (i:I) (hi:i∈three f):1≤Q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have k:d.D.k i=3:=by rw[d.orders];exact (Finset.mem_filter.mp hi).2
  obtain ⟨_,_,_,_,row,high,_,_⟩:=uAVe data i ((capD i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  have y:=row.source_order
  have h:=high k
  have w:=row.wronskian_order
  clear * - y h w;split_ifs at y<;>omega
 have w:d.D.W_F≤5634299+(three f).card:=by
  rw[d.weight,hthree_eq]
  have u:=hn3;rw[hthree_eq] at u;clear * - deriv u;omega
 have budget (U:Finset I) (subU:U⊆umK f):
   (chosen U).card≤(if F.j≤2 then 2 else 1)*min 45000 U.card:=by
  have sub:(chosen U).card≤U.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have sep:Disjoint (chosen U) (three f):=by
   refine Finset.disjoint_left.mpr ?_
   intro i hi ht
   have k:f.k i=3:=(Finset.mem_filter.mp ht).2
   rcases Finset.mem_union.mp (subU (Finset.mem_filter.mp hi).1) with a|a
   ·exact (by decide:(2:ℕ)≠3) ((ukj.mp a).1.symm.trans k)
   exact (by decide:(1:ℕ)≠3) ((uir.mp a).1.symm.trans k)
  have few:=uAhy G (three f) w threeQ (chosen U) sep threshold (fun i h=>(Finset.mem_filter.mp h).2)
  unfold threshold at few
  clear * - few sub;split_ifs at *<;>omega
 have b1:J.card≤(if F.j≤2 then 2 else 1)*(uhD f).card:=by
  rw[u2x];exact budget _ (Finset.Subset.refl _)
 have b2:J₄.card≤(if F.j≤2 then 2 else 1)*(uh6 f).card:=
  (budget (utI f) (fun _ h=>Finset.mem_union_right _ (Finset.mem_filter.mp h).1)).trans
   (Nat.mul_le_mul_left _ uDit)
 have M:J60.Marks F J J₄:=by
  refine ⟨capD,d.primitiveFibre,?_,?_⟩
  ·intro i k b t
   refine Finset.mem_filter.mpr ⟨?_,t⟩
   rcases k with ⟨k,a⟩|⟨k,a⟩
   ·exact Finset.mem_union_right _ (uAzw d i k G.middle a (by clear * - b;omega))
   ·exact Finset.mem_union_left _ (uAzx d i k G.middle a b)
  exact fun i k a b t c=>Finset.mem_filter.mpr ⟨hit54 d i k G.middle a b c,t⟩
 obtain ⟨geo,raw⟩:=J60.choose F G M p0 m21 no
 have exc:(ujU d.D).card=exceptionalCount f:=by
  rw[urY,ucu.uss d]
  rfl
 rw[hwt,hn0_eq,hn1_eq,hn3_eq,stable,exc] at raw geo
 rcases raw with ⟨sm,raw⟩ | ⟨sm,raw⟩
 ·rcases raw with raw|raw
  ·obtain ⟨raw,extraFour,extraEarly⟩:=raw
   have common:J60.Rate.paid uBFx 3997610 ((f.WF:ℤ)-5242874)
     (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
     (uhD f).card (uh6 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,uBFx,J60.ulU,ite_eq_left sm] at raw b1 b2 ⊢
    omega
   by_cases hG:((f.WF:ℤ)-5242874)+4*count f.k 0+2*count f.k 1-2*count f.k 3≤265440
   ·have noPay:1000000*((f.WF:ℤ)-5242874)+2284487*count f.k 0+1142110*count f.k 1-
       1125920*count f.k 3-108072*den.natDegree≤285457999999:=by
      unfold J60.other at no
      rw[hwt,hn0_eq,hn1_eq,hn3_eq,stable] at no
      clear * - no
      omega
    have hszN:(uhD f).card≤45000:=by rw[u2x];exact min_le_left _ _
    have hsz:((uhD f).card:ℤ)≤45000:=by exact_mod_cast hszN
    have pay:uADfLow76.AffinePassFor f den.natDegree false:=by
     have cJ:J.card≤2*(uhD f).card:=by simpa only[ite_eq_left sm] using b1
     have cJ₄:J₄.card≤2*(uh6 f).card:=by simpa only[ite_eq_left sm] using b2
     by_cases four:F.j=2
     ·obtain ⟨bf1,bf2,bf3,bf4,bf5⟩:=extraFour four
      have hB4:393693*(count f.k 3:ℤ)+728414*exceptionalCount f+1274872*den.natDegree+1048583378560≤4000000*((f.WF:ℤ)-5242874)+6717445*count f.k 0+3439292*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
       simp only[J60.boostedPaid76,J60.bpRfour4] at bf4
       clear * - bf4 cJ cJ₄
       omega
      exact uADfLow76.paidLow76Four q hq (by clear * - wfLo; omega) (by clear * - wfHi; omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane; omega) (by rw[←hthree_eq];exact_mod_cast ev38) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (by clear * - wfLo middle38;omega) noPay hG common hB4 (by linarith only[geo.1]) (by simpa only[Nat.cast_add] using (Int.ofNat_le.mpr (markedCount76 d))) (by simp only[J60.boostedPaid76,J60.bpRfour1] at bf1; clear * - bf1 cJ cJ₄; omega) (by simp only[J60.boostedPaid76,J60.bpRfour2] at bf2; clear * - bf2 cJ cJ₄; omega)
     have small:F.j≤1:=by clear * - sm four;omega
     rcases extraEarly small with ⟨ord,paid,boosted,xo0,xo2,xo3⟩|⟨ord,flat,bz0,bz1⟩|⟨ord,bj0,xj0⟩|⟨ord,bd0,bd1,bd2,bd3,xd0⟩
     ·have hX1:3936928*(count f.k 3:ℤ)+271000*exceptionalCount f+979588*den.natDegree+1053202355840≤4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[J60.boostedPaid76,J60.rateOneBoost76] at boosted
       clear * - boosted cJ cJ₄
       omega
      exact uADfLow76.paidLow76One q hq (by clear * - wfLo; omega) (by clear * - wfHi; omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane; omega) (by rw[←hthree_eq];exact_mod_cast ev38) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (by clear * - wfLo middle38;omega) noPay hG common hX1 (by linarith only[geo.1])
     ·have hB1:393693*(count f.k 3:ℤ)+38338*exceptionalCount f+1689698*den.natDegree+1101014800000≤4000000*((f.WF:ℤ)-5242874)+7440737*count f.k 0+5727531*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
       simp only[J60.boostedPaid76,J60.bpRzero1] at bz1
       clear * - bz1 cJ cJ₄
       omega
      exact uADfLow76.paidLow76Zero q hq (by clear * - wfLo; omega) (by clear * - wfHi; omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane; omega) (by rw[←hthree_eq];exact_mod_cast ev38) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (by clear * - wfLo middle38;omega) noPay hG common hB1 (by linarith only[geo.1])
     ·have hB0:393693*(count f.k 3:ℤ)+728414*exceptionalCount f+1782685*den.natDegree+1101015586432≤4000000*((f.WF:ℤ)-5242874)+7271588*count f.k 0+4827139*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
       simp only[J60.boostedPaid76,J60.bpRj10] at bj0
       clear * - bj0 cJ cJ₄
       omega
      exact uADfLow76.paidLow76J1 q hq (by clear * - wfLo; omega) (by clear * - wfHi; omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane; omega) (by rw[←hthree_eq];exact_mod_cast ev38) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (by clear * - wfLo middle38;omega) noPay hG common hB0 (Int.ofNat_le.mpr (markedFourthCount76 f))
     ·have hB2:393693*(count f.k 3:ℤ)+728414*exceptionalCount f+1906817*den.natDegree+1048580757120≤4000000*((f.WF:ℤ)-5242874)+6939399*count f.k 0+4130270*count f.k 1+215806*(uhD f).card+44934*(uh6 f).card:=by
       simp only[J60.boostedPaid76,J60.bpRdeep2] at bd2
       clear * - bd2 cJ cJ₄
       omega
      exact uADfLow76.paidLow76Deep q hq (by clear * - wfLo; omega) (by clear * - wfHi; omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane; omega) (by rw[←hthree_eq];exact_mod_cast ev38) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (by clear * - wfLo middle38;omega) noPay hG common hB2 (by linarith only[geo.1]) (by simp only[J60.boostedPaid76,J60.bxRdeep0] at xd0; clear * - xd0 cJ cJ₄; omega) (by simpa only[Nat.cast_add] using (Int.ofNat_le.mpr (markedCount76 d)))
    have gap' (y:Fld) (hy:y∈S):G_val f.WF f.k (Az y)<30001:=by
      obtain ⟨e⟩:=native y hy
      have many:ueX.A6430≤(Az y).card:=(by decide:ueX.A6430≤ubx.A).trans (e.fitSet ▸ e.D.hAz_card)
      have cut:=J60.gapCap76 e cap many
      clear * - cut hG
      omega
    exact uADfLow76.uzB hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega)
      S P Az native gap' (uADfLow76.uzX hq f wfLo height cap den red pay)
   have hsites:2*(exceptionalCount f:ℤ)≤(f.WF:ℤ)-5242874+den.natDegree:=by
    have site:=J60.exceptionalLeadExact76 data G p0 m21
    rw[stable,exc] at site
    have lead:=d.D.uh3 2
    change (d.D.gj 2).natDegree≤d.D.W_F+1-5242875 at lead
    rw[d.weight] at lead
    clear * - site lead wfLo
    omega
   have noPay:1000000*((f.WF:ℤ)-5242874)+2284487*count f.k 0+1142110*count f.k 1≤
       1125920*count f.k 3+108072*den.natDegree+285457999999:=by
    unfold J60.other at no
    rw[hwt,hn0_eq,hn1_eq,hn3_eq,stable] at no
    clear * - no
    omega
   have hmarks:((uhD f).card:ℤ)≤(count f.k 1:ℤ)+exceptionalCount f:=by
    have aux:=Int.ofNat_le.mpr (markedCount76 d)
    simpa only[Nat.cast_add] using aux
   have fourth:((uh6 f).card:ℤ)≤count f.k 1:=Int.ofNat_le.mpr (markedFourthCount76 f)
   have hszN:(uhD f).card≤45000:=by rw[u2x];exact min_le_left _ _
   have hsz:((uhD f).card:ℤ)≤45000:=Int.ofNat_le.mpr hszN
   by_cases uncapped:(uhD f).card<45000
   ·have msub:J⊆umK f:=Finset.filter_subset _ _
    have msub₄:J₄⊆utI f:=Finset.filter_subset _ _
    obtain ⟨hJ,hJ₄⟩:=markBoundWhenUncapped76 f msub msub₄ uncapped
    by_cases four:F.j=2
    ·obtain ⟨bf1,bf2,bf3,bf4,bf5⟩:=extraFour four
     have hbf1:6278625*(count f.k 3:ℤ)+38338*exceptionalCount f+1665095*den.natDegree+1048583902848≤4000000*((f.WF:ℤ)-5242874)+6775088*count f.k 0+3406567*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRfour1] at bf1
      clear * - bf1 hJ hJ₄
      omega
     have hbf2:7480163*(count f.k 3:ℤ)+728414*exceptionalCount f+100359*den.natDegree+1048584689280≤4000000*((f.WF:ℤ)-5242874)+5302395*count f.k 0+1968391*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRfour2] at bf2
      clear * - bf2 hJ hJ₄
      omega
     have hbf3:6071933*(count f.k 3:ℤ)+728414*exceptionalCount f+1906817*den.natDegree+1048584164992≤4000000*((f.WF:ℤ)-5242874)+7072859*count f.k 0+3725355*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRfour3] at bf3
      clear * - bf3 hJ hJ₄
      omega
     have hbf4:393693*(count f.k 3:ℤ)+728414*exceptionalCount f+1274872*den.natDegree+1048583378560≤4000000*((f.WF:ℤ)-5242874)+6717445*count f.k 0+3439292*count f.k 1+5679*(uhD f).card+22467*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRfour4] at bf4
      clear * - bf4 hJ hJ₄
      omega
     have hbf5:393693*(count f.k 3:ℤ)+728414*exceptionalCount f+886468*den.natDegree+1101014800000≤4000000*((f.WF:ℤ)-5242874)+6042284*count f.k 0+3540920*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bxRfour5] at bf5
      clear * - bf5 hJ hJ₄
      omega
     exact payOrderFour76 hq f wfLo wfHi height cap ev38 (by clear * - h01;omega) den red
       S P Az native gap noPay (by linarith only [geo.1]) hsites hmarks fourth hbf1 hbf2 hbf3 hbf4 hbf5 (by clear * - hG;omega)
    have small:F.j≤1:=by clear * - sm four;omega
    have rawEarly:=extraEarly small
    have early:EarlyInvoice76 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
      (count f.k 3) den.natDegree (exceptionalCount f) (uhD f).card (uh6 f).card:=by
     rcases rawEarly with ⟨ord,paid,boosted,xo0,xo2,xo3⟩|⟨ord,flat,bz0,bz1⟩|⟨ord,bj0,xj0⟩|⟨ord,bd0,bd1,bd2,bd3,xd0⟩
     ·apply EarlyInvoice76.one
      ·simp only[J60.boostedPaid76,J60.rateOne76] at paid ⊢
       clear * - paid hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.rateOneBoost76] at boosted ⊢
       clear * - boosted hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.bxRone0] at xo0 ⊢
       clear * - xo0 hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.bxRone2] at xo2 ⊢
       clear * - xo2 hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.bxRone3] at xo3 ⊢
       clear * - xo3 hJ hJ₄;omega
     ·apply EarlyInvoice76.twoZero
      ·simp only[J60.boostedPaid76,J60.rateTwoJ0Flat76] at flat ⊢
       clear * - flat hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.bpRzero0] at bz0 ⊢
       clear * - bz0 hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.bpRzero1] at bz1 ⊢
       clear * - bz1 hJ hJ₄;omega
     ·apply EarlyInvoice76.twoFirst
      ·simp only[J60.boostedPaid76,J60.bpRj10] at bj0 ⊢
       clear * - bj0 hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.bxRj10] at xj0 ⊢
       clear * - xj0 hJ hJ₄;omega
     ·apply EarlyInvoice76.twoDeep
      ·simp only[J60.boostedPaid76,J60.bpRdeep0] at bd0 ⊢
       clear * - bd0 hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.bpRdeep1] at bd1 ⊢
       clear * - bd1 hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.bpRdeep2] at bd2 ⊢
       clear * - bd2 hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.bpRdeep3] at bd3 ⊢
       clear * - bd3 hJ hJ₄;omega
      ·simp only[J60.boostedPaid76,J60.bxRdeep0] at xd0 ⊢
       clear * - xd0 hJ hJ₄;omega
    have legacy:J60.Rate.paid J60.ulU 3997610 ((f.WF:ℤ)-5242874)
      (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
      (uhD f).card (uh6 f).card:=by
     simp only[J60.Rate.paid,J60.ulU] at raw ⊢
     clear * - raw hJ hJ₄;omega
    exact payEarly76 hq f wfLo wfHi height cap ev38 (by clear * - h01;omega)
     plane sh69 middle38 deriv den red S P Az native gap noPay
     (by linarith only[geo.1]) (by linarith only[geo.2]) hsites hmarks fourth htau_le
     (by exact_mod_cast uncapped) legacy early (by clear * - hG;omega)
   have hlegacy:3936928*(count f.k 3:ℤ)+283376*exceptionalCount f+1003588*den.natDegree+1047959475840≤
     4000000*((f.WF:ℤ)-5242874)+6291243*count f.k 0+3002490*count f.k 1+
        113582*(uhD f).card+449342*(uh6 f).card:=by
    simp only[J60.Rate.paid,uBFx] at common
    clear * - common
    omega
   have pay:uADfOldcapcommon076.AffinePassFor f den.natDegree false:=by
    have cJ:J.card≤2*(uhD f).card:=by simpa only[ite_eq_left sm] using b1
    have cJ₄:J₄.card≤2*(uh6 f).card:=by simpa only[ite_eq_left sm] using b2
    have cm78:J.card≤count f.k 1+exceptionalCount f:=
     (Finset.card_le_card (show J⊆umK f from Finset.filter_subset _ _)).trans (markedAll78 d)
    by_cases four:F.j=2
    ·obtain ⟨bf1,bf2,bf3,bf4,bf5⟩:=extraFour four
     have hB2:7480163*(count f.k 3:ℤ)+728414*exceptionalCount f+100359*den.natDegree+1048584689280≤4000000*((f.WF:ℤ)-5242874)+5302395*count f.k 0+1968391*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRfour2] at bf2
      clear * - bf2 cJ cJ₄
      omega
     have hB3:6071933*(count f.k 3:ℤ)+728414*exceptionalCount f+1906817*den.natDegree+1048584164992≤4000000*((f.WF:ℤ)-5242874)+7072859*count f.k 0+3725355*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRfour3] at bf3
      clear * - bf3 cJ cJ₄
      omega
     exact uADfOldcapcommon076.paidCell76Four q hq hsz noPay hsites hmarks (by linarith only [geo.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - uncapped;omega) fourth hlegacy (by clear * - hG;omega) (Int.natCast_nonneg _) (by clear * - wfLo;omega) hB2 hB3
    have small:F.j≤1:=by clear * - sm four;omega
    rcases extraEarly small with ⟨ord,paid,boosted,xo0,xo2,xo3⟩|⟨ord,flat,bz0,bz1⟩|⟨ord,bj0,xj0⟩|⟨ord,bd0,bd1,bd2,bd3,xd0⟩
    ·have new1hX1:3936928*(count f.k 3:ℤ)+271000*exceptionalCount f+979588*den.natDegree+1053202355840≤4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+56791*(count f.k 1+exceptionalCount f)+449342*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.rateOneBoost76] at boosted
      clear * - boosted cm78 cJ₄
      omega
     exact uADfOldcapcommon076.paidCell76One q hq hsz noPay hsites hmarks (by linarith only [geo.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - uncapped;omega) fourth hlegacy (by clear * - hG;omega) (Int.natCast_nonneg _) (by clear * - wfLo;omega) new1hX1 (by simp only[J60.boostedPaid76,J60.rateOne76] at paid; clear * - paid cm78 cJ₄; omega) (by simp only[J60.boostedPaid76,J60.bxRone0] at xo0; clear * - xo0 cJ cJ₄; omega)
    ·have hB0:393693*(count f.k 3:ℤ)+38338*exceptionalCount f+763068*den.natDegree+1101014013568≤4000000*((f.WF:ℤ)-5242874)+6350769*count f.k 0+2779489*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRzero0] at bz0
      clear * - bz0 cJ cJ₄
      omega
     have hB1:393693*(count f.k 3:ℤ)+38338*exceptionalCount f+1689698*den.natDegree+1101014800000≤4000000*((f.WF:ℤ)-5242874)+7440737*count f.k 0+5727531*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRzero1] at bz1
      clear * - bz1 cJ cJ₄
      omega
     exact uADfOldcapcommon076.paidCell76Zero q hq hsz noPay hsites hmarks (by linarith only [geo.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - uncapped;omega) fourth hlegacy (by clear * - hG;omega) (Int.natCast_nonneg _) (by clear * - wfLo;omega) hB0 hB1
    ·have hB0:393693*(count f.k 3:ℤ)+728414*exceptionalCount f+1782685*den.natDegree+1101015586432≤4000000*((f.WF:ℤ)-5242874)+7271588*count f.k 0+4827139*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRj10] at bj0
      clear * - bj0 cJ cJ₄
      omega
     have hJ1Pair79:7480163*(count f.k 3:ℤ)+38338*exceptionalCount f+100359*den.natDegree+1101014275712≤4000000*((f.WF:ℤ)-5242874)+5530656*count f.k 0+1514610*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bxRj10] at xj0
      clear * - xj0 cJ cJ₄
      omega
     exact uADfOldcapcommon076.paidCell76J1 q hq hsz noPay hsites hmarks (by linarith only [geo.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - uncapped;omega) fourth hlegacy (by clear * - hG;omega) (Int.natCast_nonneg _) (by clear * - wfLo;omega) hB0 hJ1Pair79
    ·have hB0:7092643*(count f.k 3:ℤ)+728414*exceptionalCount f+1038170*den.natDegree+1048580232832≤4000000*((f.WF:ℤ)-5242874)+6220307*count f.k 0+3110141*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRdeep0] at bd0
      clear * - bd0 cJ cJ₄
      omega
     have hB3:393693*(count f.k 3:ℤ)+728414*exceptionalCount f+314632*den.natDegree+1048580494976≤4000000*((f.WF:ℤ)-5242874)+5093669*count f.k 0+2177929*count f.k 1+11358*(uhD f).card+853750*(uh6 f).card:=by
      simp only[J60.boostedPaid76,J60.bpRdeep3] at bd3
      clear * - bd3 cJ cJ₄
      omega
     exact uADfOldcapcommon076.paidCell76Deep q hq hsz noPay hsites hmarks (by linarith only [geo.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - uncapped;omega) fourth hlegacy (by clear * - hG;omega) (Int.natCast_nonneg _) (by clear * - wfLo;omega) hB0 hB3
   exact uADfOldcapcommon076.uzB hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega)
    S P Az native gap (uADfOldcapcommon076.uzX hq f wfLo height cap den red pay)
  ·have common:J60.Rate.paid uAW0 4337360 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (uhD f).card (uh6 f).card:=by
    have sub:J.card≤(umK f).card:=Finset.card_le_card (Finset.filter_subset _ _)
    have sel:=u2x (f:=f)
    simp only[ite_eq_left sm] at b1 b2
    have aux:=raw (uhD f).card (by clear * - b1 sel sub;omega) (by clear * - b1 sel sub;omega)
    simp only[J60.Rate.paid,uAW0,J60.un9] at aux ⊢
    clear * - b2 aux;omega
   have hpass:uADO.AffinePassFor f den.natDegree false:=
    uADO.uxc q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega)
     (by clear * - wfLo sh69;omega) (by rw[u2x]; exact_mod_cast min_le_left (45000:ℕ) (umK f).card) common
   exact uADO.uzB hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (uADO.uzX hq f wfLo height cap den red hpass)
 ·have size72:(count f.k 3:ℤ)≤97615:=by
   clear * - ev38 hthree_eq
   omega
  rcases uDIU (Int.natCast_nonneg _) (Int.natCast_nonneg _) size72 (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) raw with ⟨short72,raw⟩|raw
  ·have common:J60.Rate.paid J60.tall 4101478 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (uhD f).card (uh6 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,J60.tall,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have hpass:uADd.AffinePassFor f den.natDegree false:=
    uADd.uxc q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega)
     (by clear * - wfLo sh69;omega) (by rw[u2x]; exact_mod_cast min_le_left (45000:ℕ) (umK f).card) short72 common
   exact uADd.uzB hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (uADd.uzX hq f wfLo height cap den red hpass)
  ·have common:J60.Rate.paid J60.uka 4121358 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (uhD f).card (uh6 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,J60.uka,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have hpass:uARX.AffinePassFor f den.natDegree false:=
    uARX.uxc q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega)
     (by clear * - wfLo sh69;omega) (by rw[u2x]; exact_mod_cast min_le_left (45000:ℕ) (umK f).card) common
   exact uARX.uzB hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (uARX.uzX hq f wfLo height cap den red hpass)
end ProximityPrize.SubmissionBinaryLower.ufn
end
end UnitBetaClose62
end ProofsBetaClose62
