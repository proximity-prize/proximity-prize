import ProximityPrize.SubmissionBinaryLower.SquarePayer60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARWLow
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
private theorem ufcPrefix:
 affineMoments 1048575 3022 7082 3023 =
 ![4570776,9208590048,0,9655892705286576,21887494789708346148,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 3022 7082 7083 =
 ![16842126,71209586938,0,74668569480275806,368039180397744401518,0,0,0]:=by
 apply udB 1048575 3022 7082 3023 2030 0 3022 0 3023 0 0 (by decide) _ _ ufcPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:
 affineMoments 1048575 3022 7082 10105 =
 ![21408368,108149724685,4602011903,113403065218880278,683824067919423233057,41467188700881960835,39546240498551,6954792201505]:=by
 apply udB 1048575 3022 7082 7083 1511 1 3021 2 3021 2 (-2) (by decide) _ _ ufc1
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
 affineMoments 1048575 3022 7082 10105 =
 ![21408368,108149724685,4602011903,113403065218880278,683824067919423233057,41467188700881960835,39546240498551,6954792201505]:=
 ufc2
private theorem ufaPrefix:
 affineMoments 1048575 3021 7078 3022 =
 ![4567753,9199454542,0,9646313446650379,21858546270109758814,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 3021 7078 7078 =
 ![16822957,71082108154,0,74534898449430931,367130571536165253694,0,0,0]:=by
 apply udB 1048575 3021 7078 3022 2028 0 3021 0 3022 0 0 (by decide) _ _ ufaPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:
 affineMoments 1048575 3021 7078 7079 =
 ![16825978,71103490792,0,74557319744510071,367289269462735406614,0,0,0]:=by
 rw[show (7079:ℕ)=7078+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:
 affineMoments 1048575 3021 7078 10099 =
 ![21389198,107999404592,4597442640,113245443367019991,682528126848633121039,41404318385772500665,39486282623420,6945583617500]:=by
 apply udB 1048575 3021 7078 7079 1510 1 3021 2 3019 2 (-2) (by decide) _ _ ufa2
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa4:
 affineMoments 1048575 3021 7078 10100 =
 ![21389199,107999414691,4597445661,113245453956575895,682528233792558195535,41404350376820886649,39486313132499,6945592743941]:=by
 rw[show (10100:ℕ)=10099+1 by decide,momentsNext,ufa3]
 decide +kernel
theorem ufa:
 affineMoments 1048575 3021 7078 10100 =
 ![21389199,107999414691,4597445661,113245453956575895,682528233792558195535,41404350376820886649,39486313132499,6945592743941]:=
 ufa4
open ucT.Weighted udo
abbrev base:ℕ:=2263
abbrev slopeCap:ℕ:=3022
abbrev regularDepth:ℕ:=1015
abbrev threeDepth:ℕ:=393
abbrev finiteDepth:ℕ:=38
abbrev ordinateCap:ℕ:=7082
abbrev priceDegree:ℕ:=19170
abbrev priceWeight:ℕ:=20347637935
abbrev priceGap:ℕ:=199646031
abbrev auxSeed (q:ℕ):=757118702*q
abbrev priceSeed (q:ℕ):=757245626*q
abbrev priceBudget (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,764,11035995813,118,158,428087,7843313010,(if q=1 then 18877211671 else 33833854222),0,0⟩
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
  (wf:WF≤5559424) (three:nFinite≤241132) (hv:nThree≤17094)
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
  (full:nFinite≤ fitFinite+241132) (wf:1048574≤ WF)
  (gap:G<60001) (rootGap:G=(WF:ℤ)-1048574-charge)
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
  (if i∈uns f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uns f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uns f).card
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
theorem upI {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430≤ Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uns f) (three f) Az (uns f) (upI d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k≤3)
  (eq:resultantOrder (2263+r+t+b) k slopeCap≤ l+2*r):
  (2*2263:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)≤ l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ uns f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) ≤
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈uns f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤ L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈uns f then finiteDepth else 0)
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
  (regular f).card*Fintype.card (ubo.TightTests 3278 s 1015 J q (T+s*H)) +
  Fintype.card (ud2 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 38)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 38) ui7)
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
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primary f i marks=3278∧missed f i marks=1015:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uns f:=by
  intro hi
  rcases Finset.mem_union.mp (uAlg hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uns f):missed f i marks=38:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (uAlg hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R→ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=3278):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 1015 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 3278 s 1015 J q T):=by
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
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (uze f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uri f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (urV f)
 let e:Site46 (uze f).card (urV f).card (uri f).card→I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (uze f).card (urV f).card (uri f).card):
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
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 1015 J q (T+s*H))) +
    Fintype.card (ud2 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 38)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 38) ui7):=by
  rw[uzc _ s J q _ (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i∧(1015:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i∧1015=missed f i marks)∨(∃ j,e j=i∧38=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uns f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[uAEW] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uri f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uAFu
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1015) (fun _=> 38) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (ubo.TightTests 3278 s 1015 J q (T+s*H)) +
  Fintype.card (ud2 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 38)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 38) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I→K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3022:ℤ)*(T+1)-q*localMoment m 3022 -
  ((rankKerD (m-k) 3021:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3021)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 2263 2
 let a:=primaryCost q T H 2263 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 2263 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2656 3-c)+nReg*(primaryCost q T H 3278 2-c) +
  nFin*(primaryCost q T H 2301 2-c)+nSh*(primaryCost q T H 2301 1-a)
theorem uzF {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (urV f).card (uy3 f).card:=by
 let c:=primaryCost q T H 2263 2
 let a:=primaryCost q T H 2263 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 2263 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2656 3-c else 0) +
    (if i∈regular f then primaryCost q T H 3278 2-c else 0) +
    (if i∈urV f then primaryCost q T H 2301 2-c else 0) +
    (if i∈uy3 f then primaryCost q T H 2301 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈urV f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uy3 f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,uAEW,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈uy3 f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,uAEW,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,uAEW,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H≤ T)
  (p:q*(3022+2*m)≤ T+1) (c:q*(3021+2*(m-k))≤ T-H+1):
  (Fintype.card (Seeds m 3022 q T):ℤ)-Fintype.card (Seeds (m-k) 3021 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 3022 q T p
 have b:=udb (m-k) 3021 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 3022 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 3021 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (urV f).card (uy3 f).card:=by
 intro T
 have wide:30000*q≤ T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m≤12000):
   H≤ T∧q*(3022+2*m)≤ T+1∧q*(3021+2*(m-k))≤ T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 3022 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 3021 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks≤12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 38,((3022:ℤ)+2*i+1))=116280:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 38,((3022:ℤ)+2*i+1)*(3*(i:ℤ)+10104+5*i+1))=1192291952:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Fin n) 3022 10104 T H (fun _=> 38)):ℤ) -
   Fintype.card (ud7 (Fin n) 3022 10104 T H (fun _=> 38) (fun _=> 3)) ≤
   n*(348840*((T:ℤ)+1)+1192291952*H):=by
 have single:
   (∑ i:Fin 38,(((ugH 3022 10104 T H i.val).card:ℤ)-(ugN 3022 10104 T H 3 i.val).card)) ≤
    348840*((T:ℤ)+1)+1192291952*H:=by
  have hsum:(∑ i∈Finset.range 38,((3022:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(10104+5*(i:ℤ)+1)*H)) =
    348840*((T:ℤ)+1)+1192291952*H:=by
   have hsplit:(∑ i∈Finset.range 38,((3022:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(10104+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 38,((3022:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 38,((3022:ℤ)+2*i+1)*(3*(i:ℤ)+10104+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3≤10104+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3022:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3022 10104 T H (fun _=> 38)):ℤ) =
   (n:ℤ)*(∑ i:Fin 38,((ugH 3022 10104 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3022 10104 T H (fun _=> 38) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 38,((ugN 3022 10104 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 38,((3022:ℤ)+2*i+1)*(1*(i:ℤ)+10104+5*i+1))=1187971314:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Fin n) 3022 10104 T H (fun _=> 38)):ℤ) -
   Fintype.card (ud7 (Fin n) 3022 10104 T H (fun _=> 38) (fun _=> 1)) ≤
   n*(116280*((T:ℤ)+1)+1187971314*H):=by
 have single:
   (∑ i:Fin 38,(((ugH 3022 10104 T H i.val).card:ℤ)-(ugN 3022 10104 T H 1 i.val).card)) ≤
    116280*((T:ℤ)+1)+1187971314*H:=by
  have hsum:(∑ i∈Finset.range 38,((3022:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(10104+5*(i:ℤ)+1)*H)) =
    116280*((T:ℤ)+1)+1187971314*H:=by
   have hsplit:(∑ i∈Finset.range 38,((3022:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(10104+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 38,((3022:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 38,((3022:ℤ)+2*i+1)*(1*(i:ℤ)+10104+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤10104+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3022:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3022 10104 T H (fun _=> 38)):ℤ) =
   (n:ℤ)*(∑ i:Fin 38,((ugH 3022 10104 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3022 10104 T H (fun _=> 38) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 38,((ugN 3022 10104 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 3022 10104 T H (fun _=> 38)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 3022 10104 T H (fun _=> 38) ui7) ≤
   n₁*(348840*((T:ℤ)+1)+1192291952*H) +
   n₂*(116280*((T:ℤ)+1)+1187971314*H) +
   n₄*(116280*((T:ℤ)+1)+1187971314*H):=by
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
 10941305879-2030*(n₀+n₁+E)-1244*n₃+76*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=757118702*q
 (W+1)*((T+1)*21408368-q*108149724685-h*4602011903) -
  (T+1)*113403065218880278+q*683824067919423233057+h*41467188700881960835 -
  tau*((T+1)*4602011903-q*39546240498551-h*6954792201505)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=757118702*q
 (W-WF+2)*((T-H+1)*21389199-q*107999414691-h*4597445661) -
  (T-H+1)*113245453956575895+q*682528233792558195535+h*41404350376820886649 -
  tau*((T-H+1)*4597445661-q*39486313132499-h*6945592743941)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=757118702*q
 let c:=primaryCost q T H 2263 2
 let a:=primaryCost q T H 2263 1
 2097152*c+n₀*(primaryCost q T H 2263 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2656 3-c)+nReg*(primaryCost q T H 3278 2-c) +
  f*(primaryCost q T H 2301 1-a) +
  nReg*(4631445*((T:ℤ)+3022*H+1)-78046195045*q)+f*(348840*((T:ℤ)+1)+1192291952*H)-r₄*(0*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(7082+3022)+3022*tau≤ affineWeight n₀ n₁ n₃ E f) ∧
 (1048575*(7082+3022-5)+3021*tau≤ affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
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
  (exceptionalCount f) (uns f).card (uri f).card tau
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
  1048575*(7082+3022)+3022*tau≤ W∧1048575*(7078+3021)+3021*tau≤ W-WF∧WF≤ W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1∨q=2) (height:H≤42*q) (bound:h+5*q≤ H):
  q*(7082+3022)+h*3022≤ auxSeed q+1∧q*(7082+3022-5)+h*3021≤ auxSeed q-H+1∧H≤ auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 3022 q (auxSeed q) 7082 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF≤ W) (hH:H≤ auxSeed q):
  rectangleDimension 1048575 (W-WF) 3021 q (auxSeed q-H) 7078 tau h 2 =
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
  rankKerD 2261 3021=9654248422∧localMoment 2261 3021=26581913500506:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 2262 3021=9663641377∧localMoment 2262 3021=26613476393283:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 2263 3021=9673039616∧localMoment 2263 3021=26645065196154:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 2263 3022=9675601332∧localMoment 2263 3022=26656669769634:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 3276 3021=22078272002∧localMoment 3276 3021=74304303595121:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 3278 3022=22114161582∧localMoment 3278 3022=74462188097049:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2656 3022=13789362368∧localMoment 2656 3022=41216151830488:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2653 3021=13751194086∧localMoment 2653 3021=41070951191844:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 2301 3022=10036746473∧localMoment 2301 3022=27876830706478:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 2299 3021=10014903800∧localMoment 2299 3021=27799626685875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 2300 3021=10024498250∧localMoment 2300 3021=27832183207725:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q):
  let T:=auxSeed q
  primaryCost q T H 2301 2-primaryCost q T H 2263 2 +
   (116280*((T:ℤ)+1)+1187971314*H) ≤
  primaryCost q T H 2301 1-primaryCost q T H 2263 1 +
   (348840*((T:ℤ)+1)+1192291952*H):=by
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
 let n₄:=(uri f).card
 let nF:=(uns f).card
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
 have src:=(ufl 1048575 wt 3022 q T 7082 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 3021 q (T-H) 7078 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (uze f).card (urV f).card (uri f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 3278 3022 1015 7082 q (T+3022*H)):ℤ)
   = 4631445*((T:ℤ)+3022*H+1)-78046195045*q:=by
  have hc:q*(7082+4*3022)≤T+3022*H+1:=by
   dsimp only[T,auxSeed]
   clear * - hq
   omega
  have ct:=ubo.uvV 3278 3022 1015 7082 q (T+3022*H) (by decide) (by decide) hc
  have tm:ubo.usd 3278 3022 1015 7082=468277170270:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 3278 3022 1015 7082 q (T+3022*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num at ct ⊢
  linarith only[ct]
 have zt:0≤ t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 3022-1=3021 by decide,show 7082-4=7078 by decide,
  show 7082+3022=10104 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (urV f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[uBjK,Nat.cast_add] at positive
 rw[rr]
 rw[uD1k,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uri f).card) (Int.natCast_nonneg (mixed q f.F))
 have hTuri:=mul_nonneg (Int.natCast_nonneg (uri f).card) (Int.natCast_nonneg (757118702*q))
 linarith only[src,cof,p,ex,positive,deepBound,hn,hTuri,Int.natCast_nonneg (uri f).card]
attribute [local irreducible] rankKerD localMoment in
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
 (hn : 0 ≤ n)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (nf : 0 ≤ f)
 (paid : 1076029767918+761999*z ≤ 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 ≤ e)
 (res : 10*k-2*e ≤ 8*t-2097176)
 (lower : exc-n ≤ k)
 (finite : 3*e ≤ 10*k+9*(n+m)+4*n-27*v)
 (joint : 3*e+2*z ≤ 11*k+8*(n+m)+8*n-27*v)
 (den : z ≤ k+2*n)
 (cross : 1000*t+1200*(n+m) ≤ 297500000+1090*v+68*z)
 (region : t+4*n+2*m-2*v ≤ 296160)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+4*e-5*k ∨ 74500 < e ∨ t < 194500 ∨ 275000 < t ∨ k < -45000 ∨ 23100 < k) :
 t ≤ 316550 ∧
 v ≤ 17094 ∧
 t+4*n+2*m-2*v-236160 ≤ 60000 ∧
 AffinePass q t n m v exc f refund z := by
 refine ⟨?_,?_,?_,?_⟩
 ·   linarith only[hn,hm,apos,res,finite,joint,cross]
 ·   linarith only[hm,apos,res,finite,joint,cross,region]
 ·   linarith only[region]
 · rcases hq with rfl|rfl
   · unfold AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · norm_num [affineWeight]
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     · norm_num [affineWeight]
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
   · unfold AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · norm_num [affineWeight]
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     · norm_num [affineWeight]
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]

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
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5559424)
  (height:mixed q f.F≤42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (threeCap:(three f).card≤17094)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<60001)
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
 have comb:(uns f).card≤241132:=by
  rw[uBFp]
  exact min_le_left _ _
 have qw':ubm Q' wY≤ priceWeight:=ufw wfHi comb threeCap weight'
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
  have eq:(uns f).card≤(Az z ∩ uns f).card+241132:=by omega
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

end ProximityPrize.SubmissionBinaryLower.ufn.uARWLow

set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh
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
private theorem ufcPrefix:
 affineMoments 1048575 2688 7124 2689 =
 ![3616705,6481135360,0,6795953269544320,13702340779718735200,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 2688 7124 7125 =
 ![15542891,64996968078,0,68154176536008178,335263504489356748060,0,0,0]:=by
 apply udB 1048575 2688 7124 2689 2218 0 2688 0 2689 0 0 (by decide) _ _ ufcPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:
 affineMoments 1048575 2688 7124 9813 =
 ![19155563,93972404750,3238761344,98537088570441906,580470254540810951100,28758884718148324768,27426642106752,4353706292096]:=by
 apply udB 1048575 2688 7124 7125 1344 1 2687 2 2687 2 (-2) (by decide) _ _ ufc1
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
 affineMoments 1048575 2688 7124 9813 =
 ![19155563,93972404750,3238761344,98537088570441906,580470254540810951100,28758884718148324768,27426642106752,4353706292096]:=
 ufc2
private theorem ufaPrefix:
 affineMoments 1048575 2687 7120 2688 =
 ![3614016,6473907328,0,6788374139503936,13681968078170183008,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 2687 7120 7120 =
 ![15525016,64879496936,0,68030999263261232,334429190153085201848,0,0,0]:=by
 apply udB 1048575 2687 7120 2688 2216 0 2687 0 2688 0 0 (by decide) _ _ ufaPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:
 affineMoments 1048575 2687 7120 7121 =
 ![15527703,64898628376,0,68051060009350591,334572022665241437928,0,0,0]:=by
 rw[show (7121:ℕ)=7120+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:
 affineMoments 1048575 2687 7120 9807 =
 ![19137687,93836860441,3235145985,98394960230223294,579332104935688938794,28711512697833855506,27381464575311,4347225162111]:=by
 apply udB 1048575 2687 7120 7121 1343 1 2687 2 2685 2 (-2) (by decide) _ _ ufa2
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa4:
 affineMoments 1048575 2687 7120 9808 =
 ![19137688,93836870248,3235148672,98394970513595632,579332205784721457560,28711540329255327712,27381490926720,4347232382080]:=by
 rw[show (9808:ℕ)=9807+1 by decide,momentsNext,ufa3]
 decide +kernel
theorem ufa:
 affineMoments 1048575 2687 7120 9808 =
 ![19137688,93836870248,3235148672,98394970513595632,579332205784721457560,28711540329255327712,27381490926720,4347232382080]:=
 ufa4
open ucT.Weighted udo
abbrev base:ℕ:=2320
abbrev slopeCap:ℕ:=2688
abbrev regularDepth:ℕ:=927
abbrev threeDepth:ℕ:=386
abbrev finiteDepth:ℕ:=23
abbrev ordinateCap:ℕ:=7124
abbrev priceDegree:ℕ:=17876
abbrev priceWeight:ℕ:=18994611435
abbrev priceGap:ℕ:=229626471
abbrev auxSeed (q:ℕ):=658504280*q
abbrev priceSeed (q:ℕ):=658617176*q
abbrev priceBudget (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,878,10663539623,114,139,428106,9017875212,(if q=1 then 19679317683 else 34850782564),0,0⟩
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
  (wf:WF≤5556108) (three:nFinite≤241132) (hv:nThree≤19201)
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
  (full:nFinite≤ fitFinite+241132) (wf:1048574≤ WF)
  (gap:G<81301) (rootGap:G=(WF:ℤ)-1048574-charge)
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
  (if i∈uns f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uns f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uns f).card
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
theorem upI {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430≤ Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uns f) (three f) Az (uns f) (upI d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k≤3)
  (eq:resultantOrder (2320+r+t+b) k slopeCap≤ l+2*r):
  (2*2320:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)≤ l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ uns f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) ≤
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈uns f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤ L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈uns f then finiteDepth else 0)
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
  (regular f).card*Fintype.card (ubo.TightTests 3247 s 927 J q (T+s*H)) +
  Fintype.card (ud2 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 23)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 23) ui7)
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
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primary f i marks=3247∧missed f i marks=927:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uns f:=by
  intro hi
  rcases Finset.mem_union.mp (uAlg hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uns f):missed f i marks=23:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (uAlg hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R→ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=3247):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 927 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 3247 s 927 J q T):=by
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
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (uze f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uri f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (urV f)
 let e:Site46 (uze f).card (urV f).card (uri f).card→I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (uze f).card (urV f).card (uri f).card):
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
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 927 J q (T+s*H))) +
    Fintype.card (ud2 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 23)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 23) ui7):=by
  rw[uzc _ s J q _ (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i∧(927:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i∧927=missed f i marks)∨(∃ j,e j=i∧23=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uns f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[uAEW] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uri f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uAFu
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 927) (fun _=> 23) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (ubo.TightTests 3247 s 927 J q (T+s*H)) +
  Fintype.card (ud2 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 23)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (uze f).card (urV f).card (uri f).card) s (J+s) T H (fun _=> 23) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I→K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2688:ℤ)*(T+1)-q*localMoment m 2688 -
  ((rankKerD (m-k) 2687:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2687)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 2320 2
 let a:=primaryCost q T H 2320 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 2320 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2706 3-c)+nReg*(primaryCost q T H 3247 2-c) +
  nFin*(primaryCost q T H 2343 2-c)+nSh*(primaryCost q T H 2343 1-a)
theorem uzF {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (urV f).card (uy3 f).card:=by
 let c:=primaryCost q T H 2320 2
 let a:=primaryCost q T H 2320 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 2320 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2706 3-c else 0) +
    (if i∈regular f then primaryCost q T H 3247 2-c else 0) +
    (if i∈urV f then primaryCost q T H 2343 2-c else 0) +
    (if i∈uy3 f then primaryCost q T H 2343 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈urV f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uy3 f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,uAEW,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈uy3 f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,uAEW,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,uAEW,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H≤ T)
  (p:q*(2688+2*m)≤ T+1) (c:q*(2687+2*(m-k))≤ T-H+1):
  (Fintype.card (Seeds m 2688 q T):ℤ)-Fintype.card (Seeds (m-k) 2687 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 2688 q T p
 have b:=udb (m-k) 2687 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2688 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2687 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (urV f).card (uy3 f).card:=by
 intro T
 have wide:30000*q≤ T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m≤12000):
   H≤ T∧q*(2688+2*m)≤ T+1∧q*(2687+2*(m-k))≤ T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2688 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2687 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks≤12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 23,((2688:ℤ)+2*i+1))=62353:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 23,((2688:ℤ)+2*i+1)*(3*(i:ℤ)+9812+5*i+1))=617373245:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Fin n) 2688 9812 T H (fun _=> 23)):ℤ) -
   Fintype.card (ud7 (Fin n) 2688 9812 T H (fun _=> 23) (fun _=> 3)) ≤
   n*(187059*((T:ℤ)+1)+617373245*H):=by
 have single:
   (∑ i:Fin 23,(((ugH 2688 9812 T H i.val).card:ℤ)-(ugN 2688 9812 T H 3 i.val).card)) ≤
    187059*((T:ℤ)+1)+617373245*H:=by
  have hsum:(∑ i∈Finset.range 23,((2688:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9812+5*(i:ℤ)+1)*H)) =
    187059*((T:ℤ)+1)+617373245*H:=by
   have hsplit:(∑ i∈Finset.range 23,((2688:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9812+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 23,((2688:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 23,((2688:ℤ)+2*i+1)*(3*(i:ℤ)+9812+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3≤9812+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2688:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2688 9812 T H (fun _=> 23)):ℤ) =
   (n:ℤ)*(∑ i:Fin 23,((ugH 2688 9812 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2688 9812 T H (fun _=> 23) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 23,((ugN 2688 9812 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 23,((2688:ℤ)+2*i+1)*(1*(i:ℤ)+9812+5*i+1))=615997431:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Fin n) 2688 9812 T H (fun _=> 23)):ℤ) -
   Fintype.card (ud7 (Fin n) 2688 9812 T H (fun _=> 23) (fun _=> 1)) ≤
   n*(62353*((T:ℤ)+1)+615997431*H):=by
 have single:
   (∑ i:Fin 23,(((ugH 2688 9812 T H i.val).card:ℤ)-(ugN 2688 9812 T H 1 i.val).card)) ≤
    62353*((T:ℤ)+1)+615997431*H:=by
  have hsum:(∑ i∈Finset.range 23,((2688:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9812+5*(i:ℤ)+1)*H)) =
    62353*((T:ℤ)+1)+615997431*H:=by
   have hsplit:(∑ i∈Finset.range 23,((2688:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9812+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 23,((2688:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 23,((2688:ℤ)+2*i+1)*(1*(i:ℤ)+9812+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤9812+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2688:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2688 9812 T H (fun _=> 23)):ℤ) =
   (n:ℤ)*(∑ i:Fin 23,((ugH 2688 9812 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2688 9812 T H (fun _=> 23) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 23,((ugN 2688 9812 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 2688 9812 T H (fun _=> 23)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 2688 9812 T H (fun _=> 23) ui7) ≤
   n₁*(187059*((T:ℤ)+1)+617373245*H) +
   n₂*(62353*((T:ℤ)+1)+615997431*H) +
   n₄*(62353*((T:ℤ)+1)+615997431*H):=by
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
 10740564607-1854*(n₀+n₁+E)-1082*n₃+46*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=658504280*q
 (W+1)*((T+1)*19155563-q*93972404750-h*3238761344) -
  (T+1)*98537088570441906+q*580470254540810951100+h*28758884718148324768 -
  tau*((T+1)*3238761344-q*27426642106752-h*4353706292096)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=658504280*q
 (W-WF+2)*((T-H+1)*19137688-q*93836870248-h*3235148672) -
  (T-H+1)*98394970513595632+q*579332205784721457560+h*28711540329255327712 -
  tau*((T-H+1)*3235148672-q*27381490926720-h*4347232382080)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=658504280*q
 let c:=primaryCost q T H 2320 2
 let a:=primaryCost q T H 2320 1
 2097152*c+n₀*(primaryCost q T H 2320 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2706 3-c)+nReg*(primaryCost q T H 3247 2-c) +
  f*(primaryCost q T H 2343 1-a) +
  nReg*(3935115*((T:ℤ)+2688*H+1)-61861035534*q)+f*(187059*((T:ℤ)+1)+617373245*H)-r₄*(0*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(7124+2688)+2688*tau≤ affineWeight n₀ n₁ n₃ E f) ∧
 (1048575*(7124+2688-5)+2687*tau≤ affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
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
  (exceptionalCount f) (uns f).card (uri f).card tau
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
  1048575*(7124+2688)+2688*tau≤ W∧1048575*(7120+2687)+2687*tau≤ W-WF∧WF≤ W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1∨q=2) (height:H≤42*q) (bound:h+5*q≤ H):
  q*(7124+2688)+h*2688≤ auxSeed q+1∧q*(7124+2688-5)+h*2687≤ auxSeed q-H+1∧H≤ auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 2688 q (auxSeed q) 7124 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF≤ W) (hH:H≤ auxSeed q):
  rectangleDimension 1048575 (W-WF) 2687 q (auxSeed q-H) 7120 tau h 2 =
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
  rankKerD 2318 2687=9300410567∧localMoment 2318 2687=24473600819654:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 2319 2687=9309331760∧localMoment 2319 2687=24502654814660:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 2320 2687=9318257960∧localMoment 2320 2687=24531732953420:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 2320 2688=9320950320∧localMoment 2320 2688=24543132405660:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 3245 2687=19822746101∧localMoment 3245 2687=63403220587400:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 3247 2688=19855852968∧localMoment 3247 2688=63542559525312:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2706 2688=13151070635∧localMoment 2706 2688=37697599074162:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2703 2687=13114623752∧localMoment 2703 2687=37563194530624:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 2343 2688=9527690788∧localMoment 2343 2688=25218890879490:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 2341 2687=9506866548∧localMoment 2341 2687=25147972944633:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 2342 2687=9515903155∧localMoment 2342 2687=25177585371796:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q):
  let T:=auxSeed q
  primaryCost q T H 2343 2-primaryCost q T H 2320 2 +
   (62353*((T:ℤ)+1)+615997431*H) ≤
  primaryCost q T H 2343 1-primaryCost q T H 2320 1 +
   (187059*((T:ℤ)+1)+617373245*H):=by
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
 let n₄:=(uri f).card
 let nF:=(uns f).card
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
 have src:=(ufl 1048575 wt 2688 q T 7124 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2687 q (T-H) 7120 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (uze f).card (urV f).card (uri f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 3247 2688 927 7124 q (T+2688*H)):ℤ)
   = 3935115*((T:ℤ)+2688*H+1)-61861035534*q:=by
  have hc:q*(7124+4*2688)≤T+2688*H+1:=by
   dsimp only[T,auxSeed]
   clear * - hq
   omega
  have ct:=ubo.uvV 3247 2688 927 7124 q (T+2688*H) (by decide) (by decide) hc
  have tm:ubo.usd 3247 2688 927 7124=371166213204:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 3247 2688 927 7124 q (T+2688*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num at ct ⊢
  linarith only[ct]
 have zt:0≤ t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2688-1=2687 by decide,show 7124-4=7120 by decide,
  show 7124+2688=9812 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (urV f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[uBjK,Nat.cast_add] at positive
 rw[rr]
 rw[uD1k,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uri f).card) (Int.natCast_nonneg (mixed q f.F))
 have hTuri:=mul_nonneg (Int.natCast_nonneg (uri f).card) (Int.natCast_nonneg (658504280*q))
 linarith only[src,cof,p,ex,positive,deepBound,hn,hTuri,Int.natCast_nonneg (uri f).card]
attribute [local irreducible] rankKerD localMoment in
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (sz : 0 ≤ z)
 (nn : 0 ≤ exc)
 (nf : 0 ≤ f)
 (short41b : 1000*t+1278*(2*n+m) ≤ 316745000+1210*v)
 (paid : 1076029767918+761999*z ≤ 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 ≤ e)
 (res : 10*k-2*e ≤ 8*t-2097176)
 (lower : exc-n ≤ k)
 (finite : 3*e ≤ 10*k+9*(n+m)+4*n-27*v)
 (parity : 3*e ≤ 11*k+6*(n+m)+8*n-27*v)
 (joint : 3*e+2*z ≤ 11*k+8*(n+m)+8*n-27*v)
 (den : z ≤ k+2*n)
 (cross : 1000*t+1200*(n+m) ≤ 297500000+1090*v+68*z)
 (region : 296160 ≤ t+4*n+2*m-2*v)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+4*e-5*k ∨ 74500 < e ∨ t < 194500 ∨ 275000 < t ∨ k < -45000 ∨ 23100 < k) :
 t ≤ 313234 ∧
 v ≤ 19201 ∧
 AffinePass q t n m v exc f refund z := by
 refine ⟨?_,?_,?_⟩
 ·   linarith only[hm,apos,res,joint,den,cross,region]
 ·   linarith only[hm,short41b,apos,res,finite,joint,cross]
 · rcases hq with rfl|rfl
   · unfold AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · norm_num [affineWeight]
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     · norm_num [affineWeight]
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
   · unfold AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · norm_num [affineWeight]
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     · norm_num [affineWeight]
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · norm_num [rawMargin,sourcePart,cofactorPart,affineDebt,affineWeight,primaryCost,umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,umq.1,umq.2,umr.1,umr.2]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]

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
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5556108)
  (height:mixed q f.F≤42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (threeCap:(three f).card≤19201)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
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
 have comb:(uns f).card≤241132:=by
  rw[uBFp]
  exact min_le_left _ _
 have qw':ubm Q' wY≤ priceWeight:=ufw wfHi comb threeCap weight'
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
  have eq:(uns f).card≤(Az z ∩ uns f).card+241132:=by omega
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

end ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh
