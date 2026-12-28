import ProximityPrize.SubmissionBinaryLower.SquareLarge67
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARV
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
private theorem mS0:
  JrG 1048575 2594 5208 2595 =
   ![3368310,5824930760,0,6107873859201620,0xa4eddacc07e9c7f3,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem mS1:
  JrG 1048575 2594 5208 5209 =
   ![10150333,32284994148,0,0x784554681e9dcc,0x6bb600d1044f684f4,0,0,0]:=by
 apply udB 1048575 2594 5208 2595 1307 0 2594 0 2595 0 0 (by decide) _ _ mS0
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  JrG 1048575 2594 5208 7803 =
   ![13514751,52717666263,2910783171,0xc4636ba2a21626,0xddb6fe29cd8ef080a,0x1138bacfe31601c26,18935373485453,3776014730885]:=by
 apply udB 1048575 2594 5208 5209 1297 1 2593 2 2593 2 (-2) (by decide) _ _ mS1
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem mC0:
  JrG 1048575 2593 5204 2594 =
   ![3365715,5818199330,0,6100815453355085,0xa4acce664053e505,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem mC1:
  JrG 1048575 2593 5204 5204 =
   ![10134750,32207282930,0,0x77fb37f7086324,0x6b5a8fc78ad90df1c,0,0,0]:=by
 apply udB 1048575 2593 5204 2594 1305 0 2593 0 2594 0 0 (by decide) _ _ mC0
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem mC2:
  JrG 1048575 2593 5204 5205 =
   ![10137343,32220776902,0,0x78081663473540,0x6b6ae95e91a98004c,0,0,0]:=by
 rw[show (5205:ℕ)=5204+1 by decide,JrM,mC1]
 decide +kernel
private theorem mC3:
  JrG 1048575 2593 5204 7797 =
   ![13499167,52623125158,2907416160,0xc4094256d009a0,0xdd2bfbb57a2b30df4,0x1130953fbee9dde28,18900383501952,3770189805312]:=by
 apply udB 1048575 2593 5204 5205 1296 1 2593 2 2591 2 (-2) (by decide) _ _ mC2
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:
  JrG 1048575 2593 5204 7798 =
   ![13499168,52623132955,2907418753,0xc409443e1fe10a,0xdd2bff551b56eed66,0x113096743de52c6d2,18900403719573,3770196528961]:=by
 rw[show (7798:ℕ)=7797+1 by decide,JrM,mC3]
 decide +kernel
open ucT.Weighted udo
abbrev base:ℕ:=1622
abbrev slopeCap:ℕ:=2594
abbrev regularDepth:ℕ:=1014
abbrev threeDepth:ℕ:=550
abbrev finiteDepth:ℕ:=244
abbrev ordinateCap:ℕ:=5208
abbrev priceDegree:ℕ:=15584
abbrev priceWeight:ℕ:=17007151975
abbrev priceGap:ℕ:=344988031
abbrev auxSeed (q:ℕ):=438709496*q
abbrev priceSeed (q:ℕ):=438818444*q
abbrev priceBudget (q:ℕ):=0x526f1e70055b1800*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,1318,11457425710,95,95,428230,13534901012,(if q=1 then 24990229570 else 43214089648),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (usQ q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  auxSeed q+slopeCap*H<=priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5666000) (three:nFinite<=279039) (hv:nThree<=93013)
  (raw:W+2*regularDepth*nReg<=sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)):
  W<=priceWeight:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1<=2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
 omega
theorem ufv (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg<=sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (full:nFinite<=fitFinite+279039) (wf:1048574<=WF)
  (gap:G<80501) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge<=lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<=priceGap:=by
 have sp:1<=2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=by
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
local notation (priority:=high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈uoD f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uoD f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uoD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<=A.card):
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
theorem upI {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<=Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uoD f) (three f) Az (uoD f) (upI d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1622+r+t+b) k slopeCap<=l+2*r):
  (2*1622:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap<=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ uoD f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1))<=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈uoD f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)<=L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈uoD f then finiteDepth else 0)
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
def ui7 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄->ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def SurplusAt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (YMB (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2636 s 1014 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (uzf f).card (upS f).card (usc f).card) s (J+s) T H (fun _=> 244)) +
  Fintype.card (yR4 wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (YPr d)) <
 Fintype.card (yR4 wY (W f marks) s q T J d.natDegree (YPr d)) +
  (∑ i,Fintype.card (YMB (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (uzf f).card (upS f).card (usc f).card) s (J+s) T H (fun _=> 244) ui7)
def NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property,?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2/\
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2636/\missed f i marks=1014:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uoD f:=by
  intro hi
  rcases Finset.mem_union.mp (kMP hi) with ht|h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uoD f):missed f i marks=244:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (kMP hit) with ht|h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J T:ℕ)
  (h: ∀ i,m i=2636):
  (∑ i,Fintype.card (ubo.Tests (m i) s 1014 J T)) =
   Fintype.card R*Fintype.card (ubo.Tests 2636 s 1014 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈knT f):
  ∃ L:YN4 K,L≠0/\Bounds L 0 3 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:YN4 K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=ko0 f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<=s) (hH:H<=T) (room:4<=J+s)
  (height:mixed q f.F<=H) (wf:wY-1<=f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   ubm Q wY+2*regularDepth*(regular f).card<=W f marks+s*(f.WF-(wY-1))/\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<=wY->Jsy (ubu f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (uzf f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (usc f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (upS f)
 let e:Site46 (uzf f).card (upS f).card (usc f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (uzf f).card (upS f).card (usc f).card):
   ∃ r:ℕ,r<=5/\∃ L:YN4 K,L≠0/\Bounds L 0 (ui7 i) H/\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:YN4 K)^r*L:=by
  cases i with
  | inl a=> exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=> cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=ko1 f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=> exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (YMB (primary f i marks) s q T)) +
    (∑ j,Fintype.card (ubo.Tests (primary f (r j) marks) s 1014 J (T+s*H))) +
    Fintype.card (ud2 (Site46 (uzf f).card (upS f).card (usc f).card) s (J+s) T H (fun _=> 244)) +
    Fintype.card (yR4 wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (YPr d)) <
   Fintype.card (yR4 wY (W f marks) s q T J d.natDegree (YPr d)) +
    (∑ i,Fintype.card (YMB (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (uzf f).card (upS f).card (usc f).card) s (J+s) T H (fun _=> 244) ui7):=by
  rw[uzc _ s J _ (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1014:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\1014=missed f i marks)\/(∃ j,e j=i/\244=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uoD f
  ·have a7:=(uyf (marks:=marks) f i hf).symm
   rw[kMM] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,a7⟩
   ·by_cases t:i∈usc f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,a7⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,a7⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1014) (fun _=> 244) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
noncomputable def uo2 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (YMB (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2636 s 1014 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (uzf f).card (upS f).card (usc f).card) s (J+s) T H (fun _=> 244)) +
  Jsu wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=Jsu wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (YMB (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (uzf f).card (upS f).card (usc f).card) s (J+s) T H (fun _=> 244) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (YPr d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (Jcl m 2594:ℤ)*(T+1)-q*JQS m 2594 -
  ((Jcl (m-k) 2593:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 2593)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1622 2
 let a:=primaryCost q T H 1622 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1622 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2172 3-c)+nReg*(primaryCost q T H 2636 2-c) +
  nFin*(primaryCost q T H 1866 2-c)+nSh*(primaryCost q T H 1866 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (upS f).card (uy4 f).card:=by
 let c:=primaryCost q T H 1622 2
 let a:=primaryCost q T H 1622 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1622 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2172 3-c else 0) +
    (if i∈regular f then primaryCost q T H 2636 2-c else 0) +
    (if i∈upS f then primaryCost q T H 1866 2-c else 0) +
    (if i∈uy4 f then primaryCost q T H 1866 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈upS f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uy4 f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,kMM,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈uy4 f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,kMM,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,kMM,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H<=T)
  (p:q*(2594+2*m)<=T+1) (c:q*(2593+2*(m-k))<=T-H+1):
  (Fintype.card (YMB m 2594 q T):ℤ)-Fintype.card (YMB (m-k) 2593 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 2594 q T p
 have b:=udb (m-k) 2593 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (YMB (primary f i marks) 2594 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (YMB (primary f i marks-f.k i) 2593 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (upS f).card (uy4 f).card:=by
 intro T
 have wide:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<=T/\q*(2594+2*m)<=T+1/\q*(2593+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl|rfl<;>omega
 have eq (i:I):(Fintype.card (YMB (primary f i marks) 2594 q T):ℤ) -
   Fintype.card (YMB (primary f i marks-f.k i) 2593 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 244,((2594:ℤ)+2*i+1))=692472:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 244,((2594:ℤ)+2*i+1)*(3*(i:ℤ)+7802+5*i+1))=6095810520:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2594 7802 T H (fun _=> 244)):ℤ) -
   Fintype.card (ud7 (Fin n) 2594 7802 T H (fun _=> 244) (fun _=> 3))<=
   n*(2077416*((T:ℤ)+1)+6095810520*H):=by
 have single:
   (∑ i:Fin 244,(((ugH 2594 7802 T H i.val).card:ℤ)-(ugN 2594 7802 T H 3 i.val).card))<=
    2077416*((T:ℤ)+1)+6095810520*H:=by
  have a8:(∑ i∈Finset.range 244,((2594:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(7802+5*(i:ℤ)+1)*H)) =
    2077416*((T:ℤ)+1)+6095810520*H:=by
   have a7:(∑ i∈Finset.range 244,((2594:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(7802+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 244,((2594:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 244,((2594:ℤ)+2*i+1)*(3*(i:ℤ)+7802+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[a7,ufr,uf7];ring
  rw[← a8,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=7802+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2594:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2594 7802 T H (fun _=> 244)):ℤ) =
   (n:ℤ)*(∑ i:Fin 244,((ugH 2594 7802 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2594 7802 T H (fun _=> 244) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 244,((ugN 2594 7802 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 244,((2594:ℤ)+2*i+1)*(1*(i:ℤ)+7802+5*i+1))=5922697644:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2594 7802 T H (fun _=> 244)):ℤ) -
   Fintype.card (ud7 (Fin n) 2594 7802 T H (fun _=> 244) (fun _=> 1))<=
   n*(692472*((T:ℤ)+1)+5922697644*H):=by
 have single:
   (∑ i:Fin 244,(((ugH 2594 7802 T H i.val).card:ℤ)-(ugN 2594 7802 T H 1 i.val).card))<=
    692472*((T:ℤ)+1)+5922697644*H:=by
  have a8:(∑ i∈Finset.range 244,((2594:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(7802+5*(i:ℤ)+1)*H)) =
    692472*((T:ℤ)+1)+5922697644*H:=by
   have a7:(∑ i∈Finset.range 244,((2594:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(7802+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 244,((2594:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 244,((2594:ℤ)+2*i+1)*(1*(i:ℤ)+7802+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[a7,ufr,uza];ring
  rw[← a8,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=7802+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2594:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2594 7802 T H (fun _=> 244)):ℤ) =
   (n:ℤ)*(∑ i:Fin 244,((ugH 2594 7802 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2594 7802 T H (fun _=> 244) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 244,((ugN 2594 7802 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 2594 7802 T H (fun _=> 244)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 2594 7802 T H (fun _=> 244) ui7)<=
   n₁*(2077416*((T:ℤ)+1)+6095810520*H) +
   n₂*(692472*((T:ℤ)+1)+5922697644*H) +
   n₄*(692472*((T:ℤ)+1)+5922697644*H):=by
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
 9044087855-2028*(n₀+n₁+E)-928*n₃+488*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=438709496*q
 (W+1)*((T+1)*13514751-q*52717666263-h*2910783171) -
  (T+1)*0xc4636ba2a21626+q*0xddb6fe29cd8ef080a+h*0x1138bacfe31601c26 -
  tau*((T+1)*2910783171-q*18935373485453-h*3776014730885)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=438709496*q
 (W-WF+2)*((T-H+1)*13499168-q*52623132955-h*2907418753) -
  (T-H+1)*0xc409443e1fe10a+q*0xdd2bff551b56eed66+h*0x113096743de52c6d2 -
  tau*((T-H+1)*2907418753-q*18900403719573-h*3770196528961)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=438709496*q
 let c:=primaryCost q T H 1622 2
 let a:=primaryCost q T H 1622 1
 2097152*c+n₀*(primaryCost q T H 1622 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2172 3-c)+nReg*(primaryCost q T H 2636 2-c) +
  f*(primaryCost q T H 1866 1-a) +
  nReg*3593616*((T:ℤ)+2594*H+1)+f*(2077416*((T:ℤ)+1)+6095810520*H)-r₄*(265000*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(5208+2594)+2594*tau<=affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(5208+2594-5)+2593*tau<=affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<=H) (hi:H<=42*q) (seed:h+5*q<=H)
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
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (uoD f).card (upS f).card tau
private theorem uf1 (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1<=2*(base*A6430+(regularDepth*r+threeDepth*n₃)+finiteDepth*f):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth]
 omega
private theorem uzg (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(5208+2594)+2594*tau<=W/\1048575*(5204+2593)+2593*tau<=W-WF/\WF<=W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
  q*(5208+2594)+h*2594<=auxSeed q+1/\q*(5208+2594-5)+h*2593<=auxSeed q-H+1/\H<=auxSeed q:=by
 rcases hq with rfl|rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  JrJ 1048575 W 2594 q (auxSeed q) 5208 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (a7:WF<=W) (hH:H<=auxSeed q):
  JrJ 1048575 (W-WF) 2593 q (auxSeed q-H) 5204 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub a7,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,a7⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,a7.1⟩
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
  Jcl 1620 2593=4114535670/\JQS 1620 2593=8952544445535:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  Jcl 1621 2593=4120053554/\JQS 1621 2593=8966935036756:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  Jcl 1622 2593=4125575653/\JQS 1622 2593=8981341341497:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  Jcl 1622 2594=4126891906/\JQS 1622 2594=8986178132521:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  Jcl 2634 2593=12047695995/\JQS 2634 2593=33487786836720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  Jcl 2636 2594=12071786899/\JQS 2636 2594=33574945975320:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  Jcl 2172 2594=7831648456/\JQS 2172 2594=19587072748921:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  Jcl 2169 2593=7805327250/\JQS 2169 2593=19503635596935:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  Jcl 1866 2594=5603147050/\JQS 1866 2594=0xbd250b48826:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  Jcl 1864 2593=5588248700/\JQS 1864 2593=0xbc820452092:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  Jcl 1865 2593=5594824690/\JQS 1865 2593=0xbcc70bc71bb:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] Jcl JQS in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=auxSeed q
  primaryCost q T H 1866 2-primaryCost q T H 1622 2 +
   (692472*((T:ℤ)+1)+5922697644*H)+265000*((T:ℤ)+1)<=
  primaryCost q T H 1866 1-primaryCost q T H 1622 1 +
   (2077416*((T:ℤ)+1)+6095810520*H):=by
 rcases hq with rfl|rfl <;>
  norm_num[auxSeed,primaryCost,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,localBaseS.1,localBaseS.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF) (height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=by
 let H:=mixed q f.F
 let h:=YPr d
 let T:=auxSeed q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(upS f).card
 let nF:=(uoD f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H<=42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(ufl 1048575 wt 2594 q T 5208 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2593 q (T-H) 5204 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (uzf f).card (upS f).card (usc f).card T H hT
 have rr:(Fintype.card (ubo.Tests 2636 2594 1014 5208 (T+2594*H)):ℤ)
   = 3593616*((T:ℤ)+2594*H+1):=by
  rw[ubo.card_tests 2636 2594 1014 5208 _ (by decide) (by decide)]
  norm_num[uf4.JR5,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2594-1=2593 by decide,show 5208-4=5204 by decide,
  show 5208+2594=7802 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (upS f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[kMV,Nat.cast_add] at positive
 rw[rr]
 rw[kMU,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (usc f).card) (Int.natCast_nonneg (mixed q f.F))
 have ht:=mul_nonneg (Int.natCast_nonneg (usc f).card) (Int.natCast_nonneg (438709496*q))
 linarith only[src,cof,p,ex,positive,deepBound,hn,ht,Int.natCast_nonneg (usc f).card]
def uos (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] Jcl JQS in
theorem ux3 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ai:0<=n₀) (ab:0<=n₁) (a9:0<=n₃) (hE:0<=E) (a8:0<=tau)
  (hf:0<=f) (hr:0<=r₄) (a7:uos q corner t n₀ n₁ n₃ E f r₄ tau<=0):
  -0xf40d497ec0+4000000*t+6262472*n₀+2989905*n₁-3477000*n₃-996994*tau+142418*f+157048*r₄-280163*E<=0:=by
 rcases hq with rfl|rfl<;>fin_cases corner <;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,
   usO.1,usO.2,usN.1,usN.2] at a7 <;>
  linarith only[a7,ai,ab,a9,hE,a8,hf,hr]
private theorem paid42 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (a9:0<=n₀) (ab:0<=n₁) (a8:0<=n₃) (hE:0<=E)
  (a7:0<=tau) (hf:0<=f) (hr:0<=r₄)
  (hh:0xf40d497ec1+996994*tau<=4000000*t+6262472*n₀+2989905*n₁-3477000*n₃+142418*f+157048*r₄-280163*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=ux3 q hq corner a9 ab a8 hE a7 hf hr bad
 linarith only[hc,hh,a7,hf,a8]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t) (hthi:t<=423126)
  (ab:0<=n₀) (ai:0<=n₁) (a9:0<=n₃) (hE:0<=E) (a8:0<=tau)
  (h01:t+2*(n₀+n₁)<=525066) (hEn3:E+n₃<=279039) (htau_le:tau<=t)
  (hf:0<=f) (hr:0<=r₄)
  (short39:1000*t+1300*(2*n₀+n₁)<=317102000+1197*n₃) (ev47:E+3*n₃ <=279039)
  (wide:2594*tau+2028*(n₀+n₁+E)+928*n₃<=862682580+488*f)
  (a7:0xf40d497ec1+996994*tau<=4000000*t+6262472*n₀+2989905*n₁-3477000*n₃+142418*f+157048*r₄-280163*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;omega
 ·unfold affineWeight;omega
 ·exact ⟨paid42 q hq 0 ab ai a9 hE a8 hf hr a7,
   paid42 q hq 1 ab ai a9 hE a8 hf hr a7,
   paid42 q hq 2 ab ai a9 hE a8 hf hr a7⟩
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q<=
   0x526f1e874dd20000*q-500000000*q-VSY q-YQG q:=by
 unfold VSY YQG
 simp only[priceBudget]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=279039)
  (smallOnes:count f.k 1<=262533)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (surplus:NativeSurplus f den marks):
  YNB u₀ u₁ q S P Az
   (0x526f1e874dd20000*q-500000000*q-VSY q-YQG q):=by
 have many: ∀ z∈S,A6430<=(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<=auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uoD f).card<=279039:=by
  rw[kMR]
  exact min_le_left _ _
 have qw':ubm Q' wY<=priceWeight:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=priceSeed q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<=wY:=d.message ▸ d.D.hPdeg
  have onF:Jsy (ubu f.F z) (P z)=0:=by
   rw[← d.message,← d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (ubm Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<=priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have eq:(uoD f).card<=(Az z ∩ uoD f).card+279039:=by omega
  have a7:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)<=(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[a7,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=> van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=> S \ E',fun _=> priceBudget q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
