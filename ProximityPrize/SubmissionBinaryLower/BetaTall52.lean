import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADd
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
  JrG 1048575 2472 5988 2473 =
   ![3059101,5041398448,0,5286281856912376,0x880803393340910e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem mS1:
  JrG 1048575 2472 5988 5989 =
   ![11752411,41818447282,0,0x9bc92107fcd576,0x9e26a7344b067934a,0,0,0]:=by
 apply udB 1048575 2472 5988 2473 1758 0 2472 0 2473 0 0 (by decide) _ _ mS0
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  JrG 1048575 2472 5988 8461 =
   ![14807803,62633306106,2519171528,0xe953b3a7b2eb92,0x1200fcb331e42b8ecc,0x108d4f24d74a6d492,18199126057544,3114326947880]:=by
 apply udB 1048575 2472 5988 5989 1236 1 2471 2 2471 2 (-2) (by decide) _ _ mS1
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem mC0:
  JrG 1048575 2471 5984 2472 =
   ![3056628,5035285192,0,5279871652558804,0x87cfb758f65e156e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem mC1:
  JrG 1048575 2471 5984 5984 =
   ![11736536,41729597140,0,0x9b746520d626ac,0x9db00f600f91275b2,0,0,0]:=by
 apply udB 1048575 2471 5984 2472 1756 0 2471 0 2472 0 0 (by decide) _ _ mC0
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem mC2:
  JrG 1048575 2471 5984 5985 =
   ![11739007,41744383604,0,0x9b827f19c5f667,0x9dc4a951bdeaa28d2,0,0,0]:=by
 rw[show (5985:ℕ)=5984+1 by decide,JrM,mC1]
 decide +kernel
private theorem mC3:
  JrG 1048575 2471 5984 8455 =
   ![14791927,62529170549,2516113665,0xe8f063f7342236,0x11f68bd0deaabc335a,0x10858760adcd203e8,18165709725735,3109285554375]:=by
 apply udB 1048575 2471 5984 5985 1235 1 2471 2 2469 2 (-2) (by decide) _ _ mC2
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:
  JrG 1048575 2471 5984 8456 =
   ![14791928,62529179004,2516116136,0xe8f06607a3f788,0x11f68c150b884a9a98,0x1085889f784460e66,18165730618040,3109291660216]:=by
 rw[show (8456:ℕ)=8455+1 by decide,JrM,mC3]
 decide +kernel
open ucT.Weighted udo
abbrev base:ℕ:=1952
abbrev slopeCap:ℕ:=2472
abbrev regularDepth:ℕ:=1072
abbrev threeDepth:ℕ:=650
abbrev finiteDepth:ℕ:=303
abbrev ordinateCap:ℕ:=5988
abbrev priceDegree:ℕ:=15876
abbrev priceWeight:ℕ:=17328281571
abbrev priceGap:ℕ:=226265999
abbrev auxSeed (q:ℕ):=668405797*q
abbrev priceSeed (q:ℕ):=668509621*q
abbrev priceBudget (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,865,11202096284,99,139,428186,8884517278,(if q=1 then 20084516410 else 35727855807),0,0⟩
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
  (wf:WF<=5666000) (three:nFinite<=45000) (hv:nThree<=93013)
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
  (full:nFinite<=fitFinite+45000) (wf:1048574<=WF)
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
  (if i∈uhD f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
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
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1952+r+t+b) k slopeCap<=l+2*r):
  (2*1952:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap<=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ uhD f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1))<=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈uhD f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)<=L i:=by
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
def ui7 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄->ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def SurplusAt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (YMB (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 3024 s 1072 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 303)) +
  Fintype.card (yR4 wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (YPr d)) <
 Fintype.card (yR4 wY (W f marks) s q T J d.natDegree (YPr d)) +
  (∑ i,Fintype.card (YMB (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 303) ui7)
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
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=3024/\missed f i marks=1072:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht|h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):missed f i marks=303:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht|h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J T:ℕ)
  (h: ∀ i,m i=3024):
  (∑ i,Fintype.card (ubo.Tests (m i) s 1072 J T)) =
   Fintype.card R*Fintype.card (ubo.Tests 3024 s 1072 J T):=by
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
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:Site46 (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (ukc f).card (uiB f).card (uh6 f).card):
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
    (∑ j,Fintype.card (ubo.Tests (primary f (r j) marks) s 1072 J (T+s*H))) +
    Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 303)) +
    Fintype.card (yR4 wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (YPr d)) <
   Fintype.card (yR4 wY (W f marks) s q T J d.natDegree (YPr d)) +
    (∑ i,Fintype.card (YMB (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 303) ui7):=by
  rw[uzc _ s J _ (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1072:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\1072=missed f i marks)\/(∃ j,e j=i/\303=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  ·have ab:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,ab⟩
   ·by_cases t:i∈uh6 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,ab⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,ab⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1072) (fun _=> 303) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (ubo.Tests 3024 s 1072 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 303)) +
  Jsu wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=Jsu wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (YMB (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 303) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (YPr d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (Jcl m 2472:ℤ)*(T+1)-q*JQS m 2472 -
  ((Jcl (m-k) 2471:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 2471)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1952 2
 let a:=primaryCost q T H 1952 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1952 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2602 3-c)+nReg*(primaryCost q T H 3024 2-c) +
  nFin*(primaryCost q T H 2255 2-c)+nSh*(primaryCost q T H 2255 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=primaryCost q T H 1952 2
 let a:=primaryCost q T H 1952 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1952 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2602 3-c else 0) +
    (if i∈regular f then primaryCost q T H 3024 2-c else 0) +
    (if i∈uiB f then primaryCost q T H 2255 2-c else 0) +
    (if i∈uno f then primaryCost q T H 2255 1-a else 0):=by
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
private theorem seed_delta (q T H m k:ℕ) (height:H<=T)
  (p:q*(2472+2*m)<=T+1) (c:q*(2471+2*(m-k))<=T-H+1):
  (Fintype.card (YMB m 2472 q T):ℤ)-Fintype.card (YMB (m-k) 2471 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 2472 q T p
 have b:=udb (m-k) 2471 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (YMB (primary f i marks) 2472 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (YMB (primary f i marks-f.k i) 2471 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<=T/\q*(2472+2*m)<=T+1/\q*(2471+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl|rfl<;>omega
 have eq (i:I):(Fintype.card (YMB (primary f i marks) 2472 q T):ℤ) -
   Fintype.card (YMB (primary f i marks-f.k i) 2471 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 303,((2472:ℤ)+2*i+1))=840825:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 303,((2472:ℤ)+2*i+1)*(3*(i:ℤ)+8460+5*i+1))=8167027357:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2472 8460 T H (fun _=> 303)):ℤ) -
   Fintype.card (ud7 (Fin n) 2472 8460 T H (fun _=> 303) (fun _=> 3))<=
   n*(2522475*((T:ℤ)+1)+8167027357*H):=by
 have single:
   (∑ i:Fin 303,(((ugH 2472 8460 T H i.val).card:ℤ)-(ugN 2472 8460 T H 3 i.val).card))<=
    2522475*((T:ℤ)+1)+8167027357*H:=by
  have ai:(∑ i∈Finset.range 303,((2472:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8460+5*(i:ℤ)+1)*H)) =
    2522475*((T:ℤ)+1)+8167027357*H:=by
   have ab:(∑ i∈Finset.range 303,((2472:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8460+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 303,((2472:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 303,((2472:ℤ)+2*i+1)*(3*(i:ℤ)+8460+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[ab,ufr,uf7];ring
  rw[← ai,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=8460+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2472:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2472 8460 T H (fun _=> 303)):ℤ) =
   (n:ℤ)*(∑ i:Fin 303,((ugH 2472 8460 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2472 8460 T H (fun _=> 303) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 303,((ugN 2472 8460 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 303,((2472:ℤ)+2*i+1)*(1*(i:ℤ)+8460+5*i+1))=7903825599:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2472 8460 T H (fun _=> 303)):ℤ) -
   Fintype.card (ud7 (Fin n) 2472 8460 T H (fun _=> 303) (fun _=> 1))<=
   n*(840825*((T:ℤ)+1)+7903825599*H):=by
 have single:
   (∑ i:Fin 303,(((ugH 2472 8460 T H i.val).card:ℤ)-(ugN 2472 8460 T H 1 i.val).card))<=
    840825*((T:ℤ)+1)+7903825599*H:=by
  have ai:(∑ i∈Finset.range 303,((2472:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8460+5*(i:ℤ)+1)*H)) =
    840825*((T:ℤ)+1)+7903825599*H:=by
   have ab:(∑ i∈Finset.range 303,((2472:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8460+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 303,((2472:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 303,((2472:ℤ)+2*i+1)*(1*(i:ℤ)+8460+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[ab,ufr,uza];ring
  rw[← ai,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=8460+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2472:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2472 8460 T H (fun _=> 303)):ℤ) =
   (n:ℤ)*(∑ i:Fin 303,((ugH 2472 8460 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2472 8460 T H (fun _=> 303) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 303,((ugN 2472 8460 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 2472 8460 T H (fun _=> 303)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 2472 8460 T H (fun _=> 303) ui7)<=
   n₁*(2522475*((T:ℤ)+1)+8167027357*H) +
   n₂*(840825*((T:ℤ)+1)+7903825599*H) +
   n₄*(840825*((T:ℤ)+1)+7903825599*H):=by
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
 10262111487-2144*(n₀+n₁+E)-844*n₃+606*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=668405797*q
 (W+1)*((T+1)*14807803-q*62633306106-h*2519171528) -
  (T+1)*0xe953b3a7b2eb92+q*0x1200fcb331e42b8ecc+h*0x108d4f24d74a6d492 -
  tau*((T+1)*2519171528-q*18199126057544-h*3114326947880)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=668405797*q
 (W-WF+2)*((T-H+1)*14791928-q*62529179004-h*2516116136) -
  (T-H+1)*0xe8f06607a3f788+q*0x11f68c150b884a9a98+h*0x1085889f784460e66 -
  tau*((T-H+1)*2516116136-q*18165730618040-h*3109291660216)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=668405797*q
 let c:=primaryCost q T H 1952 2
 let a:=primaryCost q T H 1952 1
 2097152*c+n₀*(primaryCost q T H 1952 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2602 3-c)+nReg*(primaryCost q T H 3024 2-c) +
  f*(primaryCost q T H 2255 1-a) +
  nReg*3734848*((T:ℤ)+2472*H+1)+f*(2522475*((T:ℤ)+1)+8167027357*H)-r₄*(1681650*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(5988+2472)+2472*tau<=affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(5988+2472-5)+2471*tau<=affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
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
  (exceptionalCount f) (uhD f).card (uh6 f).card tau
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
  1048575*(5988+2472)+2472*tau<=W/\1048575*(5984+2471)+2471*tau<=W-WF/\WF<=W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
  q*(5988+2472)+h*2472<=auxSeed q+1/\q*(5988+2472-5)+h*2471<=auxSeed q-H+1/\H<=auxSeed q:=by
 rcases hq with rfl|rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  JrJ 1048575 W 2472 q (auxSeed q) 5988 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (ab:WF<=W) (hH:H<=auxSeed q):
  JrJ 1048575 (W-WF) 2471 q (auxSeed q-H) 5984 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub ab,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,ab⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,ab.1⟩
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
  Jcl 1950 2471=5938112375/\JQS 1950 2471=0xc7be783dfe6:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  Jcl 1951 2471=5944837472/\JQS 1951 2471=0xc8058549de8:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  Jcl 1952 2471=5951566992/\JQS 1952 2471=0xc84ca3e4038:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  Jcl 1952 2472=5953473120/\JQS 1952 2472=0xc8676df08d8:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  Jcl 3022 2471=15863332087/\JQS 3022 2471=47034263175128:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  Jcl 3024 2472=15891840524/\JQS 3024 2472=47145570308102:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  Jcl 2602 2472=11310553875/\JQS 2602 2472=30600607867976:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  Jcl 2599 2471=11277751096/\JQS 2599 2471=30486050687234:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  Jcl 2255 2472=8201543240/\JQS 2255 2472=20458596993780:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  Jcl 2253 2471=8182772836/\JQS 2253 2471=20398148668219:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  Jcl 2254 2471=8190883855/\JQS 2254 2471=20423306861650:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] Jcl JQS in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=auxSeed q
  primaryCost q T H 2255 2-primaryCost q T H 1952 2 +
   (840825*((T:ℤ)+1)+7903825599*H)<=
  primaryCost q T H 2255 1-primaryCost q T H 1952 1 +
   (2522475*((T:ℤ)+1)+8167027357*H):=by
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
 have Hhi:H<=42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(ufl 1048575 wt 2472 q T 5988 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2471 q (T-H) 5984 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.Tests 3024 2472 1072 5988 (T+2472*H)):ℤ)
   = 3734848*((T:ℤ)+2472*H+1):=by
  rw[ubo.card_tests 3024 2472 1072 5988 _ (by decide) (by decide)]
  norm_num[uf4.JR5,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2472-1=2471 by decide,show 5988-4=5984 by decide,
  show 5988+2472=8460 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[ko6,Nat.cast_add] at positive
 rw[rr]
 rw[ko5,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def uos (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] Jcl JQS in
theorem ux3 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (al:0<=n₀) (ak:0<=n₁) (aj:0<=n₃) (hE:0<=E) (ai:0<=tau)
  (hf:0<=f) (hr:0<=r₄) (ab:uos q corner t n₀ n₁ n₃ E f r₄ tau<=0):
  -0xf974851da3+4000000*t+7203538*n₀+3563967*n₁-3925743*n₃-826267*tau+142488*f+909501*r₄-73212*E<=0:=by
 rcases hq with rfl|rfl<;>fin_cases corner <;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,
   usO.1,usO.2,usN.1,usN.2] at ab <;>
  linarith only[ab,al,ak,aj,hE,ai,hf,hr]
private theorem paid42 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (aj:0<=n₀) (ak:0<=n₁) (ai:0<=n₃) (hE:0<=E)
  (ab:0<=tau) (hf:0<=f) (hr:0<=r₄)
  (tauCap:tau<=423126) (fCap:f<=45000)
  (hh:4087036*262144+10000000+826267*tau<=4000000*t+7203538*n₀+3563967*n₁-3925743*n₃+142488*f+909501*r₄-73212*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=ux3 q hq corner aj ak ai hE ab hf hr bad
 linarith only[hc,hh,ab,hf,hr,hE,aj,ak,ai,tauCap,fCap]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t) (ak:t<=423126)
  (am:0<=n₀) (ao:0<=n₁) (al:0<=n₃) (hE:0<=E) (aj:0<=tau)
  (h01:t+2*(n₀+n₁)<=525066) (hEn3:E+n₃<=279039) (ab:tau<=t)
  (hf:0<=f) (hr:0<=r₄)
  (mid47:1000*t+1317*(n₀+n₁)<=320563000+1145*n₃) (ev47:E+3*n₃ <=279039)
  (sh69:1000*t+1278*(2*n₀+n₁)<=316179000+1210*n₃) (fCap:f<=45000)
  (short72:tau<=260000)
  (ai:4087036*262144+10000000+826267*tau<=4000000*t+7203538*n₀+3563967*n₁-3925743*n₃+142488*f+909501*r₄-73212*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;omega
 ·unfold affineWeight;omega
 ·exact ⟨paid42 q hq 0 am ao al hE aj hf hr (ab.trans ak) fCap ai,
   paid42 q hq 1 am ao al hE aj hf hr (ab.trans ak) fCap ai,
   paid42 q hq 2 am ao al hE aj hf hr (ab.trans ak) fCap ai⟩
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
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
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
  have eq:(uhD f).card<=(Az z ∩ uhD f).card+45000:=by omega
  have ab:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)<=(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[ab,hA,hbase]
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADd
end
section UnitBetaBase60
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L
private theorem a7 (k:ℕ) (a H ρ τ yₙ θ γ m p:ℤ)
  (an:0<=a) (Hn: -1<=H) (Hhigh:2<=k->0<=H) (τn:0<=τ)
  (yn:yₙ=(if 0<τ then 1 else 0)) (det:γ=a+2*ρ)
  (p_lower:m+ufX k<=2*p)
  (w_lower:5*m+uhx k<=2*θ)
  (tri:min (θ-m) p<=1+γ)
  (unique:a+3+yₙ+4*ρ-8*τ<a-4*m →
   a+3+yₙ+4*ρ-8*τ<1+H-2*m →
   ufX k<=a+3+yₙ+4*ρ-8*τ):
  (1<=k->0<=γ)/\ -1<=γ/\(0<=m->m<=2*γ+2-ufX k):=by
 have e:ufX k<=uhx k:=by
  simp only[ufX,uhx]
  split_ifs<;>omega
 have nonneg_m (hm:0<=m):m<=2*γ+2-ufX k:=by omega
 have neg_m (hm:m<0):ufX k<=a+3+yₙ+4*ρ-8*τ:=by
  have cA:ufX k<=a-4*m:=by
   unfold ufX
   split_ifs<;>omega
  have cB:ufX k<=1+H-2*m:=by
   unfold ufX
   split_ifs with hi pos
   ·have:=Hhigh hi;omega
   ·omega
   ·omega
  by_contra! low
  have:=unique (by omega) (by omega)
  omega
 refine ⟨?_,?_,nonneg_m⟩
 ·intro hk
  by_cases hm:0<=m
  ·have h:=nonneg_m hm
   unfold ufX at h
   split_ifs at h<;>omega
  ·have h:=neg_m (by omega)
   unfold ufX at h
   split_ifs at h<;>split_ifs at yn<;>omega
 ·by_cases hm:0<=m
  ·have h:=nonneg_m hm
   unfold ufX at h
   split_ifs at h<;>omega
  ·have h:=neg_m (by omega)
   unfold ufX at h
   split_ifs at h<;>split_ifs at yn<;>omega
private theorem a8 {m c p θ γ:ℤ} (hp:m+c<=2*p) (ht:min (θ-m) p<=1+γ):
  min ((m+c+1)/2) (θ-m)<=1+γ:=by
 omega
theorem kHs {D:ubN} {S:ubh D}
  {p q r:Fld[X]} (B:NativeFlatBetaData S p q r) (i:I) (small:D.k i<=4)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  ∃ liftY:Fld[X],liftY.derivative=0/\(X-C x)^8∣liftY-C (D.y i)/\
   planeValue S+planeMap liftY≠0/\
   BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x)
    (ord x (planeMap (D.gj 1)/planeMap Ndom))
    (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x)
    (q.rootMultiplicity x) (ord x B.rootK) (-ord x (planeValue S+planeMap liftY))/\
   (D.k i=3->2<=ord x (planeMap (D.gj 1)/planeMap Ndom))/\
   (D.k i=3->((D.gj 2).rootMultiplicity x:ℤ)=1 →
    0<= -ord x (planeValue S+planeMap liftY) →
    -ord x (planeValue S+planeMap liftY)<=2*ord x B.rootK-5)/\
   20*(-ord x B.R)<=7*((D.gj 2).rootMultiplicity x:ℤ)+16*(B.d.rootMultiplicity x:ℤ)+20/\
   (12*(-ord x B.R)<=4*((D.gj 2).rootMultiplicity x:ℤ)+9\/
    20*(-ord x B.R)+3*ord x (planeMap (D.gj 1)/planeMap Ndom)<=
     7*((D.gj 2).rootMultiplicity x:ℤ)+16*(B.d.rootMultiplicity x:ℤ)+10):=by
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
 have an:=D.ucc
 have md:=ue4.1
 have lc:=ue4.2.1
 have mder:M.derivative≠0:=by rw[md];exact C_ne_zero.mpr lc
 have mn:M≠0:=fun y=> mder (by rw[y,derivative_zero])
 have mOrder:M.rootMultiplicity x=1:=by
  have h:=(rootMultiplicity_pos mn).mpr (ujw i)
  have u:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x mder
  rw[md,rootMultiplicity_C] at u
  change 0<M.rootMultiplicity x at h
  clear * - u h;omega
 have ordM:ord x (planeMap M)=1:=by rw[ord_algebraMap,mOrder,Nat.cast_one]
 let v:=planeValue S
 obtain ⟨liftY,flat,jets,Ve,he,pne,rne⟩:=Jlg x (D.y i)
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
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
  ring
 have hn:h≠0:=fun y=>
  he (by simpa only [hf,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
 have pn:P≠0:=fun y=>
  pne (by simpa only [P,map_add,map_mul,map_zero] using congrArg planeMap y)
 have rn:rr≠0:=fun y=>
  rne (by simpa only [rr,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
 have dn:δ≠0:=fun y=> S.hp ((uhb _).mp y)
 have Vq:V=planeMap U/planeMap δ:=by
  have:=nz _ dn
  unfold V U v planeValue
  simp only[map_add,map_mul]
  change planeMap S.R/planeMap δ+planeMap liftY=_
  field_simp
 have un:U≠0:=fun y=> Ve (by rw[Vq,y,map_zero,zero_div])
 obtain ⟨cp,cr⟩:=kOc S i small p q r liftY flat jets un p2 q2 r2 pn rn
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
  rw[uo4 x bn mn,mOrder,Nat.cast_one]
 have hC:=(le_rootMultiplicity_iff hn).mpr (kBQ i small liftY jets)
 have hB:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 change 2*k-1<=h.rootMultiplicity x at hC
 change 2*k-3<=b.rootMultiplicity x at hB
 have Hhigh:2<=k->0<=H:=by rw[Hform];clear * - hB;omega
 have Hthree:k=3->2<=H:=by rw[Hform];clear * - hB;omega
 have c0:ufX k<=(h.rootMultiplicity x:ℤ):=by
  unfold ufX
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
 have cp':min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4))<=
   2*(P.rootMultiplicity x:ℤ)-m:=by
  change min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4))<=
   2*(P.rootMultiplicity x:ℤ)+ord x V at cp
  dsimp only[m];clear * - cp;omega
 have cr':min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2))<=2*θ-5*m:=by
  change min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2))<=
   2*(rr.rootMultiplicity x:ℤ)+ord x V at cr
  rw[ordR'] at cr
  dsimp only[m] at cr ⊢
  clear * - cr;omega
 have pContact:m+ufX k<=2*(P.rootMultiplicity x:ℤ):=by
  unfold ufX
  clear * - cp' hC;split_ifs<;>omega
 have rContact:5*m+uhx k<=2*θ:=by
  unfold uhx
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
 have tri:=(u44 x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
  (mul_ne_zero (nz _ mn) B.rootK_ne) knLine).1
 rw[ord_mul _ (nz _ qn) Ve,ord_mul _ (nz _ mn) B.rootK_ne,ordM,
  ord_algebraMap,ord_algebraMap] at tri
 have tri':min (θ-m) (P.rootMultiplicity x:ℤ)<=1+γ:=by
  dsimp only[θ,m,γ]
  clear * - tri;omega
 have ak:k=3->aa=1->0<=m->m<=2*γ-5:=by
  intro hk ha hm
  have al:(5:ℤ)<=(h.rootMultiplicity x:ℤ):=by clear * - hk hC;omega
  have aq:(3:ℤ)<=(b.rootMultiplicity x:ℤ):=by clear * - hk hB;omega
  have am:m+7<=2*(P.rootMultiplicity x:ℤ):=by clear * - cp' al ha hk;omega
  have ao:5*m+9<=2*θ:=by clear * - cr' aq al hk;omega
  clear * - tri' am ao hm;omega
 obtain ⟨gc,av,rootForm⟩:=B.rootK_form
 have gcne:gc≠0:=fun z=> lc (by rw[← av,z,zero_pow (by decide)])
 have gammaEq:γ=aa+2*ρ:=by
  unfold γ
  rw[rootForm,
   ord_mul _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne)),
   ord_pow _ (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne),
   ord_mul _ (nz _ (C_ne_zero.mpr gcne)) B.R_ne,
   ord_algebraMap,ord_algebraMap,rootMultiplicity_C]
  simp only[aa,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
 have srcEq:yₙ=(if 0<τ then 1 else 0):=by
  have cl:=Jg4 M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
   B.source_form B.source_derivative x
  by_cases hd:B.d.eval x=0
  ·have pos:=(rootMultiplicity_pos B.d_ne).mpr hd
   have vv:=((cl.1 hd).2.2 (ujw i))
   have tpos:0<τ:=by
    change (0:ℤ)<(B.d.rootMultiplicity x:ℤ)
    exact_mod_cast pos
   have y₁:yₙ=1:=by change ((B.source.rootMultiplicity x):ℤ)=1;rw[vv,Nat.cast_one]
   rw[y₁,ite_eq_left tpos]
  ·have ev:B.source.eval x≠0:=by
    rw[B.source_form,eval_add,eval_mul,eval_pow,eval_pow,ujw i,zero_mul,zero_add]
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
 let f₁:=xvp (udN D)/(planeMap B.e)^4
 have f₁n:f₁≠0:=div_ne_zero B.odd_ne (pow_ne_zero 4 (nz _ B.e_ne))
 have f₁ord:=congrArg (ord x) B.wronskian_form
 change ord x (planeMap q)=ord x (f₁*(planeMap B.d)^4) at f₁ord
 rw[ord_mul _ f₁n (pow_ne_zero 4 (nz _ B.d_ne)),ord_pow _ (nz _ B.d_ne),
  ord_algebraMap,ord_algebraMap] at f₁ord
 have fb:udN D=planeMap a*(planeMap b/planeMap M):=by
  unfold udN a b M
  rw[map_mul,mul_div_assoc]
 have ff:=congrArg (ord x) B.coefficient_form
 change ord x (planeMap (C (Ndom.coeff 1))*udN D) =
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
 have low (u:ℤ) (low:u91 u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)):
   ord x (planeMap h)=u:=by
  rw[← aone,← atwo,← athree] at low
  rcases low with ⟨rfl,e₁,e₂⟩|⟨rfl,e₁,e₂⟩|⟨rfl,e₁,e₂⟩
  ·rw[sum,u2Z x A₁n A₂n A₃n e₁ e₂]
  ·rw[sum,add_comm A₁ A₂,u2Z x A₂n A₁n A₃n e₁ e₂]
  ·rw[sum,show A₁+A₂+A₃=A₃+A₁+A₂ by ring,u2Z x A₃n A₁n A₂n e₁ e₂]
 have deriv (P:Fld[X]) (Pn:P≠0) (n:ℕ) (divides:(X-C x)^n*δ∣(P*U).derivative)
   (odd:(ord x (planeMap P*V)) % 2=1):(n:ℤ)<=ord x (planeMap P*V)-1:=by
  have der:=uq2 x (mul_ne_zero (nz _ Pn) Ve) odd
  have f:planeMap P*V=planeMap (P*U)/planeMap δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[f] at der ⊢
  have cb:=u8Q x (P*U) δ dn (uif _) n divides
  exact cb.elim (fun z=> (der.1 z).elim) (fun le=> by rw[der.2] at le;exact le)
 obtain ⟨dc,db,da⟩:=u0q S i small liftY flat jets
 have unique (u:ℤ) (least:u91 u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)):
   ufX k<=u/\((u-m) % 2=1->(uz6 k:ℤ)<=u-m-1):=by
  have mu:=low u least
  refine ⟨by rw[ord_algebraMap] at mu;clear * - mu c0;omega,?_⟩
  intro odd
  have prod:=ord_mul x (nz _ hn) Ve
  rw[mu] at prod
  have prod':ord x (planeMap h*V)=u-m:=by
   rw[prod];dsimp only[m];ring
  have nle:uz6 k<=2*k:=by unfold uz6;clear * - k;split_ifs<;>omega
  have cb:=deriv h hn (uz6 k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
   (by rw[prod'];exact odd)
  rw[prod'] at cb
  exact cb
 have aVOrder:ord x (planeMap a*V)=aa-m:=by
  rw[ord_mul x (nz _ an) Ve,ord_algebraMap];dsimp only[aa,m];ring
 have bVOrder:ord x (planeMap b*V)=1+H-m:=by
  rw[ord_mul x (nz _ bn) Ve,ord_algebraMap,Hform];dsimp only[m];ring
 have ap:aa-m<0->(aa-m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(aa-m) % 2=1:=by clear * - contra;omega
  have hh:=deriv a an (2*k-4) da (by rw[aVOrder];exact odd)
  rw[aVOrder] at hh;clear * - lt hh;omega
 have bp:1+H-m<0->(1+H-m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(1+H-m) % 2=1:=by clear * - contra;omega
  have hh:=deriv b bn (2*k-2) db (by rw[bVOrder];exact odd)
  rw[bVOrder] at hh;clear * - lt hh;omega
 have bh:2<=k->(1+H-m) % 2=1->2<=H-m:=by
  intro hi odd
  have hh:=deriv b bn (2*k-2) db (by rw[bVOrder];exact odd)
  rw[bVOrder] at hh;clear * - hi hh;omega
 have aaNon:0<=aa:=Int.natCast_nonneg _
 have τNon:0<=τ:=Int.natCast_nonneg _
 have θNon:0<=θ:=Int.natCast_nonneg _
 have ai: -1<=H:=by rw[Hform];clear * - Hform;omega
 have bounds:=a7 k aa H ρ τ yₙ θ γ m (P.rootMultiplicity x)
  aaNon ai Hhigh τNon srcEq gammaEq pContact rContact tri'
  (fun h₁ h₂=> (unique _ (Or.inr (Or.inr ⟨rfl,h₁,h₂⟩))).1)
 have signed:min ((m+ufX k+1)/2) (θ-m)<=1+γ:=
  a8 pContact tri'
 have source:planeMap B.source=planeMap M*(planeMap B.e)^8+(planeMap B.d)^8:=by
  simpa only [M,map_add,map_mul,map_pow] using congrArg planeMap B.source_form
 have full:planeMap h=planeMap a*V^4+planeMap b*V^2 +
   planeMap a*(planeMap M)^3*(planeMap M*(planeMap B.e)^8+(planeMap B.d)^8) *
    B.R^4/(planeMap B.d)^8:=by
  simpa only [A₁,A₂,A₃,source] using sum
 have co:ufX k<=ord x (planeMap h):=by rw[ord_algebraMap];exact c0
 have ab:12*(-ρ)<=4*aa+9\/20*(-ρ)+3*H<=7*aa+16*τ+10:=by
  have yo:0<=yₙ:=Int.natCast_nonneg _
  have wr:5*(-ord x V)+(uhx k-8*τ)<=ord x (planeMap a)+ord x (planeMap b)-1:=by
   rw[ord_algebraMap,ord_algebraMap]
   change 5*m+(uhx k-8*τ)<=aa+(b.rootMultiplicity x:ℤ)-1
   clear * - Hform rContact yo orderSum;omega
  have both:=ky8 x (planeMap a) (planeMap b) (planeMap h) V
   (planeMap M) (planeMap B.d) (planeMap B.e) B.R (ufX k) (uhx k-8*τ)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.R_ne ordM co full wr
  rw[ord_algebraMap,ord_algebraMap] at both
  change 4*(-ρ)+ufX k-3<=aa\/
   20*(-ρ)<=7*aa-3*((b.rootMultiplicity x:ℤ)-1)+10-2*(uhx k-8*τ) at both
  rw[← Hform] at both
  unfold ufX uhx at both
  clear * - both aaNon
  split_ifs at both <;> omega
 have poleBound (pole:ρ<0):20*(-ρ)<=7*aa+uqe k+16*τ:=by
  have yo:0<=yₙ:=Int.natCast_nonneg _
  have wr:5*(-ord x V)+(uhx k-8*τ)<=ord x (planeMap a)+ord x (planeMap b)-1:=by
   rw[ord_algebraMap,ord_algebraMap]
   change 5*m+(uhx k-8*τ)<=aa+(b.rootMultiplicity x:ℤ)-1
   clear * - Hform rContact yo orderSum;omega
  have both:=ky8 x (planeMap a) (planeMap b) (planeMap h) V
   (planeMap M) (planeMap B.d) (planeMap B.e) B.R (ufX k) (uhx k-8*τ)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.R_ne ordM co full wr
  rw[ord_algebraMap,ord_algebraMap] at both
  change 4*(-ρ)+ufX k-3<=aa\/
   20*(-ρ)<=7*aa-3*((b.rootMultiplicity x:ℤ)-1)+10-2*(uhx k-8*τ) at both
  rw[← Hform] at both
  unfold ufX uhx at both
  unfold uqe
  split_ifs at both ⊢ with high one
  ·have:=Hhigh high;clear * - this aaNon pole both τNon;omega
  ·clear * - ai aaNon pole both τNon;omega
  ·clear * - ai aaNon pole both τNon;omega
 have offRoot (aj:τ=0) (pole:ρ<0):20*(-ρ)<=7*aa+uqe k:=by
  simpa only[aj,mul_zero,add_zero] using poleBound pole
 have allRoot:20*(-ρ)<=7*aa+16*τ+20:=by
  by_cases p:ρ<0
  ·have b:=poleBound p
   have h:uqe k<=20:=by unfold uqe;split_ifs<;>decide
   clear * - h b;omega
  clear * - p aaNon τNon;omega
 exact ⟨liftY,flat,jets,Ve,
  ⟨aaNon,ai,Hhigh,τNon,srcEq,θNon,orderSum,gammaEq,
   bounds.1,bounds.2.1,bounds.2.2,signed,rContact,ap,bp,bh,unique,offRoot⟩,
  Hthree,ak,allRoot,ab⟩
theorem kHB {k:ℕ} {a H ρ τ yₙ θ γ m:ℤ}
  (B:BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk:k<=3)
  (ai:k=3->a=1/\0<ρ)
  (ak:k=3->2<=H)
  (aj:k=3->a=1->0<=m->m<=2*γ-5):
  0<=YQ7 k a ρ τ /\
  (k=0->1<=YQ7 k a ρ τ)/\
  (k=3->6<=YQ7 k a ρ τ)/\
  (τ=0->a % 2=1->1<=YQ7 k a ρ τ):=by
 have ha:=B.leading_nonnegative
 have hH:=B.middle_lower
 have hτ:=B.numerator_order
 have hy:=B.source_order
 have hθ:=B.wronskian_order
 have hγ:=B.determinant_order
 have hw:=B.middle_wronskian_contact
 unfold YQ7 YQ3 u6J
 by_cases hτ0:τ=0
 ·subst hτ0
  have hy0:yₙ=0:=by simpa using hy
  interval_cases k
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[uqe] at hp
    by_cases ha5:5<=a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[uqe] at hp
    by_cases ha5:5<=a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[uqe] at hp
    by_cases ha5:5<=a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·obtain ⟨al,hρp⟩:=ai rfl
   omega
 ·have hτp:0<τ:=by omega
  have am:yₙ=1:=by rw[hy,ite_eq_left hτp]
  have ab:=B.third_term_alternative
  rw[am] at ab hθ
  interval_cases k
  ·norm_num[ufX,uhx] at ab hw
   rcases ab with h1|h2|h3
   ·by_cases hm:0<=m
    ·have hp:=B.plane_pole hm
     norm_num[ufX] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·norm_num[ufX,uhx] at ab hw
   rcases ab with h1|h2|h3
   ·by_cases hm:0<=m
    ·have hp:=B.plane_pole hm
     norm_num[ufX] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·have hH0:0<=H:=B.middle_high (by omega)
   norm_num[ufX,uhx] at ab hw
   rcases ab with h1|h2|h3
   ·by_cases hm:0<=m
    ·have hp:=B.plane_pole hm
     norm_num[ufX] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·obtain ⟨al,hρp⟩:=ai rfl
   have hH2:2<=H:=ak rfl
   norm_num[ufX,uhx] at ab hw
   rcases ab with h1|h2|h3
   ·by_cases hm:0<=m
    ·have hp:=aj rfl al hm
     omega
    ·omega
   ·omega
   ·omega
theorem kHC {a H ρ τ yₙ θ γ m:ℤ}
  (B:BetaExteriorOrders a H ρ τ yₙ θ γ m)
  (ab:τ=0->ρ<0->YKP a H ρ yₙ):
  0<=YQ3 a ρ τ /\
  (τ=0->a % 2=1->1<=YQ3 a ρ τ)/\
  (0<τ->YQ3 a ρ τ=0->a % 2=1->ρ <= -2/\7<=a/\(4∣τ->19<=a)):=by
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
 have ai:=B.minimum_alternative
 unfold YQ3
 by_cases hτ0:τ=0
 ·subst hτ0
  refine ⟨?_,?_,fun h=> by omega⟩
  ·by_cases hρ:ρ<0
   ·rcases ab rfl hρ with h1|⟨_,h2⟩|⟨_,h3⟩<;>omega
   ·omega
  ·intro _ hodd
   by_cases hρ:ρ<0
   ·rcases ab rfl hρ with h1|⟨_,h2⟩|⟨_,h3⟩<;>omega
   ·omega
 ·have hτp:0<τ:=by omega
  have ak:yₙ=0:=B.source_unit_at_denominator_root hτp
  rw[ak] at hθ ai
  have ao:0<=8*a+20*ρ-8*τ:=by
   rcases ai with h1|h2|h3<;>omega
  refine ⟨ao,fun h=> by omega,?_⟩
  intro _ heq hodd
  have hcase1:2*τ-ρ<=m:=by
   rcases ai with h1|h2|h3
   ·exact h1
   ·omega
   ·omega
  have hm_eq:m=2*a+4*ρ:=by omega
  have ha_ge:m+1<=a:=by
   by_contra! hlt
   have hne:a≠m:=by omega
   have hpar:=B.leading_parity (by omega)
   omega
  have hρ_le:ρ <= -2:=by omega
  have am:7<=a:=by omega
  refine ⟨hρ_le,am,?_⟩
  rintro ⟨q,hq⟩
  by_cases hρ6:ρ <= -6
  ·omega
  ·interval_cases ρ<;>omega
abbrev kHr (D:ubN):ℤ:=(D.W_F:ℤ)-5242874
private theorem a9 {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (ab:S.M21≠0):
  let kd:=kTD S p0 ab
  1048576+(u90 data:ℚ)+4*data.e.natDegree =
   5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree/\
  ((D.gj 2).natDegree:ℚ)+2*(xdc data.R:ℚ) =
   S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree-2097152:=by
 have w:=YQp data p0 ab G.qNonzero G.pSquare G.qSquare G.rSquare
 dsimp only at w ⊢
 rw[ujX,show 2*S.p.natDegree/2=S.p.natDegree by omega,← S.uBRE] at w
 have qI:(q.natDegree:ℤ)=1048576+u90 data+4*data.e.natDegree:=data.degree_wronskian
 have qQ:=congrArg (fun x:ℤ=> (x:ℚ)) qI
 have qL:(q.natDegree:ℚ)+2*S.D1.natDegree =
   5*(S.p.natDegree:ℚ)+(kTD S p0 ab).K1.natDegree +
    (kTD S p0 ab).Lam1.natDegree:=by exact_mod_cast w.1
 have rL:=congrArg (fun x:ℤ=> (x:ℚ)) w.2
 have rQ:=congrArg (fun x:ℤ=> (x:ℚ)) data.degree_rootK
 push_cast at qQ rL rQ
 exact ⟨by linarith only[qQ,qL],by linarith only[rQ,rL]⟩
theorem kHv {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (aq:S.M21≠0):
  8*((D.gj 2).natDegree:ℤ)+20*xdc data.R +
   (data.source.natDegree:ℤ)-8*(data.e.natDegree:ℤ)<=8*kHr D-24/\
  ((D.gj 2).natDegree:ℤ)<=kHr D:=by
 let kd:=kTD S p0 aq
 obtain ⟨ak,al⟩:=a9 data G p0 aq
 have am:=data.degree_coefficient_source G.middle
 have ao:((D.gj 2).natDegree:ℚ)+(D.gj 1).natDegree-2097152 =
   2*(u90 data:ℚ)+data.source.natDegree:=by
  have:=congrArg (fun x:ℤ=> (x:ℚ)) am
  push_cast at this
  exact this
 have av:((D.gj 1).natDegree:ℚ)=2*(kd.K1.natDegree:ℚ)+kd.g2t.natDegree:=by
  exact_mod_cast kd.uCZI
 have ai:(D.ResY.natDegree:ℚ) =
   4*(S.D1.natDegree:ℚ)+8*(kd.Lam1.natDegree:ℚ) +
    10*(kd.M0s.natDegree:ℚ)+kd.g2t.natDegree:=by
  exact_mod_cast kd.uCZE
 have h5:5*wY<=D.W_F+1:=by
  have h:=D.hWF_lo
  change 5242875<=D.W_F+1 at h
  norm_num[wY]
  omega
 have h20:20*wY<=8*D.W_F:=by
  norm_num[wY] at h5 ⊢
  omega
 have aj:(D.ResY.natDegree:ℤ)<=8*(D.W_F:ℤ)-20*(wY:ℤ)+4+((D.gj 2).natDegree:ℤ):=by
  have h:=(Nat.cast_le (α:=ℤ)).mpr D.uAGZ
  simp only[Nat.cast_add,Nat.cast_sub h20,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h
 have ab:(D.ResY.natDegree:ℚ)<=8*(D.W_F:ℚ)-20971500+4+((D.gj 2).natDegree:ℚ):=by
  have:=(Int.cast_le (R:=ℚ)).mpr aj
  push_cast [show wY=1048575 by rfl] at this
  exact this
 have aw:8*((D.gj 2).natDegree:ℚ)+20*(xdc data.R:ℚ) +
   (data.source.natDegree:ℚ)-8*(data.e.natDegree:ℚ)<=
   8*((D.W_F:ℚ)-5242874)-24:=by
  change 1048576+(u90 data:ℚ)+4*data.e.natDegree =
   5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree at ak
  change ((D.gj 2).natDegree:ℚ)+2*(xdc data.R:ℚ) =
   S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree-2097152 at al
  linarith only[ak,al,ao,av,ai,ab]
 have hU:8*((D.gj 2).natDegree:ℤ)+20*xdc data.R +
   (data.source.natDegree:ℤ)-8*(data.e.natDegree:ℤ)<=8*kHr D-24:=by
  unfold kHr
  exact_mod_cast aw
 have hα:((D.gj 2).natDegree:ℤ)<=kHr D:=by
  have h:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5*1048575 at h
  unfold kHr
  have hlo:5242875<=D.W_F+1:=D.hWF_lo
  omega
 exact ⟨hU,hα⟩
noncomputable def uoo {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r):Finset L:=
 (Finset.univ:Finset I).map uh4 ∪
 YQ5 data ∪
 ((D.gj 2).map jK).roots.toFinset ∪
 ((data.source.map jK).roots.toFinset ∪ (q.map jK).roots.toFinset) ∪
 (ratModel (extend jK data.R)).num.roots.toFinset ∪
 (ratModel (extend jK data.R)).denom.roots.toFinset
theorem kHt {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r):
  let s:=uoo data
  (∑ x∈s,YPE D x)=((D.gj 2).natDegree:ℤ)/\
  (∑ x∈s,YQ6 data x)=xdc data.R/\
  (∑ x∈s,YPM data x)=262144+(data.e.natDegree:ℤ)/\
  (∑ x∈s,YQ2 data x)=(data.source.natDegree:ℤ)/\
  (∑ x∈s,YPE D x % 2)=((denominator (D.gj 2)).natDegree:ℤ):=by
 intro s
 have ab:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
 have ai:YQ5 data ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have ak:(ratModel (extend jK data.R)).num.roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inr hx)
 have aj:(ratModel (extend jK data.R)).denom.roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inr hx
 have aq:(∑ x∈s,YPE D x)=((D.gj 2).natDegree:ℤ):=by
  have h:=ujo ((D.gj 2).map jK) s ab
  rw[natDegree_map_eq_of_injective (jK).injective] at h
  simp only[YPE,← Nat.cast_sum]
  exact_mod_cast h
 have am:(∑ x∈s,YQ6 data x)=xdc data.R:=by
  have h:=ujp (extend jK data.R) s ak aj
  change (∑ x∈s,YQ6 data x)=xdc (extend jK data.R) at h
  rw[uec jK _ data.R_ne] at h
  exact h
 have hsum_τ:(∑ x∈s,YPM data x)=262144+(data.e.natDegree:ℤ):=by
  have hsub: ∑ x∈YQ5 data,YPM data x = ∑ x∈s,YPM data x:=by
   apply Finset.sum_subset ai
   intro x _ hnb
   have h0: ¬ 0<YPM data x:=fun hp=> hnb ((YQe data x).mpr hp)
   have hnn:0<=YPM data x:=by unfold YPM;exact Int.natCast_nonneg _
   omega
  rw[← hsub,YQo data]
  exact_mod_cast data.degree_d
 have ao:(∑ x∈s,YQ2 data x)=(data.source.natDegree:ℤ):=by
  have inside: (data.source.map jK).roots.toFinset ⊆ s:=by
   intro x hx
   simp only[s,uoo,Finset.mem_union]
   exact Or.inl (Or.inl (Or.inr (Or.inl hx)))
  have h:=ujo (data.source.map jK) s inside
  rw[natDegree_map_eq_of_injective (jK).injective] at h
  simp only[YQ2,← Nat.cast_sum]
  exact_mod_cast h
 have al:(∑ x∈s,YPE D x % 2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc s ab
  have av: ∀ x:L,YPE D x % 2=(((((D.gj 2).map jK).rootMultiplicity x % 2:ℕ):ℤ)):=by
   intro x
   unfold YPE
   exact (Int.natCast_emod _ 2).symm
  simp_rw[av]
  rw[← Nat.cast_sum,← h]
 exact ⟨aq,am,hsum_τ,ao,al⟩
theorem kHy {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (i:I):
  YQ2 data (uh4 i)=(data.source.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold YQ2
 rw[show uh4 i=jK (BinaryIRSProfile.domain i) from rfl,
  ← eq_rootMultiplicity_map (jK).injective]
theorem kHz {D:ubN} {S:ubh D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data):
  8*(∑ x∈uoo data,max 0 (YPM data x-(F.order:ℤ)))<=
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have ab:YQ5 data ⊆ uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have aj:(∑ x∈uoo data,max 0 (YPM data x-(F.order:ℤ))) =
   ∑ x∈YQ5 data,(YPM data x-(F.order:ℤ)):=by
  rw[← Finset.sum_subset ab]
  ·apply Finset.sum_congr rfl
   intro x hx
   have hpos:0<YPM data x:=(YQe data x).mp hx
   rcases F.u45 x with ⟨q,hq⟩
   have ai:(0:ℤ)<F.order:=by exact_mod_cast F.order_pos
   have hq1:1<=q:=by nlinarith
   have hge:(F.order:ℤ)<=YPM data x:=by nlinarith
   exact max_eq_right (by omega)
  ·intro x _ hnb
   have h0: ¬ 0<YPM data x:=fun hp=> hnb ((YQe data x).mpr hp)
   have hnn:0<=YPM data x:=by unfold YPM;exact Int.natCast_nonneg _
   have ai:(0:ℤ)<F.order:=by exact_mod_cast F.order_pos
   exact max_eq_left (by omega)
 rw[aj]
 have am:=F.uBlF
 have ai:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.order_pos
 have ak:(F.order:ℚ)≠0:=ne_of_gt ai
 have av:(0:ℚ)<8*(F.order:ℚ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left am av.le
 have aq:8*(F.order:ℚ)*(∑ x∈YQ5 data,((YPM data x:ℚ)/(F.order:ℚ)-1)) =
   8*(∑ x∈YQ5 data,((YPM data x:ℚ)-(F.order:ℚ))):=by
  rw[mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  field_simp[ak]
 have ao:8*(F.order:ℚ) *
   ((data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ))) =
   8*(data.e.natDegree:ℚ)+(data.source.natDegree:ℚ):=by
  field_simp[ak]
 rw[aq,ao] at hmul
 have al:(8*(∑ x∈YQ5 data,(YPM data x-(F.order:ℤ))):ℚ)<=
   (8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):ℚ):=by
  push_cast
  exact hmul
 exact_mod_cast al
theorem kHw {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (cap: ∀ i,D.k i<=3):
  (∑ x∈uoo data,YQ4 D x)<=kHr D-2:=by
 let s:=uoo data
 have eq (x:L):2*(((q.map jK).rootMultiplicity x):ℤ) =
   YPE D x+YQ4 D x-YQ2 data x+8*YPM data x:=by
  rcases YL1 data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    (fun i=> (cap i).trans (by decide)) x with
   ⟨i,hi,m,hm,row,shape⟩|⟨out,m,row,poles⟩
  ·exact row.wronskian_order
  ·exact row.wronskian_order
 have sum:=Finset.sum_congr (rfl:s=s) (fun x _=> eq x)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
  ← Finset.mul_sum,← Finset.mul_sum] at sum
 have deg:=uj9 (q.map jK) s
 rw[natDegree_map_eq_of_injective (jK).injective] at deg
 have bound:(∑ x∈s,(((q.map jK).rootMultiplicity x):ℤ))<=q.natDegree:=by exact_mod_cast deg
 have wr:(q.natDegree:ℤ)=1048576+u90 data+4*data.e.natDegree:=data.degree_wronskian
 unfold u90 at wr
 have cs:=data.degree_coefficient_source G.middle
 obtain ⟨ai,_,hsτ,ab,_⟩:=kHt data
 have e:=D.uh3 1
 change (D.gj 1).natDegree<=D.W_F+1-3145725 at e
 have w0:5242874<=D.W_F:=by have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;omega
 unfold s at sum bound
 unfold kHr
 have hi:((D.gj 1).natDegree:ℤ)+2<=(D.W_F:ℤ)-5242874+2097152:=by omega
 linarith only[sum,bound,wr,cs,ai,hsτ,ab,hi]
theorem kHD {D:ubN} {S:ubh D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h: ¬ F.j<=2):
  (8:ℤ)∣(F.order:ℤ):=by
 have hh:8∣F.order:=by
  unfold NativeRootLevel.order
  exact pow_dvd_pow 2 (show 3<=F.j by omega)
 exact_mod_cast hh
theorem kHx (i:I):
  Ndom≠0/\Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4
 have dn:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:Ndom≠0:=fun z=> dn (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
  (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (ujw i)
 exact ⟨nn,by omega⟩
theorem kHu {D:ubN} (i:I) (bn:D.gj 1≠0)
  (hi:1<=ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom)):
  2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
 obtain ⟨mn,ms⟩:=kHx i
 have nz (P:Fld[X]) (hn:P≠0):planeMap P≠0:=
  fun y=> hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
 rw[ord_div _ (nz _ bn) (nz _ mn),ord_algebraMap,ord_algebraMap,ms,Nat.cast_one] at hi
 omega
end ProximityPrize.SubmissionBinaryLower.ufn
end
end UnitBetaBase60
