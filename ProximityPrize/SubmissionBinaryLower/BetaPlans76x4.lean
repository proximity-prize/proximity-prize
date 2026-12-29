import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x3
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.CutSumF
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076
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
open uzs
private theorem wgt:
 affineMoments 1048575 3172 6102 3173=![5035551,10648511848,0,0x27ab329e72e7e4,0x170adda331d6dadc5,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgm:
 affineMoments 1048575 3172 6102 6103=![14330976,53756046018,0,0xc841b17c1437fa,0xd2e895f6e431146a3,0,0,0]:=by
 apply udB 1048575 3172 6102 3173 1465 0 3172 0 3173 0 (0) (by decide) _ _ wgt
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgq:
 affineMoments 1048575 3172 6102 9275=![19361768,89775679330,5321740528,94136502250529588,0x1c005038c128689c1e,0x25363974ab1acfcff,40914873501736,8441612799880]:=by
 apply udB 1048575 3172 6102 6103 1586 1 3171 2 3171 2 (-2) (by decide) _ _ wgm
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
 affineMoments 1048575 3172 6102 9275=![19361768,89775679330,5321740528,94136502250529588,0x1c005038c128689c1e,0x25363974ab1acfcff,40914873501736,8441612799880]:=
 wgq
private theorem wgp:
 affineMoments 1048575 3171 6098 3172=![5032378,10638447092,0,0x27a19968194512,0x17036ebcdaec83bbd,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgl:
 affineMoments 1048575 3171 6098 6098=![14312187,53645722634,0,0xc7d87b19350fcd,0xd2500a15bf4ea493d,0,0,0]:=by
 apply udB 1048575 3171 6098 3172 1463 0 3171 0 3172 0 (0) (by decide) _ _ wgp
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgs:
 affineMoments 1048575 3171 6098 6099=![14315358,53665059392,0,0xc7eaebfb2150a4,0xd26b7e641828aca9b,0,0,0]:=by
 rw[show (6099:ℕ)=6098+1 by decide,momentsNext,wgl]
 decide +kernel
private theorem wgn:
 affineMoments 1048575 3171 6098 9269=![19342978,89640192717,5316706565,93994434414772431,0x1bf189cb1bebe337de,0x2527a44493c080cfd,40852240927745,8430964294375]:=by
 apply udB 1048575 3171 6098 6099 1585 1 3171 2 3169 2 (-2) (by decide) _ _ wgs
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wkK:
 affineMoments 1048575 3171 6098 9270=![19342979,89640201986,5316709736,93994444134010935,0x1bf18a1d0b1493c866,0x2527a6051019e2235,40852270319744,8430974349616]:=by
 rw[show (9270:ℕ)=9269+1 by decide,momentsNext,wgn]
 decide +kernel
theorem ufa:
 affineMoments 1048575 3171 6098 9270=![19342979,89640201986,5316709736,93994444134010935,0x1bf18a1d0b1493c866,0x2527a6051019e2235,40852270319744,8430974349616]:=
 wkK
open ucT.Weighted udo
noncomputable abbrev base:ℕ:=1863
noncomputable abbrev wcg:ℕ:=3172
noncomputable abbrev regularDepth:ℕ:=1311
noncomputable abbrev wcd:ℕ:=937
noncomputable abbrev wcb:ℕ:=130
abbrev wcK:ℕ:=6102
abbrev wdh:ℕ:=18790
abbrev wcC:ℕ:=20351426519
abbrev wcU:ℕ:=160679999
abbrev wcj (q:ℕ):=939954482*q
abbrev wcS (q:ℕ):=940087706*q
abbrev wcB (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,614,11037986331,118,193,427972,6317883447,(if q=1 then 17353772626 else 31549690921),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance base wdh wcC wcU q (wcS q)
  (wcB q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
 wcj q+wcg*H<=wcS q:=by
 simp only[wcj,wcg,wcS]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
 (wf:WF<=5669874) (three:nFinite<=45000) (hv:nThree<=95320)
 (raw:W+2*regularDepth*nReg<=sourceWeight nReg nThree nFinite+wcg*(WF-1048574)):
 W<=wcC:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left wcg (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1<=2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,wcd,wcb,wcg,wcC] at raw' ⊢
 omega
theorem ufv (W WF nReg nThree nFinite fits fitFinite:ℕ)
 (G lineSum charge:ℤ)
 (raw:W+2*regularDepth*nReg<=sourceWeight nReg nThree nFinite+wcg*(WF-1048574))
 (wf:1048574<=WF)
 (credit:(wcg:ℤ)*G+2*(wcb:ℤ)*((nFinite:ℤ)-fitFinite)<=wcU+1) (rootGap:G=(WF:ℤ)-1048574-charge)
 (order:(2*base:ℤ)*fits+2*wcd*nThree+2*wcb*fitFinite+wcg*charge<=lineSum):
 (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<=wcU:=by
 have sp:1<=2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite):=by
  simp only[base,A6430,regularDepth,wcd,wcb]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,wcd,wcb,wcg,wcU] at raw order credit ⊢
 omega
open uld (finiteOnes zvn)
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
noncomputable def primary {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then wcd else 0) +
  (if i∈uhD f then wcb else 0)
noncomputable def missed {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then wcb else 0)
noncomputable def W {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
 (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<=A.card):
 sourceWeight R.card B.card F.card <
  ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
   (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
   else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0)):=by
 have h (i:J):
  (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
   (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
   else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0)))=
  ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
   (if i∈B then 2*wcd else 0)+(if i∈F then 2*wcb else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=>hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,wcd,wcb]
 dsimp only[A6430] at many
 omega
theorem upI {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
 three f ⊆ Az:=by
 intro i hi
 rw[<- d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<=Az.card):
 W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
 (eq:resultantOrder (1863+r+t+b) k wcg<=l+2*r):
 (2*1863:ℤ)+2*t+2*b+wcg*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[resultantOrder,wcg] at eq ⊢<;>omega
theorem wem {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
 {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
 (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) wcg<=
  L i+(if i∈regular f then 2*regularDepth else 0)):
 (2*base:ℤ)*Az.card+2*wcd*(three f).card +
  2*wcb*(Az ∩ uhD f).card+wcg*(∑ i∈Az,(2*(f.k i:ℤ)-1))<=
  ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
  (2*base:ℤ)+(if i∈three f then (2*wcd:ℤ) else 0) +
   (if i∈uhD f then (2*wcb:ℤ) else 0)+wcg*(2*(f.k i:ℤ)-1)<=L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then wcd else 0) (if i∈uhD f then wcb else 0)
   (L i) (cap i) (by simpa only [primary,base,wcg,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,wcg,regularDepth,wcd,wcb,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<- Finset.sum_filter,<- Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <- Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
noncomputable abbrev wcN (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:wcN n₁ n₂ n₄->ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def wdi {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
 (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3174 s 1311 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130) ui7)
def wcy {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 wdi f d wcg wcK (wcj q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
 ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
 (i:I) (hit:i∈regular f):f.k i=2/\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=3174/\missed f i marks=1311:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
 (i:I) (hit:i∈uhD f):missed f i marks=130:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,wcb]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J q T:ℕ)
 (h: ∀ i,m i=3174):
 (∑ i,Fintype.card (ubo.TightTests (m i) s 1311 J q T))=
  Fintype.card R*Fintype.card (ubo.TightTests 3174 s 1311 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I) (hi:i∈wel f):
 ∃ L:Fibre K,L≠0/\Bounds L 0 3 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
   (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=zze f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (s J T H:ℕ) (hs:1<=s) (hH:H<=T) (room:4<=J+s)
 (height:mixed q f.F<=H) (wf:wY-1<=f.WF) (surplus:wdi f d s J T H marks):
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s/\
  E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q wY+2*regularDepth*(regular f).card<=W f marks+s*(f.WF-(wY-1))/\
  (∀ i,resultantOrder (primary f i marks) (f.k i) s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
   (if i∈regular f then 2*regularDepth else 0))/\
  ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0->
   (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)->
   W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks)->
   BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:wcN (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:wcN (ukc f).card (uiB f).card (uh6 f).card):
  ∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (ui7 i) H/\
   (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
    (X:Fibre K)^r*L:=by
  cases i with
  | inl a=>exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=>cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=zzc f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=>exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
   (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 1311 J q (T+s*H))) +
   Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130)) +
   Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
   (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
   Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130) ui7):=by
  rw[uzc _ s J q _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1311:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
  (∃ j,r j=i/\1311=missed f i marks)\/(∃ j,e j=i/\130=missed f i marks):=by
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
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=zTn (W:=W f marks)
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=>primary f i marks) (fun i=>missed f i marks)
  (fun _=>1311) (fun _=>130) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (1:K[X]) one_ne_zero (fun _=>by simp) 0 (W f marks) (by simp)
  (by intro u h₁ h₂;simp) (by
   intro i
   cases i with
   | inl a=>exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1)
  (by
   have empty:Fintype.card (uwS 0 J s (T+s*H) (1:K[X]).natDegree)=0:=
    Fintype.card_eq_zero_iff.mpr ⟨fun y=>Fin.elim0 y.1⟩
   simpa only[empty,add_zero] using budget)
 rw[Fintype.card_fin] at loss
 refine ⟨Q,E,qn,qd,loss,seed,wt,ord,?_⟩
 intro z hz P fits hp hf hit load
 exact van z hz P fits hp hf hit isCoprime_one_left load
noncomputable def uo2 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=wcg
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3174 s 1311 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
 (f:Model u₀ u₁ q) (d:K[X][X]):
 wcy f d marks↔
  0 < uo2 f d.natDegree (seedDegree d) wcK (wcj q) marks:=by
 unfold wcy wdi uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def wca (q T H m k:ℕ):ℤ:=
 (rankKerD m 3172:ℤ)*(T+1)-q*localMoment m 3172 -
  ((rankKerD (m-k) 3171:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3171)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=wca q T H 1863 2
 let a:=wca q T H 1863 1
 2097152*c+(n₀:ℤ)*(wca q T H 1863 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2800 3-c)+nReg*(wca q T H 3174 2-c) +
  nFin*(wca q T H 1993 2-c)+nSh*(wca q T H 1993 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
 (cap: ∀ i,f.k i<=3):
 (∑ i,wca q T H (primary f i marks) (f.k i))=
  groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
   (regular f).card (uiB f).card (uno f).card:=by
 let c:=wca q T H 1863 2
 let a:=wca q T H 1863 1
 have term (i:I):
  wca q T H (primary f i marks) (f.k i)=
  c+(if f.k i=0 then wca q T H 1863 0-c else 0) +
   (if f.k i=1 then a-c else 0)+(if f.k i=3 then wca q T H 2800 3-c else 0) +
   (if i∈regular f then wca q T H 3174 2-c else 0) +
   (if i∈uiB f then wca q T H 1993 2-c else 0) +
   (if i∈uno f then wca q T H 1993 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=>(by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,wcb]
  by_cases sh:i∈uno f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,wcb]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,regularDepth,wcd] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem wd3 (q T H m k:ℕ) (height:H<=T)
 (p:q*(3172+2*m)<=T+1) (c:q*(3171+2*(m-k))<=T-H+1):
 (Fintype.card (Seeds m 3172 q T):ℤ)-Fintype.card (Seeds (m-k) 3171 q (T-H))=
  wca q T H m k:=by
 have a:=udb m 3172 q T p
 have b:=udb (m-k) 3171 q (T-H) c
 unfold wca
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
 let T:=wcj q
 ((∑ i,Fintype.card (Seeds (primary f i marks) 3172 q T):ℕ):ℤ) -
  ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 3171 q (T-H)):ℕ):ℤ)=
  groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
   (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
  H<=T/\q*(3172+2*m)<=T+1/\q*(3171+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 3172 q T):ℤ) -
  Fintype.card (Seeds (primary f i marks-f.k i) 3171 q (T-H))=
  wca q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact wd3 q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1))=429260:=by
 decide +kernel
private theorem uf7:
 (∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*(i:ℤ)+9274+5*i+1))=4205813820:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=>130)):ℤ) -
  Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=>130) (fun _=>3))<=
  n*(1287780*((T:ℤ)+1)+4205813820*H):=by
 have single:
  (∑ i:Fin 130,(((ugH 3172 9274 T H i.val).card:ℤ)-(ugN 3172 9274 T H 3 i.val).card))<=
   1287780*((T:ℤ)+1)+4205813820*H:=by
  have hsum:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H))=
   1287780*((T:ℤ)+1)+4205813820*H:=by
   have hsplit:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H))=
    (3*((T:ℤ)+1))*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*(i:ℤ)+9274+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=9274+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((3172:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=>130)):ℤ)=
  (n:ℤ)*(∑ i:Fin 130,((ugH 3172 9274 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=>130) (fun _=>3)):ℤ)=
  (n:ℤ)*(∑ i:Fin 130,((ugN 3172 9274 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
 (∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*(i:ℤ)+9274+5*i+1))=4149706990:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=>130)):ℤ) -
  Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=>130) (fun _=>1))<=
  n*(429260*((T:ℤ)+1)+4149706990*H):=by
 have single:
  (∑ i:Fin 130,(((ugH 3172 9274 T H i.val).card:ℤ)-(ugN 3172 9274 T H 1 i.val).card))<=
   429260*((T:ℤ)+1)+4149706990*H:=by
  have hsum:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H))=
   429260*((T:ℤ)+1)+4149706990*H:=by
   have hsplit:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H))=
    (1*((T:ℤ)+1))*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*(i:ℤ)+9274+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=9274+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((3172:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=>130)):ℤ)=
  (n:ℤ)*(∑ i:Fin 130,((ugH 3172 9274 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=>130) (fun _=>1)):ℤ)=
  (n:ℤ)*(∑ i:Fin 130,((ugN 3172 9274 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (wcN n₁ n₂ n₄) 3172 9274 T H (fun _=>130)):ℤ) -
  Fintype.card (ud7 (wcN n₁ n₂ n₄) 3172 9274 T H (fun _=>130) ui7)<=
  n₁*(1287780*((T:ℤ)+1)+4205813820*H) +
  n₂*(429260*((T:ℤ)+1)+4149706990*H) +
  n₄*(429260*((T:ℤ)+1)+4149706990*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=>rhs;rw[Fintype.card_sigma]
 conv_lhs=>lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[wcN,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 11001065783-2622*(n₀+n₁+E)+(-748)*n₃+260*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=939954482*q
 (W+1)*((T+1)*19361768-q*89775679330-h*5321740528) -
  (T+1)*94136502250529588+q*0x1c005038c128689c1e+h*0x25363974ab1acfcff -
  tau*((T+1)*5321740528-q*40914873501736-h*8441612799880)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=939954482*q
 (W-WF+2)*((T-H+1)*19342979-q*89640201986-h*5316709736) -
  (T-H+1)*93994444134010935+q*0x1bf18a1d0b1493c866+h*0x2527a6051019e2235 -
  tau*((T-H+1)*5316709736-q*40852270319744-h*8430974349616)
def wcu (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=939954482*q
 let c:=wca q T H 1863 2
 let a:=wca q T H 1863 1
 2097152*c+n₀*(wca q T H 1863 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2800 3-c)+nReg*(wca q T H 3174 2-c) +
  f*(wca q T H 1993 1-a) +
  nReg*(5554707*((T:ℤ)+3172*H+1)-92232534784*q)+f*(1287780*((T:ℤ)+1)+4205813820*H)-r₄*(858520*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*wcu q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def wct (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(6102+3172)+3172*tau<=affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(6102+3172-5)+3171*tau<=affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
 (_lo:5*q<=H) (hi:H<=42*q) (seed:h+5*q<=H)
 (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:wct q t n₀ n₁ n₃ E f r₄ tau):
 0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau=
  (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
  ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
  h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart wcu wca
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def wc4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 wct q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (uhD f).card (uh6 f).card tau
private theorem uf1 (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
 (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1<=2*(base*A6430+(regularDepth*r+wcd*n₃)+wcb*f):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,wcd,wcb]
 omega
private theorem uzg (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
 (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
 (pass:wct q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
 1048575*(6102+3172)+3172*tau<=W/\1048575*(6098+3171)+3171*tau<=W-WF/\WF<=W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem wen (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
 q*(6102+3172)+h*3172<=wcj q+1/\q*(6102+3172-5)+h*3171<=wcj q-H+1/\H<=wcj q:=by
 rcases hq with rfl | rfl<;>simp only[wcj]<;>omega
private theorem upv (q h W tau:ℕ):
 rectangleDimension 1048575 W 3172 q (wcj q) 6102 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,wcj]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<=W) (hH:H<=wcj q):
 rectangleDimension 1048575 (W-WF) 3171 q (wcj q-H) 6098 tau h 2=
  cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,wcj,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 (cap: ∀ i,f.k i<=3):
 count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
 (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
 (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
 sourcePart q h W tau-cofactorPart q H h W WF tau-2*wcu q H n₀ n₁ n₃ nReg f r₄=
  rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
 rankKerD 1861 3171=6569985072/\localMoment 1861 3171=0xf7c6ec9eddb:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
 rankKerD 1862 3171=6577623927/\localMoment 1862 3171=0xf81ec489c82:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcG:
 rankKerD 1863 3171=6585267816/\localMoment 1863 3171=0xf876b179e42:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcr:
 rankKerD 1863 3172=6587004132/\localMoment 1863 3172=0xf8933d6d2a2:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
 rankKerD 3172 3171=21281926562/\localMoment 3172 3171=71705793011853:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcP:
 rankKerD 3174 3172=21317165899/\localMoment 3174 3172=71860166245727:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
 rankKerD 2800 3172=16101268400/\localMoment 2800 3172=50633232481300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
 rankKerD 2797 3171=16058964312/\localMoment 2797 3171=50463851452353:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
 rankKerD 1993 3172=7624199577/\localMoment 1993 3172=20343725052384:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
 rankKerD 1991 3171=7605604072/\localMoment 1991 3171=20281666273506:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
 rankKerD 1992 3171=7613905732/\localMoment 1992 3171=20308213056918:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
 let T:=wcj q
 wca q T H 1993 2-wca q T H 1863 2 +
  (429260*((T:ℤ)+1)+4149706990*H)<=
 wca q T H 1993 1-wca q T H 1863 1 +
  (1287780*((T:ℤ)+1)+4205813820*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[wcj,wca,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,wcr.1,wcr.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
 (wfLo:5242874<=f.WF) (height:mixed q f.F<=42*q)
 (cap: ∀ i,f.k i<=3)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (pass:wc4 f d.natDegree marks):wcy f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=wcj q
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
 obtain ⟨sT,cT,hT⟩:=wen q H h hq Hhi seed
 have src:=(ufl 1048575 wt 3172 q T 6102 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 3171 q (T-H) 6098 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 3174 3172 1311 6102 q (T+3172*H)):ℤ)
  =5554707*((T:ℤ)+3172*H+1)-92232534784*q:=by
  have rcpt:=ubo.uvV 3174 3172 1311 6102 q (T+3172*H) (by decide) (by decide) (by
   dsimp [T,wcj]
   rcases hq with rfl|rfl<;>omega)
  rw[show ubo.usd 3174 3172 1311 6102=553395208704 by decide] at rcpt
  zify at rcpt
  omega
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[wcg,wcK,show wY=1048575 from rfl,
  show 3172-1=3171 by decide,show 6102-4=6098 by decide,
  show 6102+3172=9274 by decide,Nat.cast_add,Nat.cast_mul]
 unfold wcu at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,wcj] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,wcj] at deepBound
 rw[zJu,Nat.cast_add] at positive
 rw[rr]
 rw[zLU,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
attribute [local irreducible] rankKerD localMoment in
theorem passQ1 (q:ℕ) (hq:q=1\/q=2) {t n m v E f r z:ℤ}
 (hn:0<=n) (hE:0<=E) (hf:0<=f) (hr:0<=r) (hgeo:2097176+16*v+E<=8*t+12*n+7*m)
 (hno:1000000*t+2284487*n+1142110*m-1125920*v-108072*z<=284669999999) (hgl:265920<=t+4*n+2*m-2*v)
 (heh:E<=8000) (hinvoice:37749088<=136*t+211*n+109*m-96*v-8*E-35*z):
 wct q t n m v E f r z:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;linarith only[hn,hf,hgeo,hno,hgl,heh,hinvoice]
 ·unfold affineWeight;linarith only[hn,hf,hgeo,hno,hgl,heh,hinvoice]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2] <;>
  linarith only[hn,hE,hf,hr,hgeo,hno,hgl,hinvoice]
attribute [local irreducible] rankKerD localMoment in
theorem passQ2 (q:ℕ) (hq:q=1\/q=2) {t n m v E f r z:ℤ}
 (hn:0<=n) (hm:0<=m) (hv:0<=v) (hE:0<=E) (hf:0<=f) (hr:0<=r) (hz:0<=z)
 (hno:1000000*t+2284487*n+1142110*m-1125920*v-108072*z<=284669999999) (hgl:265920<=t+4*n+2*m-2*v)
 (hgh:t+4*n+2*m-2*v<=285920) (hinvoice:57147908<=218*t+314*n+157*m-230*v-26*E-56*z):
 wct q t n m v E f r z:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;linarith only[hn,hm,hE,hf,hno,hgl,hinvoice]
 ·unfold affineWeight;linarith only[hn,hm,hE,hf,hno,hgl,hinvoice]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2] <;>
  linarith only[hn,hv,hE,hf,hr,hz,hgh,hinvoice]
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
 2097152*(42*q)+wcB q<=
  0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q:=by
 unfold escapeReserve wcl
 simp only[wcB]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669874)
 (height:mixed q f.F<=42*q)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285962)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (credit: ∀ z∈S,(wcg:ℤ)*G_val f.WF f.k (Az z)+
  2*(wcb:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=wcU+1)
 (surplus:wcy f den marks):
 FamilyPayment u₀ u₁ q S P Az
  (0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q):=by
 have many: ∀ z∈S,A6430<=(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<=wcj q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  wcg wcK (wcj q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<=wcC:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=wcS q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<=wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- d.message,<- d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
  (ubm Q' wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<=wcU:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' wf (credit z hz) ch
   (wem (marks:=marks) forced cap
    (fun i=>lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)<=(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (wcB q):=
  SliceTicket.lineOrder Q' base wdh (wcS q) wcC wcU (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=>S \ E',fun _=>wcB q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376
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
open uzs
private theorem wgt:
 affineMoments 1048575 3104 6274 3105=![4822065,9978459840,0,0x252c2fefdb2de0,0x152131ef92d1ff878,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgm:
 affineMoments 1048575 3104 6274 6275=![14663330,56129072850,0,0xd118c923f4f1ce,0xe175e66c09817a6a4,0,0,0]:=by
 apply udB 1048575 3104 6274 3105 1585 0 3104 0 3105 0 (0) (by decide) _ _ wgt
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgq:
 affineMoments 1048575 3104 6274 9379=![19480738,91340311858,4986821216,95777137277265598,0x1cde09eeeccd9ebb8c,0x237eedd5b84f83308,39028111349024,7740795039840]:=by
 apply udB 1048575 3104 6274 6275 1552 1 3103 2 3103 2 (-2) (by decide) _ _ wgm
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
 affineMoments 1048575 3104 6274 9379=![19480738,91340311858,4986821216,95777137277265598,0x1cde09eeeccd9ebb8c,0x237eedd5b84f83308,39028111349024,7740795039840]:=
 wgq
private theorem wgp:
 affineMoments 1048575 3103 6270 3104=![4818960,9968821920,0,0x2522feeeb7c610,0x151a3accb5fd53e78,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgl:
 affineMoments 1048575 3103 6270 6270=![14644641,56016876718,0,0xd0adc98a6a6993,0xe0d6ebe20e05a8c52,0,0,0]:=by
 apply udB 1048575 3103 6270 3104 1583 0 3103 0 3104 0 (0) (by decide) _ _ wgp
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgs:
 affineMoments 1048575 3103 6270 6271=![14647744,56036332528,0,0xd0c0577d181a80,0xe0f352ebe9a6dd8f8,0,0,0]:=by
 rw[show (6271:ℕ)=6270+1 by decide,momentsNext,wgl]
 decide +kernel
private theorem wgn:
 affineMoments 1048575 3103 6270 9373=![19462048,91204019313,4982000705,95634224360627007,0x1ccefaad3a7ce72616,0x2370ec996cdbc071c,38967961006557,7730816586207]:=by
 apply udB 1048575 3103 6270 6271 1551 1 3103 2 3101 2 (-2) (by decide) _ _ wgs
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wkK:
 affineMoments 1048575 3103 6270 9374=![19462049,91204028686,4982003808,95634234188917379,0x1ccefb0102fa7ed2ca,0x2370ee5537b9d5058,38967990090976,7730826214816]:=by
 rw[show (9374:ℕ)=9373+1 by decide,momentsNext,wgn]
 decide +kernel
theorem ufa:
 affineMoments 1048575 3103 6270 9374=![19462049,91204028686,4982003808,95634234188917379,0x1ccefb0102fa7ed2ca,0x2370ee5537b9d5058,38967990090976,7730826214816]:=
 wkK
open ucT.Weighted udo
noncomputable abbrev base:ℕ:=1959
noncomputable abbrev wcg:ℕ:=3104
noncomputable abbrev regularDepth:ℕ:=1145
noncomputable abbrev wcd:ℕ:=584
noncomputable abbrev wcb:ℕ:=83
abbrev wcK:ℕ:=6274
abbrev wdh:ℕ:=18690
abbrev wcC:ℕ:=20249186279
abbrev wcU:ℕ:=162669999
abbrev wcj (q:ℕ):=928496512*q
abbrev wcS (q:ℕ):=928626880*q
abbrev wcB (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,622,10710241924,121,191,427974,6395864496,(if q=1 then 17104009268 else 31011173486),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance base wdh wcC wcU q (wcS q)
  (wcB q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
 wcj q+wcg*H<=wcS q:=by
 simp only[wcj,wcg,wcS]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
 (wf:WF<=5669874) (three:nFinite<=45000) (hv:nThree<=95320)
 (raw:W+2*regularDepth*nReg<=sourceWeight nReg nThree nFinite+wcg*(WF-1048574)):
 W<=wcC:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left wcg (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1<=2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,wcd,wcb,wcg,wcC] at raw' ⊢
 omega
theorem ufv (W WF nReg nThree nFinite fits fitFinite:ℕ)
 (G lineSum charge:ℤ)
 (raw:W+2*regularDepth*nReg<=sourceWeight nReg nThree nFinite+wcg*(WF-1048574))
 (wf:1048574<=WF)
 (credit:(wcg:ℤ)*G+2*(wcb:ℤ)*((nFinite:ℤ)-fitFinite)<=wcU+1) (rootGap:G=(WF:ℤ)-1048574-charge)
 (order:(2*base:ℤ)*fits+2*wcd*nThree+2*wcb*fitFinite+wcg*charge<=lineSum):
 (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<=wcU:=by
 have sp:1<=2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite):=by
  simp only[base,A6430,regularDepth,wcd,wcb]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,wcd,wcb,wcg,wcU] at raw order credit ⊢
 omega
open uld (finiteOnes zvn)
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
noncomputable def primary {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then wcd else 0) +
  (if i∈uhD f then wcb else 0)
noncomputable def missed {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then wcb else 0)
noncomputable def W {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
 (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<=A.card):
 sourceWeight R.card B.card F.card <
  ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
   (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
   else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0)):=by
 have h (i:J):
  (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
   (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
   else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0)))=
  ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
   (if i∈B then 2*wcd else 0)+(if i∈F then 2*wcb else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=>hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,wcd,wcb]
 dsimp only[A6430] at many
 omega
theorem upI {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
 three f ⊆ Az:=by
 intro i hi
 rw[<- d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<=Az.card):
 W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
 (eq:resultantOrder (1959+r+t+b) k wcg<=l+2*r):
 (2*1959:ℤ)+2*t+2*b+wcg*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[resultantOrder,wcg] at eq ⊢<;>omega
theorem wem {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
 {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
 (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) wcg<=
  L i+(if i∈regular f then 2*regularDepth else 0)):
 (2*base:ℤ)*Az.card+2*wcd*(three f).card +
  2*wcb*(Az ∩ uhD f).card+wcg*(∑ i∈Az,(2*(f.k i:ℤ)-1))<=
  ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
  (2*base:ℤ)+(if i∈three f then (2*wcd:ℤ) else 0) +
   (if i∈uhD f then (2*wcb:ℤ) else 0)+wcg*(2*(f.k i:ℤ)-1)<=L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then wcd else 0) (if i∈uhD f then wcb else 0)
   (L i) (cap i) (by simpa only [primary,base,wcg,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,wcg,regularDepth,wcd,wcb,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<- Finset.sum_filter,<- Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <- Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
noncomputable abbrev wcN (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:wcN n₁ n₂ n₄->ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def wdi {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
 (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3104 s 1145 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83) ui7)
def wcy {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 wdi f d wcg wcK (wcj q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
 ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
 (i:I) (hit:i∈regular f):f.k i=2/\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=3104/\missed f i marks=1145:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
 (i:I) (hit:i∈uhD f):missed f i marks=83:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,wcb]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J q T:ℕ)
 (h: ∀ i,m i=3104):
 (∑ i,Fintype.card (ubo.TightTests (m i) s 1145 J q T))=
  Fintype.card R*Fintype.card (ubo.TightTests 3104 s 1145 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I) (hi:i∈wel f):
 ∃ L:Fibre K,L≠0/\Bounds L 0 3 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
   (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=zze f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (s J T H:ℕ) (hs:1<=s) (hH:H<=T) (room:4<=J+s)
 (height:mixed q f.F<=H) (wf:wY-1<=f.WF) (surplus:wdi f d s J T H marks):
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s/\
  E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q wY+2*regularDepth*(regular f).card<=W f marks+s*(f.WF-(wY-1))/\
  (∀ i,resultantOrder (primary f i marks) (f.k i) s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
   (if i∈regular f then 2*regularDepth else 0))/\
  ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0->
   (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)->
   W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks)->
   BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:wcN (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:wcN (ukc f).card (uiB f).card (uh6 f).card):
  ∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (ui7 i) H/\
   (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
    (X:Fibre K)^r*L:=by
  cases i with
  | inl a=>exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=>cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=zzc f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=>exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
   (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 1145 J q (T+s*H))) +
   Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83)) +
   Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
   (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
   Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83) ui7):=by
  rw[uzc _ s J q _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1145:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
  (∃ j,r j=i/\1145=missed f i marks)\/(∃ j,e j=i/\83=missed f i marks):=by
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
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=zTn (W:=W f marks)
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=>primary f i marks) (fun i=>missed f i marks)
  (fun _=>1145) (fun _=>83) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (1:K[X]) one_ne_zero (fun _=>by simp) 0 (W f marks) (by simp)
  (by intro u h₁ h₂;simp) (by
   intro i
   cases i with
   | inl a=>exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1)
  (by
   have empty:Fintype.card (uwS 0 J s (T+s*H) (1:K[X]).natDegree)=0:=
    Fintype.card_eq_zero_iff.mpr ⟨fun y=>Fin.elim0 y.1⟩
   simpa only[empty,add_zero] using budget)
 rw[Fintype.card_fin] at loss
 refine ⟨Q,E,qn,qd,loss,seed,wt,ord,?_⟩
 intro z hz P fits hp hf hit load
 exact van z hz P fits hp hf hit isCoprime_one_left load
noncomputable def uo2 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=wcg
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3104 s 1145 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
 (f:Model u₀ u₁ q) (d:K[X][X]):
 wcy f d marks↔
  0 < uo2 f d.natDegree (seedDegree d) wcK (wcj q) marks:=by
 unfold wcy wdi uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def wca (q T H m k:ℕ):ℤ:=
 (rankKerD m 3104:ℤ)*(T+1)-q*localMoment m 3104 -
  ((rankKerD (m-k) 3103:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3103)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=wca q T H 1959 2
 let a:=wca q T H 1959 1
 2097152*c+(n₀:ℤ)*(wca q T H 1959 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2543 3-c)+nReg*(wca q T H 3104 2-c) +
  nFin*(wca q T H 2042 2-c)+nSh*(wca q T H 2042 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
 (cap: ∀ i,f.k i<=3):
 (∑ i,wca q T H (primary f i marks) (f.k i))=
  groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
   (regular f).card (uiB f).card (uno f).card:=by
 let c:=wca q T H 1959 2
 let a:=wca q T H 1959 1
 have term (i:I):
  wca q T H (primary f i marks) (f.k i)=
  c+(if f.k i=0 then wca q T H 1959 0-c else 0) +
   (if f.k i=1 then a-c else 0)+(if f.k i=3 then wca q T H 2543 3-c else 0) +
   (if i∈regular f then wca q T H 3104 2-c else 0) +
   (if i∈uiB f then wca q T H 2042 2-c else 0) +
   (if i∈uno f then wca q T H 2042 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=>(by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,wcb]
  by_cases sh:i∈uno f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,wcb]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,regularDepth,wcd] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem wd3 (q T H m k:ℕ) (height:H<=T)
 (p:q*(3104+2*m)<=T+1) (c:q*(3103+2*(m-k))<=T-H+1):
 (Fintype.card (Seeds m 3104 q T):ℤ)-Fintype.card (Seeds (m-k) 3103 q (T-H))=
  wca q T H m k:=by
 have a:=udb m 3104 q T p
 have b:=udb (m-k) 3103 q (T-H) c
 unfold wca
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
 let T:=wcj q
 ((∑ i,Fintype.card (Seeds (primary f i marks) 3104 q T):ℕ):ℤ) -
  ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 3103 q (T-H)):ℕ):ℤ)=
  groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
   (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
  H<=T/\q*(3104+2*m)<=T+1/\q*(3103+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 3104 q T):ℤ) -
  Fintype.card (Seeds (primary f i marks-f.k i) 3103 q (T-H))=
  wca q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact wd3 q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1))=264521:=by
 decide +kernel
private theorem uf7:
 (∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*(i:ℤ)+9378+5*i+1))=2568467619:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=>83)):ℤ) -
  Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=>83) (fun _=>3))<=
  n*(793563*((T:ℤ)+1)+2568467619*H):=by
 have single:
  (∑ i:Fin 83,(((ugH 3104 9378 T H i.val).card:ℤ)-(ugN 3104 9378 T H 3 i.val).card))<=
   793563*((T:ℤ)+1)+2568467619*H:=by
  have hsum:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H))=
   793563*((T:ℤ)+1)+2568467619*H:=by
   have hsplit:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H))=
    (3*((T:ℤ)+1))*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*(i:ℤ)+9378+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=9378+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((3104:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=>83)):ℤ)=
  (n:ℤ)*(∑ i:Fin 83,((ugH 3104 9378 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=>83) (fun _=>3)):ℤ)=
  (n:ℤ)*(∑ i:Fin 83,((ugN 3104 9378 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
 (∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*(i:ℤ)+9378+5*i+1))=2546586329:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=>83)):ℤ) -
  Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=>83) (fun _=>1))<=
  n*(264521*((T:ℤ)+1)+2546586329*H):=by
 have single:
  (∑ i:Fin 83,(((ugH 3104 9378 T H i.val).card:ℤ)-(ugN 3104 9378 T H 1 i.val).card))<=
   264521*((T:ℤ)+1)+2546586329*H:=by
  have hsum:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H))=
   264521*((T:ℤ)+1)+2546586329*H:=by
   have hsplit:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H))=
    (1*((T:ℤ)+1))*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*(i:ℤ)+9378+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=9378+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((3104:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=>83)):ℤ)=
  (n:ℤ)*(∑ i:Fin 83,((ugH 3104 9378 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=>83) (fun _=>1)):ℤ)=
  (n:ℤ)*(∑ i:Fin 83,((ugN 3104 9378 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (wcN n₁ n₂ n₄) 3104 9378 T H (fun _=>83)):ℤ) -
  Fintype.card (ud7 (wcN n₁ n₂ n₄) 3104 9378 T H (fun _=>83) ui7)<=
  n₁*(793563*((T:ℤ)+1)+2568467619*H) +
  n₂*(264521*((T:ℤ)+1)+2546586329*H) +
  n₄*(264521*((T:ℤ)+1)+2546586329*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=>rhs;rw[Fintype.card_sigma]
 conv_lhs=>lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[wcN,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 10588345399-2290*(n₀+n₁+E)+(-1122)*n₃+166*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=928496512*q
 (W+1)*((T+1)*19480738-q*91340311858-h*4986821216) -
  (T+1)*95777137277265598+q*0x1cde09eeeccd9ebb8c+h*0x237eedd5b84f83308 -
  tau*((T+1)*4986821216-q*39028111349024-h*7740795039840)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=928496512*q
 (W-WF+2)*((T-H+1)*19462049-q*91204028686-h*4982003808) -
  (T-H+1)*95634234188917379+q*0x1ccefb0102fa7ed2ca+h*0x2370ee5537b9d5058 -
  tau*((T-H+1)*4982003808-q*38967990090976-h*7730826214816)
def wcu (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=928496512*q
 let c:=wca q T H 1959 2
 let a:=wca q T H 1959 1
 2097152*c+n₀*(wca q T H 1959 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2543 3-c)+nReg*(wca q T H 3104 2-c) +
  f*(wca q T H 2042 1-a) +
  nReg*(4940675*((T:ℤ)+3104*H+1)-81433992695*q)+f*(793563*((T:ℤ)+1)+2568467619*H)-r₄*(529042*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*wcu q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def wct (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(6274+3104)+3104*tau<=affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(6274+3104-5)+3103*tau<=affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
 (_lo:5*q<=H) (hi:H<=42*q) (seed:h+5*q<=H)
 (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:wct q t n₀ n₁ n₃ E f r₄ tau):
 0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau=
  (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
  ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
  h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart wcu wca
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def wc4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 wct q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (uhD f).card (uh6 f).card tau
private theorem uf1 (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
 (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1<=2*(base*A6430+(regularDepth*r+wcd*n₃)+wcb*f):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,wcd,wcb]
 omega
private theorem uzg (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
 (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
 (pass:wct q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
 1048575*(6274+3104)+3104*tau<=W/\1048575*(6270+3103)+3103*tau<=W-WF/\WF<=W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem wen (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
 q*(6274+3104)+h*3104<=wcj q+1/\q*(6274+3104-5)+h*3103<=wcj q-H+1/\H<=wcj q:=by
 rcases hq with rfl | rfl<;>simp only[wcj]<;>omega
private theorem upv (q h W tau:ℕ):
 rectangleDimension 1048575 W 3104 q (wcj q) 6274 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,wcj]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<=W) (hH:H<=wcj q):
 rectangleDimension 1048575 (W-WF) 3103 q (wcj q-H) 6270 tau h 2=
  cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,wcj,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 (cap: ∀ i,f.k i<=3):
 count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
 (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
 (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
 sourcePart q h W tau-cofactorPart q H h W WF tau-2*wcu q H n₀ n₁ n₃ nReg f r₄=
  rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
 rankKerD 1957 3103=7196131668/\localMoment 1957 3103=18814395452457:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
 rankKerD 1958 3103=7204125203/\localMoment 1958 3103=18839468246500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcG:
 rankKerD 1959 3103=7212123800/\localMoment 1959 3103=18864563761330:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcr:
 rankKerD 1959 3104=7214043620/\localMoment 1959 3104=18873028887650:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
 rankKerD 3102 3103=19913567663/\localMoment 3102 3103=65632317995002:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcP:
 rankKerD 3104 3104=19947281760/\localMoment 3104 3104=65776784052600:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
 rankKerD 2543 3104=12784596824/\localMoment 2543 3104=37834792663772:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
 rankKerD 2540 3103=12748002190/\localMoment 2540 3103=37697777104295:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
 rankKerD 2042 3104=7895838156/\localMoment 2042 3104=21037208529561:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
 rankKerD 2040 3103=7876912940/\localMoment 2040 3103=20973871907170:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
 rankKerD 2041 3103=7885330024/\localMoment 2041 3103=21000871920626:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
 let T:=wcj q
 wca q T H 2042 2-wca q T H 1959 2 +
  (264521*((T:ℤ)+1)+2546586329*H)<=
 wca q T H 2042 1-wca q T H 1959 1 +
  (793563*((T:ℤ)+1)+2568467619*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[wcj,wca,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,wcr.1,wcr.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
 (wfLo:5242874<=f.WF) (height:mixed q f.F<=42*q)
 (cap: ∀ i,f.k i<=3)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (pass:wc4 f d.natDegree marks):wcy f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=wcj q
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
 obtain ⟨sT,cT,hT⟩:=wen q H h hq Hhi seed
 have src:=(ufl 1048575 wt 3104 q T 6274 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 3103 q (T-H) 6270 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 3104 3104 1145 6274 q (T+3104*H)):ℤ)
  =4940675*((T:ℤ)+3104*H+1)-81433992695*q:=by
  have rcpt:=ubo.uvV 3104 3104 1145 6274 q (T+3104*H) (by decide) (by decide) (by
   dsimp [T,wcj]
   rcases hq with rfl|rfl<;>omega)
  rw[show ubo.usd 3104 3104 1145 6274=488603956170 by decide] at rcpt
  zify at rcpt
  omega
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[wcg,wcK,show wY=1048575 from rfl,
  show 3104-1=3103 by decide,show 6274-4=6270 by decide,
  show 6274+3104=9378 by decide,Nat.cast_add,Nat.cast_mul]
 unfold wcu at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,wcj] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,wcj] at deepBound
 rw[zJu,Nat.cast_add] at positive
 rw[rr]
 rw[zLU,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
attribute [local irreducible] rankKerD localMoment in
theorem passQ1 (q:ℕ) (hq:q=1\/q=2) {t n m v E f r z:ℤ}
 (hn:0<=n) (hm:0<=m) (hf:0<=f) (hr:0<=r) (hgeo:2097176+16*v+E<=8*t+12*n+7*m)
 (hno:1000000*t+2284487*n+1142110*m-1125920*v-108072*z<=284669999999) (hel:45000<=E)
 (hinvoice:37749088<=136*t+211*n+109*m-96*v-8*E-35*z):
 wct q t n m v E f r z:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;linarith only[hn,hm,hf,hgeo,hno,hel,hinvoice]
 ·unfold affineWeight;linarith only[hn,hm,hf,hgeo,hno,hel,hinvoice]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2] <;>
  linarith only[hn,hm,hf,hr,hgeo,hno,hel,hinvoice]
attribute [local irreducible] rankKerD localMoment in
theorem passQ2 (q:ℕ) (hq:q=1\/q=2) {t n m v E f r z:ℤ}
 (hn:0<=n) (hm:0<=m) (hv:0<=v) (hf:0<=f) (hr:0<=r) (hgeo:2097176+16*v+E<=8*t+12*n+7*m)
 (hno:1000000*t+2284487*n+1142110*m-1125920*v-108072*z<=284669999999) (hel:45000<=E)
 (hinvoice:57147908<=218*t+314*n+157*m-230*v-26*E-56*z):
 wct q t n m v E f r z:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;linarith only[hn,hm,hf,hgeo,hno,hel,hinvoice]
 ·unfold affineWeight;linarith only[hn,hm,hf,hgeo,hno,hel,hinvoice]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2] <;>
  linarith only[hn,hm,hv,hf,hr,hgeo,hel,hinvoice]
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
 2097152*(42*q)+wcB q<=
  0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q:=by
 unfold escapeReserve wcl
 simp only[wcB]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669874)
 (height:mixed q f.F<=42*q)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285962)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (credit: ∀ z∈S,(wcg:ℤ)*G_val f.WF f.k (Az z)+
  2*(wcb:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=wcU+1)
 (surplus:wcy f den marks):
 FamilyPayment u₀ u₁ q S P Az
  (0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q):=by
 have many: ∀ z∈S,A6430<=(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<=wcj q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  wcg wcK (wcj q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<=wcC:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=wcS q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<=wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- d.message,<- d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
  (ubm Q' wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<=wcU:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' wf (credit z hz) ch
   (wem (marks:=marks) forced cap
    (fun i=>lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)<=(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (wcB q):=
  SliceTicket.lineOrder Q' base wdh (wcS q) wcC wcU (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=>S \ E',fun _=>wcB q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376
