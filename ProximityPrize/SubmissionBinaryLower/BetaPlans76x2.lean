import ProximityPrize.SubmissionBinaryLower.BetaPlans76x1
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund376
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
  affineMoments 1048575 2740 5445 2741 = ![3757911,6864450760,0,7197888023441620,0xcd4cece8b29c4201,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgm:
  affineMoments 1048575 2740 5445 5445 = ![11168223,37191153296,0,0x8a8c3396a7868c,0x81d11c6f8372df221,0,0,0]:=by
 apply udB 1048575 2740 5445 2741 1352 0 2740 0 2741 0 (0) (by decide) _ _ wgt
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgq:
  affineMoments 1048575 2740 5445 5446 = ![11170963,37206072596,0,0x8a9a6dfdca9e1a,0x81e40672be491f167,0,0,0]:=by
 rw[show (5446:ℕ)=5445+1 by decide,momentsNext,wgm]
 decide +kernel
private theorem wo3:
  affineMoments 1048575 2740 5445 8186 = ![14924763,61075860706,3430347110,0xe38667d335ed6e,0x10d5c7bc058484d9da,0x154343c014c84a2cf,23378672671860,4700432657910]:=by
 apply udB 1048575 2740 5445 5446 1370 1 2740 2 2738 2 (-2) (by decide) _ _ wgq
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2740 5445 8186 = ![14924763,61075860706,3430347110,0xe38667d335ed6e,0x10d5c7bc058484d9da,0x154343c014c84a2cf,23378672671860,4700432657910]:=
 wo3
private theorem wgp:
  affineMoments 1048575 2739 5441 2740 = ![3755170,6856940420,0,7190012872431290,0xcd0043e92574e3b9,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgl:
  affineMoments 1048575 2739 5441 5442 = ![11157299,37135349770,0,0x8a56fbb2b7d2d5,0x818d7d772f3a4ae21,0,0,0]:=by
 apply udB 1048575 2739 5441 2740 1351 0 2739 0 2740 0 (0) (by decide) _ _ wgp
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgs:
  affineMoments 1048575 2739 5441 8180 = ![14908359,60971460540,3426593310,0xe322d788d78b7b,0x10cbb81f9c03037e76,0x1539b7cc7172b502f,23337669917200,4693575717490]:=by
 apply udB 1048575 2739 5441 5442 1369 1 2738 2 2738 2 (-2) (by decide) _ _ wgl
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgn:
  affineMoments 1048575 2739 5441 8181 = ![14908359,60971460540,3426593310,0xe322d788d78b7b,0x10cbb81f9c03037e76,0x1539b7cc7172b502f,23337669917200,4693575717490]:=by
 rw[show (8181:ℕ)=8180+1 by decide,momentsNext,wgs]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2739 5441 8181 = ![14908359,60971460540,3426593310,0xe322d788d78b7b,0x10cbb81f9c03037e76,0x1539b7cc7172b502f,23337669917200,4693575717490]:=
 wgn
open ucT.Weighted udo
noncomputable abbrev base:ℕ:=1698
noncomputable abbrev wcg:ℕ:=2740
noncomputable abbrev regularDepth:ℕ:=1041
noncomputable abbrev wcd:ℕ:=994
noncomputable abbrev wcb:ℕ:=133
noncomputable abbrev wcK:ℕ:=5445
abbrev wdh:ℕ:=16405
abbrev wcC:ℕ:=17870122143
abbrev wcU:ℕ:=202147999
abbrev wcj (q:ℕ):=747797568*q
abbrev wcS (q:ℕ):=747912648*q
abbrev wcB (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,773,10688654557,107,155,428090,7941302891,(if q=1 then 18627860296 else 33286151807),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base wdh wcC wcU q (wcS q)
   (wcB q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  wcj q+wcg*H<= wcS q:=by
 simp only[wcj,wcg,wcS]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5667430) (three:nFinite<=45000) (hv:nThree<=94168)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574)):
  W<= wcC:=by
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
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574))
  (wf:1048574<= WF)
  (credit:(wcg:ℤ)*G+2*(wcb:ℤ)*((nFinite:ℤ)-fitFinite)<=wcU+1) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*wcd*nThree+2*wcb*fitFinite+wcg*charge<= lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<= wcU:=by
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
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<= A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0))) =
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
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<= Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1698+r+t+b) k wcg<= l+2*r):
  (2*1698:ℤ)+2*t+2*b+wcg*(2*(k:ℤ)-1)<= l:=by
 interval_cases k<;>simp[resultantOrder,wcg] at eq ⊢<;>omega
theorem wem {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) wcg <=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*wcd*(three f).card +
   2*wcb*(Az ∩ uhD f).card+wcg*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*wcd:ℤ) else 0) +
    (if i∈uhD f then (2*wcb:ℤ) else 0)+wcg*(2*(f.k i:ℤ)-1)<= L i:=by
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
  (regular f).card*Fintype.card (ubo.TightTests 2739 s 1041 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>133)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>133) ui7)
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
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2739/\missed f i marks=1041:=by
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
  (i:I) (hit:i∈uhD f):missed f i marks=133:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,wcb]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=2739):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 1041 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 2739 s 1041 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hi:i∈wel f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 3 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=zze f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<= s) (hH:H<= T) (room:4<= J+s)
  (height:mixed q f.F<= H) (wf:wY-1<= f.WF) (surplus:wdi f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<= J+4*s/\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q wY+2*regularDepth*(regular f).card<= W f marks+s*(f.WF-(wY-1))/\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s<= lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<= wY->evalContact (ubu f.F z) P=0->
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
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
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
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 1041 J q (T+s*H))) +
    Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>133)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>133) ui7):=by
  rw[uzc _ s J q _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1041:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\1041=missed f i marks)\/(∃ j,e j=i/\133=missed f i marks):=by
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
  (fun _=>1041) (fun _=>133) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (ubo.TightTests 2739 s 1041 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>133)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>133) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  wcy f d marks↔
   0 < uo2 f d.natDegree (seedDegree d) wcK (wcj q) marks:=by
 unfold wcy wdi uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def wca (q T H m k:ℕ):ℤ:=
 (rankKerD m 2740:ℤ)*(T+1)-q*localMoment m 2740 -
  ((rankKerD (m-k) 2739:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2739)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=wca q T H 1698 2
 let a:=wca q T H 1698 1
 2097152*c+(n₀:ℤ)*(wca q T H 1698 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2692 3-c)+nReg*(wca q T H 2739 2-c) +
  nFin*(wca q T H 1831 2-c)+nSh*(wca q T H 1831 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,wca q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=wca q T H 1698 2
 let a:=wca q T H 1698 1
 have term (i:I):
   wca q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then wca q T H 1698 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then wca q T H 2692 3-c else 0) +
    (if i∈regular f then wca q T H 2739 2-c else 0) +
    (if i∈uiB f then wca q T H 1831 2-c else 0) +
    (if i∈uno f then wca q T H 1831 1-a else 0):=by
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
private theorem wd3 (q T H m k:ℕ) (height:H<= T)
  (p:q*(2740+2*m)<= T+1) (c:q*(2739+2*(m-k))<= T-H+1):
  (Fintype.card (Seeds m 2740 q T):ℤ)-Fintype.card (Seeds (m-k) 2739 q (T-H)) =
   wca q T H m k:=by
 have a:=udb m 2740 q T p
 have b:=udb (m-k) 2739 q (T-H) c
 unfold wca
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=wcj q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2740 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2739 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<= T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<= T/\q*(2740+2*m)<= T+1/\q*(2739+2*(m-k))<= T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2740 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2739 q (T-H)) =
   wca q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact wd3 q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 133,((2740:ℤ)+2*i+1))=382109:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 133,((2740:ℤ)+2*i+1)*(3*(i:ℤ)+8185+5*i+1))=3332834498:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2740 8185 T H (fun _=>133)):ℤ) -
   Fintype.card (ud7 (Fin n) 2740 8185 T H (fun _=>133) (fun _=>3)) <=
   n*(1146327*((T:ℤ)+1)+3332834498*H):=by
 have single:
   (∑ i:Fin 133,(((ugH 2740 8185 T H i.val).card:ℤ)-(ugN 2740 8185 T H 3 i.val).card)) <=
    1146327*((T:ℤ)+1)+3332834498*H:=by
  have hsum:(∑ i∈Finset.range 133,((2740:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8185+5*(i:ℤ)+1)*H)) =
    1146327*((T:ℤ)+1)+3332834498*H:=by
   have hsplit:(∑ i∈Finset.range 133,((2740:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8185+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 133,((2740:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 133,((2740:ℤ)+2*i+1)*(3*(i:ℤ)+8185+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=8185+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2740:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2740 8185 T H (fun _=>133)):ℤ) =
   (n:ℤ)*(∑ i:Fin 133,((ugH 2740 8185 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2740 8185 T H (fun _=>133) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 133,((ugN 2740 8185 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 133,((2740:ℤ)+2*i+1)*(1*(i:ℤ)+8185+5*i+1))=3281611942:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2740 8185 T H (fun _=>133)):ℤ) -
   Fintype.card (ud7 (Fin n) 2740 8185 T H (fun _=>133) (fun _=>1)) <=
   n*(382109*((T:ℤ)+1)+3281611942*H):=by
 have single:
   (∑ i:Fin 133,(((ugH 2740 8185 T H i.val).card:ℤ)-(ugN 2740 8185 T H 1 i.val).card)) <=
    382109*((T:ℤ)+1)+3281611942*H:=by
  have hsum:(∑ i∈Finset.range 133,((2740:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8185+5*(i:ℤ)+1)*H)) =
    382109*((T:ℤ)+1)+3281611942*H:=by
   have hsplit:(∑ i∈Finset.range 133,((2740:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8185+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 133,((2740:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 133,((2740:ℤ)+2*i+1)*(1*(i:ℤ)+8185+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=8185+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2740:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2740 8185 T H (fun _=>133)):ℤ) =
   (n:ℤ)*(∑ i:Fin 133,((ugH 2740 8185 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2740 8185 T H (fun _=>133) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 133,((ugN 2740 8185 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (wcN n₁ n₂ n₄) 2740 8185 T H (fun _=>133)):ℤ) -
   Fintype.card (ud7 (wcN n₁ n₂ n₄) 2740 8185 T H (fun _=>133) ui7) <=
   n₁*(1146327*((T:ℤ)+1)+3332834498*H) +
   n₂*(382109*((T:ℤ)+1)+3281611942*H) +
   n₄*(382109*((T:ℤ)+1)+3281611942*H):=by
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
 9381551183-2082*(n₀+n₁+E)+(-94)*n₃+266*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=747797568*q
 (W+1)*((T+1)*14924763-q*61075860706-h*3430347110) -
  (T+1)*0xe38667d335ed6e+q*0x10d5c7bc058484d9da+h*0x154343c014c84a2cf -
  tau*((T+1)*3430347110-q*23378672671860-h*4700432657910)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=747797568*q
 (W-WF+2)*((T-H+1)*14908359-q*60971460540-h*3426593310) -
  (T-H+1)*0xe322d788d78b7b+q*0x10cbb81f9c03037e76+h*0x1539b7cc7172b502f -
  tau*((T-H+1)*3426593310-q*23337669917200-h*4693575717490)
def wcu (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=747797568*q
 let c:=wca q T H 1698 2
 let a:=wca q T H 1698 1
 2097152*c+n₀*(wca q T H 1698 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2692 3-c)+nReg*(wca q T H 2739 2-c) +
  f*(wca q T H 1831 1-a) +
  nReg*(3901668*((T:ℤ)+2740*H+1)-56509070062*q)+f*(1146327*((T:ℤ)+1)+3332834498*H)-r₄*(764218*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*wcu q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def wct (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(5445+2740)+2740*tau<= affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(5445+2740-5)+2739*tau<= affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<= H) (hi:H<=42*q) (seed:h+5*q<= H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:wct q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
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
  1048575*(5445+2740)+2740*tau<= W/\1048575*(5441+2739)+2739*tau<= W-WF/\WF<= W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem wen (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<= H):
  q*(5445+2740)+h*2740<= wcj q+1/\q*(5445+2740-5)+h*2739<= wcj q-H+1/\H<= wcj q:=by
 rcases hq with rfl | rfl<;>simp only[wcj]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 2740 q (wcj q) 5445 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,wcj]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<= W) (hH:H<= wcj q):
  rectangleDimension 1048575 (W-WF) 2739 q (wcj q-H) 5441 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,wcj,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<= count f.k 2:=by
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
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*wcu q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1696 2739=4756080080/\localMoment 1696 2739=0x9e761686198:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1697 2739=4762168916/\localMoment 1697 2739=0x9eb447ad6c6:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcG:
  rankKerD 1698 2739=4768262189/\localMoment 1698 2739=0x9ef28965adb:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcr:
  rankKerD 1698 2740=4769704640/\localMoment 1698 2740=0x9f0756e9dd9:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 2737 2739=13683872356/\localMoment 2737 2739=39799542747426:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcP:
  rankKerD 2739 2740=13710128410/\localMoment 2739 2740=39898829573735:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2692 2740=13186942364/\localMoment 2692 2740=37998977310193:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2689 2739=13150339380/\localMoment 2689 2739=37863537814350:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 1831 2740=5620283796/\localMoment 1831 2740=0xc1b401c92da:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 1829 2739=5605226560/\localMoment 1829 2739=0xc10ce5bdceb:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 1830 2739=5611914295/\localMoment 1830 2739=0xc1540bca3f2:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=wcj q
  wca q T H 1831 2-wca q T H 1698 2 +
   (382109*((T:ℤ)+1)+3281611942*H) <=
  wca q T H 1831 1-wca q T H 1698 1 +
   (1146327*((T:ℤ)+1)+3332834498*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[wcj,wca,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,wcr.1,wcr.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q)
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
 have src:=(ufl 1048575 wt 2740 q T 5445 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2739 q (T-H) 5441 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 2739 2740 1041 5445 q (T+2740*H)):ℤ)
   = 3901668*((T:ℤ)+2740*H+1)-56509070062*q:=by
  have rcpt:=ubo.uvV 2739 2740 1041 5445 q (T+2740*H) (by decide) (by decide) (by
   dsimp [T,wcj]
   rcases hq with rfl|rfl<;>omega)
  rw[show ubo.usd 2739 2740 1041 5445=339054420372 by decide] at rcpt
  zify at rcpt
  omega
 have zt:0<= t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[wcg,wcK,show wY=1048575 from rfl,
  show 2740-1=2739 by decide,show 5445-4=5441 by decide,
  show 5445+2740=8185 by decide,Nat.cast_add,Nat.cast_mul]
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
theorem wiy (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+301160<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+309160)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+8000)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+0xf423709680<=4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+0xf423709680<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+0xf423709680<=4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hEhi,hDen]
 ·unfold affineWeight
  linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hEhi,hDen]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hG,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
 ·linarith only[hG,hn0,hn3,hE,hf,hr,hTilt,hDen]
 ·linarith only[hG,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
 ·linarith only[hG,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
 ·linarith only[hG,hn0,hn3,hE,hf,hr,hTilt,hDen]
 ·linarith only[hG,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+wcB q <=
   0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q:=by
 unfold escapeReserve wcl
 simp only[wcB]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5667430)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=282504)
  (smallOnes:count f.k 1<=262535)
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
  exact (by decide:A6430<= ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<= wcj q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<= f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  wcg wcK (wcj q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<= wcC:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<= wcS q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<= wY:=d.message ▸ d.D.hPdeg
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
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<= wcU:=by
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund376
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund476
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
  affineMoments 1048575 2690 5409 2691 = ![3622086,6495607560,0,6811128449423220,0xbeb97e237f5f8a8b,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgm:
  affineMoments 1048575 2690 5409 5409 = ![10934865,36108706800,0,0x8683e6cb068350,0x7d1463e0a080a5db0,0,0,0]:=by
 apply udB 1048575 2690 5409 2691 1359 0 2690 0 2691 0 (0) (by decide) _ _ wgt
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgq:
  affineMoments 1048575 2690 5409 5410 = ![10937555,36123257010,0,0x8691c716114ecd,0x7d26b6e1b971fd9cd,0,0,0]:=by
 rw[show (5410:ℕ)=5409+1 by decide,momentsNext,wgm]
 decide +kernel
private theorem wo3:
  affineMoments 1048575 2690 5409 8100 = ![14555605,58939282870,3245993410,0xdb90cf13a3b606,0x1015560eafb85116bf,0x13f0a18bf6eda4199,21924250536900,4366672182210]:=by
 apply udB 1048575 2690 5409 5410 1345 1 2690 2 2688 2 (-2) (by decide) _ _ wgq
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2690 5409 8100 = ![14555605,58939282870,3245993410,0xdb90cf13a3b606,0x1015560eafb85116bf,0x13f0a18bf6eda4199,21924250536900,4366672182210]:=
 wo3
private theorem wgp:
  affineMoments 1048575 2689 5405 2690 = ![3619395,6488368770,0,6803538038818365,0xbe70f3e3cb96269d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgl:
  affineMoments 1048575 2689 5405 5406 = ![10924077,36054069844,0,0x864fcbb59d4f1d,0x7cd2b2de1314414c5,0,0,0]:=by
 apply udB 1048575 2689 5405 2690 1358 0 2689 0 2690 0 (0) (by decide) _ _ wgp
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgs:
  affineMoments 1048575 2689 5405 8094 = ![14539437,58837466004,3242375360,0xdb2fb5794ffedd,0x100b9f6d4c41c4ec65,0x13e78b4e23cd82ee0,21885222634240,4360183813440]:=by
 apply udB 1048575 2689 5405 5406 1344 1 2688 2 2688 2 (-2) (by decide) _ _ wgl
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgn:
  affineMoments 1048575 2689 5405 8095 = ![14539437,58837466004,3242375360,0xdb2fb5794ffedd,0x100b9f6d4c41c4ec65,0x13e78b4e23cd82ee0,21885222634240,4360183813440]:=by
 rw[show (8095:ℕ)=8094+1 by decide,momentsNext,wgs]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2689 5405 8095 = ![14539437,58837466004,3242375360,0xdb2fb5794ffedd,0x100b9f6d4c41c4ec65,0x13e78b4e23cd82ee0,21885222634240,4360183813440]:=
 wgn
open ucT.Weighted udo
noncomputable abbrev base:ℕ:=1698
noncomputable abbrev wcg:ℕ:=2690
noncomputable abbrev regularDepth:ℕ:=993
noncomputable abbrev wcd:ℕ:=978
noncomputable abbrev wcb:ℕ:=111
noncomputable abbrev wcK:ℕ:=5409
abbrev wdh:ℕ:=16169
abbrev wcC:ℕ:=17634185967
abbrev wcU:ℕ:=206359999
abbrev wcj (q:ℕ):=732575431*q
abbrev wcS (q:ℕ):=732688411*q
abbrev wcB (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,789,10647042860,106,152,428093,8106317108,(if q=1 then 18751262816 else 33450449288),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base wdh wcC wcU q (wcS q)
   (wcB q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  wcj q+wcg*H<= wcS q:=by
 simp only[wcj,wcg,wcS]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5667430) (three:nFinite<=45000) (hv:nThree<=94168)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574)):
  W<= wcC:=by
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
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574))
  (wf:1048574<= WF)
  (credit:(wcg:ℤ)*G+2*(wcb:ℤ)*((nFinite:ℤ)-fitFinite)<=wcU+1) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*wcd*nThree+2*wcb*fitFinite+wcg*charge<= lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<= wcU:=by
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
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<= A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0))) =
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
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<= Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1698+r+t+b) k wcg<= l+2*r):
  (2*1698:ℤ)+2*t+2*b+wcg*(2*(k:ℤ)-1)<= l:=by
 interval_cases k<;>simp[resultantOrder,wcg] at eq ⊢<;>omega
theorem wem {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) wcg <=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*wcd*(three f).card +
   2*wcb*(Az ∩ uhD f).card+wcg*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*wcd:ℤ) else 0) +
    (if i∈uhD f then (2*wcb:ℤ) else 0)+wcg*(2*(f.k i:ℤ)-1)<= L i:=by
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
  (regular f).card*Fintype.card (ubo.TightTests 2691 s 993 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>111)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>111) ui7)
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
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2691/\missed f i marks=993:=by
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
  (i:I) (hit:i∈uhD f):missed f i marks=111:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,wcb]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=2691):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 993 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 2691 s 993 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hi:i∈wel f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 3 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=zze f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<= s) (hH:H<= T) (room:4<= J+s)
  (height:mixed q f.F<= H) (wf:wY-1<= f.WF) (surplus:wdi f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<= J+4*s/\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q wY+2*regularDepth*(regular f).card<= W f marks+s*(f.WF-(wY-1))/\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s<= lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<= wY->evalContact (ubu f.F z) P=0->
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
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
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
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 993 J q (T+s*H))) +
    Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>111)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>111) ui7):=by
  rw[uzc _ s J q _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(993:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\993=missed f i marks)\/(∃ j,e j=i/\111=missed f i marks):=by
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
  (fun _=>993) (fun _=>111) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (ubo.TightTests 2691 s 993 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>111)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>111) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  wcy f d marks↔
   0 < uo2 f d.natDegree (seedDegree d) wcK (wcj q) marks:=by
 unfold wcy wdi uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def wca (q T H m k:ℕ):ℤ:=
 (rankKerD m 2690:ℤ)*(T+1)-q*localMoment m 2690 -
  ((rankKerD (m-k) 2689:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2689)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=wca q T H 1698 2
 let a:=wca q T H 1698 1
 2097152*c+(n₀:ℤ)*(wca q T H 1698 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2676 3-c)+nReg*(wca q T H 2691 2-c) +
  nFin*(wca q T H 1809 2-c)+nSh*(wca q T H 1809 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,wca q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=wca q T H 1698 2
 let a:=wca q T H 1698 1
 have term (i:I):
   wca q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then wca q T H 1698 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then wca q T H 2676 3-c else 0) +
    (if i∈regular f then wca q T H 2691 2-c else 0) +
    (if i∈uiB f then wca q T H 1809 2-c else 0) +
    (if i∈uno f then wca q T H 1809 1-a else 0):=by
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
private theorem wd3 (q T H m k:ℕ) (height:H<= T)
  (p:q*(2690+2*m)<= T+1) (c:q*(2689+2*(m-k))<= T-H+1):
  (Fintype.card (Seeds m 2690 q T):ℤ)-Fintype.card (Seeds (m-k) 2689 q (T-H)) =
   wca q T H m k:=by
 have a:=udb m 2690 q T p
 have b:=udb (m-k) 2689 q (T-H) c
 unfold wca
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=wcj q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2690 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2689 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<= T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<= T/\q*(2690+2*m)<= T+1/\q*(2689+2*(m-k))<= T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2690 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2689 q (T-H)) =
   wca q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact wd3 q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 111,((2690:ℤ)+2*i+1))=310911:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 111,((2690:ℤ)+2*i+1)*(3*(i:ℤ)+8099+5*i+1))=2657003300:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2690 8099 T H (fun _=>111)):ℤ) -
   Fintype.card (ud7 (Fin n) 2690 8099 T H (fun _=>111) (fun _=>3)) <=
   n*(932733*((T:ℤ)+1)+2657003300*H):=by
 have single:
   (∑ i:Fin 111,(((ugH 2690 8099 T H i.val).card:ℤ)-(ugN 2690 8099 T H 3 i.val).card)) <=
    932733*((T:ℤ)+1)+2657003300*H:=by
  have hsum:(∑ i∈Finset.range 111,((2690:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8099+5*(i:ℤ)+1)*H)) =
    932733*((T:ℤ)+1)+2657003300*H:=by
   have hsplit:(∑ i∈Finset.range 111,((2690:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8099+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 111,((2690:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 111,((2690:ℤ)+2*i+1)*(3*(i:ℤ)+8099+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=8099+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2690:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2690 8099 T H (fun _=>111)):ℤ) =
   (n:ℤ)*(∑ i:Fin 111,((ugH 2690 8099 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2690 8099 T H (fun _=>111) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 111,((ugN 2690 8099 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 111,((2690:ℤ)+2*i+1)*(1*(i:ℤ)+8099+5*i+1))=2622347250:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2690 8099 T H (fun _=>111)):ℤ) -
   Fintype.card (ud7 (Fin n) 2690 8099 T H (fun _=>111) (fun _=>1)) <=
   n*(310911*((T:ℤ)+1)+2622347250*H):=by
 have single:
   (∑ i:Fin 111,(((ugH 2690 8099 T H i.val).card:ℤ)-(ugN 2690 8099 T H 1 i.val).card)) <=
    310911*((T:ℤ)+1)+2622347250*H:=by
  have hsum:(∑ i∈Finset.range 111,((2690:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8099+5*(i:ℤ)+1)*H)) =
    310911*((T:ℤ)+1)+2622347250*H:=by
   have hsplit:(∑ i∈Finset.range 111,((2690:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8099+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 111,((2690:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 111,((2690:ℤ)+2*i+1)*(1*(i:ℤ)+8099+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=8099+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2690:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2690 8099 T H (fun _=>111)):ℤ) =
   (n:ℤ)*(∑ i:Fin 111,((ugH 2690 8099 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2690 8099 T H (fun _=>111) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 111,((ugN 2690 8099 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (wcN n₁ n₂ n₄) 2690 8099 T H (fun _=>111)):ℤ) -
   Fintype.card (ud7 (wcN n₁ n₂ n₄) 2690 8099 T H (fun _=>111) ui7) <=
   n₁*(932733*((T:ℤ)+1)+2657003300*H) +
   n₂*(310911*((T:ℤ)+1)+2622347250*H) +
   n₄*(310911*((T:ℤ)+1)+2622347250*H):=by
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
 9180224591-1986*(n₀+n₁+E)+(-30)*n₃+222*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=732575431*q
 (W+1)*((T+1)*14555605-q*58939282870-h*3245993410) -
  (T+1)*0xdb90cf13a3b606+q*0x1015560eafb85116bf+h*0x13f0a18bf6eda4199 -
  tau*((T+1)*3245993410-q*21924250536900-h*4366672182210)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=732575431*q
 (W-WF+2)*((T-H+1)*14539437-q*58837466004-h*3242375360) -
  (T-H+1)*0xdb2fb5794ffedd+q*0x100b9f6d4c41c4ec65+h*0x13e78b4e23cd82ee0 -
  tau*((T-H+1)*3242375360-q*21885222634240-h*4360183813440)
def wcu (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=732575431*q
 let c:=wca q T H 1698 2
 let a:=wca q T H 1698 1
 2097152*c+n₀*(wca q T H 1698 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2676 3-c)+nReg*(wca q T H 2691 2-c) +
  f*(wca q T H 1809 1-a) +
  nReg*(3684030*((T:ℤ)+2690*H+1)-52571856491*q)+f*(932733*((T:ℤ)+1)+2657003300*H)-r₄*(621822*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*wcu q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def wct (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(5409+2690)+2690*tau<= affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(5409+2690-5)+2689*tau<= affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<= H) (hi:H<=42*q) (seed:h+5*q<= H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:wct q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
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
  1048575*(5409+2690)+2690*tau<= W/\1048575*(5405+2689)+2689*tau<= W-WF/\WF<= W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem wen (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<= H):
  q*(5409+2690)+h*2690<= wcj q+1/\q*(5409+2690-5)+h*2689<= wcj q-H+1/\H<= wcj q:=by
 rcases hq with rfl | rfl<;>simp only[wcj]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 2690 q (wcj q) 5409 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,wcj]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<= W) (hH:H<= wcj q):
  rectangleDimension 1048575 (W-WF) 2689 q (wcj q-H) 5405 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,wcj,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<= count f.k 2:=by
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
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*wcu q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1696 2689=4684127280/\localMoment 1696 2689=0x9a6f96b6648:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1697 2689=4690131266/\localMoment 1697 2689=0x9aac62f8be9:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcG:
  rankKerD 1698 2689=4696139639/\localMoment 1698 2689=0x9ae93f81760:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcr:
  rankKerD 1698 2690=4697582090/\localMoment 1698 2690=0x9afdc83d9a8:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 2689 2689=12969504130/\localMoment 2689 2689=37048603760225:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcP:
  rankKerD 2691 2690=12994837206/\localMoment 2691 2690=37142695979025:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2676 2690=12832488616/\localMoment 2676 2690=36561396364495:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2673 2689=12796590114/\localMoment 2673 2689=36429934802877:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 1809 2690=5392209915/\localMoment 1809 2690=0xb6f901d58f7:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 1807 2689=5377574176/\localMoment 1807 2689=0xb658fde3efc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 1808 2689=5384071224/\localMoment 1808 2689=0xb69d1643874:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=wcj q
  wca q T H 1809 2-wca q T H 1698 2 +
   (310911*((T:ℤ)+1)+2622347250*H) <=
  wca q T H 1809 1-wca q T H 1698 1 +
   (932733*((T:ℤ)+1)+2657003300*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[wcj,wca,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,wcr.1,wcr.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q)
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
 have src:=(ufl 1048575 wt 2690 q T 5409 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2689 q (T-H) 5405 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 2691 2690 993 5409 q (T+2690*H)):ℤ)
   = 3684030*((T:ℤ)+2690*H+1)-52571856491*q:=by
  have rcpt:=ubo.uvV 2691 2690 993 5409 q (T+2690*H) (by decide) (by decide) (by
   dsimp [T,wcj]
   rcases hq with rfl|rfl<;>omega)
  rw[show ubo.usd 2691 2690 993 5409=315431138946 by decide] at rcpt
  zify at rcpt
  omega
 have zt:0<= t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[wcg,wcK,show wY=1048575 from rfl,
  show 2690-1=2689 by decide,show 5409-4=5405 by decide,
  show 5409+2690=8099 by decide,Nat.cast_add,Nat.cast_mul]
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
theorem wiy (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+301160<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+8000<=E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+0xf423709680<=4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+0xf423709680<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+0xf423709680<=4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hDen]
 ·unfold affineWeight
  linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hDen]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+wcB q <=
   0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q:=by
 unfold escapeReserve wcl
 simp only[wcB]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5667430)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=282504)
  (smallOnes:count f.k 1<=262535)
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
  exact (by decide:A6430<= ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<= wcj q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<= f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  wcg wcK (wcj q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<= wcC:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<= wcS q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<= wY:=d.message ▸ d.D.hPdeg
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
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<= wcU:=by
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund476
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund676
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
  affineMoments 1048575 2636 5275 2637 = ![3478203,6112362072,0,6409267003466364,0xafde8e9773f6183b,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgm:
  affineMoments 1048575 2636 5275 5275 = ![10433290,33623209360,0,0x7d418cac751b54,0x71a168e14b8149915,0,0,0]:=by
 apply udB 1048575 2636 5275 2637 1319 0 2636 0 2637 0 (0) (by decide) _ _ wgt
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgq:
  affineMoments 1048575 2636 5275 5276 = ![10435926,33637114260,0,0x7d4ecf6babf12e,0x71b27cc6ec6fd1c13,0,0,0]:=by
 rw[show (5276:ℕ)=5275+1 by decide,momentsNext,wgm]
 decide +kernel
private theorem wo3:
  affineMoments 1048575 2636 5275 7912 = ![13910174,55018215054,3054442594,0xccf56454f90992,0xea973b704c6fdddb8,0x1250e6c32b86b2d19,20138703198280,4026518514930]:=by
 apply udB 1048575 2636 5275 5276 1318 1 2636 2 2634 2 (-2) (by decide) _ _ wgq
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2636 5275 7912 = ![13910174,55018215054,3054442594,0xccf56454f90992,0xea973b704c6fdddb8,0x1250e6c32b86b2d19,20138703198280,4026518514930]:=
 wo3
private theorem wgp:
  affineMoments 1048575 2635 5271 2636 = ![3475566,6105410940,0,6401978223705030,0xaf9a4c44452e7e33,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgl:
  affineMoments 1048575 2635 5271 5272 = ![10422744,33571079822,0,0x7d0fd5c0799abe,0x716441b01d4e67065,0,0,0]:=by
 apply udB 1048575 2635 5271 2636 1318 0 2635 0 2636 0 (0) (by decide) _ _ wgp
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgs:
  affineMoments 1048575 2635 5271 7906 = ![13894356,54920915020,3050968346,0xcc9899784dc7c8,0xea063024b50ac5c9c,0x12485f17b7a1a9351,20102067255756,4020413103990]:=by
 apply udB 1048575 2635 5271 5272 1317 1 2634 2 2634 2 (-2) (by decide) _ _ wgl
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgn:
  affineMoments 1048575 2635 5271 7907 = ![13894356,54920915020,3050968346,0xcc9899784dc7c8,0xea063024b50ac5c9c,0x12485f17b7a1a9351,20102067255756,4020413103990]:=by
 rw[show (7907:ℕ)=7906+1 by decide,momentsNext,wgs]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2635 5271 7907 = ![13894356,54920915020,3050968346,0xcc9899784dc7c8,0xea063024b50ac5c9c,0x12485f17b7a1a9351,20102067255756,4020413103990]:=
 wgn
open ucT.Weighted udo
noncomputable abbrev base:ℕ:=1655
noncomputable abbrev wcg:ℕ:=2636
noncomputable abbrev regularDepth:ℕ:=981
noncomputable abbrev wcd:ℕ:=976
noncomputable abbrev wcb:ℕ:=116
noncomputable abbrev wcK:ℕ:=5275
abbrev wdh:ℕ:=15819
abbrev wcC:ℕ:=17257834551
abbrev wcU:ℕ:=216162799
abbrev wcj (q:ℕ):=699436215*q
abbrev wcS (q:ℕ):=699546927*q
abbrev wcB (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,827,10935588723,101,145,428100,8490354363,(if q=1 then 19423845934 else 34603596179),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base wdh wcC wcU q (wcS q)
   (wcB q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  wcj q+wcg*H<= wcS q:=by
 simp only[wcj,wcg,wcS]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5667430) (three:nFinite<=45000) (hv:nThree<=94168)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574)):
  W<= wcC:=by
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
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574))
  (wf:1048574<= WF)
  (credit:(wcg:ℤ)*G+2*(wcb:ℤ)*((nFinite:ℤ)-fitFinite)<=wcU+1) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*wcd*nThree+2*wcb*fitFinite+wcg*charge<= lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<= wcU:=by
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
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<= A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0))) =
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
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<= Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1655+r+t+b) k wcg<= l+2*r):
  (2*1655:ℤ)+2*t+2*b+wcg*(2*(k:ℤ)-1)<= l:=by
 interval_cases k<;>simp[resultantOrder,wcg] at eq ⊢<;>omega
theorem wem {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) wcg <=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*wcd*(three f).card +
   2*wcb*(Az ∩ uhD f).card+wcg*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*wcd:ℤ) else 0) +
    (if i∈uhD f then (2*wcb:ℤ) else 0)+wcg*(2*(f.k i:ℤ)-1)<= L i:=by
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
  (regular f).card*Fintype.card (ubo.TightTests 2636 s 981 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>116)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>116) ui7)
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
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2636/\missed f i marks=981:=by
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
  (i:I) (hit:i∈uhD f):missed f i marks=116:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,wcb]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=2636):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 981 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 2636 s 981 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hi:i∈wel f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 3 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=zze f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<= s) (hH:H<= T) (room:4<= J+s)
  (height:mixed q f.F<= H) (wf:wY-1<= f.WF) (surplus:wdi f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<= J+4*s/\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q wY+2*regularDepth*(regular f).card<= W f marks+s*(f.WF-(wY-1))/\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s<= lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<= wY->evalContact (ubu f.F z) P=0->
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
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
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
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 981 J q (T+s*H))) +
    Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>116)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>116) ui7):=by
  rw[uzc _ s J q _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(981:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\981=missed f i marks)\/(∃ j,e j=i/\116=missed f i marks):=by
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
  (fun _=>981) (fun _=>116) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (ubo.TightTests 2636 s 981 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>116)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>116) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  wcy f d marks↔
   0 < uo2 f d.natDegree (seedDegree d) wcK (wcj q) marks:=by
 unfold wcy wdi uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def wca (q T H m k:ℕ):ℤ:=
 (rankKerD m 2636:ℤ)*(T+1)-q*localMoment m 2636 -
  ((rankKerD (m-k) 2635:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2635)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=wca q T H 1655 2
 let a:=wca q T H 1655 1
 2097152*c+(n₀:ℤ)*(wca q T H 1655 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2631 3-c)+nReg*(wca q T H 2636 2-c) +
  nFin*(wca q T H 1771 2-c)+nSh*(wca q T H 1771 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,wca q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=wca q T H 1655 2
 let a:=wca q T H 1655 1
 have term (i:I):
   wca q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then wca q T H 1655 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then wca q T H 2631 3-c else 0) +
    (if i∈regular f then wca q T H 2636 2-c else 0) +
    (if i∈uiB f then wca q T H 1771 2-c else 0) +
    (if i∈uno f then wca q T H 1771 1-a else 0):=by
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
private theorem wd3 (q T H m k:ℕ) (height:H<= T)
  (p:q*(2636+2*m)<= T+1) (c:q*(2635+2*(m-k))<= T-H+1):
  (Fintype.card (Seeds m 2636 q T):ℤ)-Fintype.card (Seeds (m-k) 2635 q (T-H)) =
   wca q T H m k:=by
 have a:=udb m 2636 q T p
 have b:=udb (m-k) 2635 q (T-H) c
 unfold wca
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=wcj q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2636 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2635 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<= T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<= T/\q*(2636+2*m)<= T+1/\q*(2635+2*(m-k))<= T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2636 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2635 q (T-H)) =
   wca q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact wd3 q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 116,((2636:ℤ)+2*i+1))=319232:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 116,((2636:ℤ)+2*i+1)*(3*(i:ℤ)+7911+5*i+1))=2674691344:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2636 7911 T H (fun _=>116)):ℤ) -
   Fintype.card (ud7 (Fin n) 2636 7911 T H (fun _=>116) (fun _=>3)) <=
   n*(957696*((T:ℤ)+1)+2674691344*H):=by
 have single:
   (∑ i:Fin 116,(((ugH 2636 7911 T H i.val).card:ℤ)-(ugN 2636 7911 T H 3 i.val).card)) <=
    957696*((T:ℤ)+1)+2674691344*H:=by
  have hsum:(∑ i∈Finset.range 116,((2636:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(7911+5*(i:ℤ)+1)*H)) =
    957696*((T:ℤ)+1)+2674691344*H:=by
   have hsplit:(∑ i∈Finset.range 116,((2636:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(7911+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 116,((2636:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 116,((2636:ℤ)+2*i+1)*(3*(i:ℤ)+7911+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=7911+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2636:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2636 7911 T H (fun _=>116)):ℤ) =
   (n:ℤ)*(∑ i:Fin 116,((ugH 2636 7911 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2636 7911 T H (fun _=>116) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 116,((ugN 2636 7911 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 116,((2636:ℤ)+2*i+1)*(1*(i:ℤ)+7911+5*i+1))=2637459404:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2636 7911 T H (fun _=>116)):ℤ) -
   Fintype.card (ud7 (Fin n) 2636 7911 T H (fun _=>116) (fun _=>1)) <=
   n*(319232*((T:ℤ)+1)+2637459404*H):=by
 have single:
   (∑ i:Fin 116,(((ugH 2636 7911 T H i.val).card:ℤ)-(ugN 2636 7911 T H 1 i.val).card)) <=
    319232*((T:ℤ)+1)+2637459404*H:=by
  have hsum:(∑ i∈Finset.range 116,((2636:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(7911+5*(i:ℤ)+1)*H)) =
    319232*((T:ℤ)+1)+2637459404*H:=by
   have hsplit:(∑ i∈Finset.range 116,((2636:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(7911+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 116,((2636:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 116,((2636:ℤ)+2*i+1)*(1*(i:ℤ)+7911+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=7911+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2636:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2636 7911 T H (fun _=>116)):ℤ) =
   (n:ℤ)*(∑ i:Fin 116,((ugH 2636 7911 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2636 7911 T H (fun _=>116) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 116,((ugN 2636 7911 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (wcN n₁ n₂ n₄) 2636 7911 T H (fun _=>116)):ℤ) -
   Fintype.card (ud7 (wcN n₁ n₂ n₄) 2636 7911 T H (fun _=>116) ui7) <=
   n₁*(957696*((T:ℤ)+1)+2674691344*H) +
   n₂*(319232*((T:ℤ)+1)+2637459404*H) +
   n₄*(319232*((T:ℤ)+1)+2637459404*H):=by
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
 9002886423-1962*(n₀+n₁+E)+(-10)*n₃+232*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=699436215*q
 (W+1)*((T+1)*13910174-q*55018215054-h*3054442594) -
  (T+1)*0xccf56454f90992+q*0xea973b704c6fdddb8+h*0x1250e6c32b86b2d19 -
  tau*((T+1)*3054442594-q*20138703198280-h*4026518514930)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=699436215*q
 (W-WF+2)*((T-H+1)*13894356-q*54920915020-h*3050968346) -
  (T-H+1)*0xcc9899784dc7c8+q*0xea063024b50ac5c9c+h*0x12485f17b7a1a9351 -
  tau*((T-H+1)*3050968346-q*20102067255756-h*4020413103990)
def wcu (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=699436215*q
 let c:=wca q T H 1655 2
 let a:=wca q T H 1655 1
 2097152*c+n₀*(wca q T H 1655 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2631 3-c)+nReg*(wca q T H 2636 2-c) +
  f*(wca q T H 1771 1-a) +
  nReg*(3551220*((T:ℤ)+2636*H+1)-49593470730*q)+f*(957696*((T:ℤ)+1)+2674691344*H)-r₄*(638464*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*wcu q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def wct (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(5275+2636)+2636*tau<= affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(5275+2636-5)+2635*tau<= affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<= H) (hi:H<=42*q) (seed:h+5*q<= H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:wct q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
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
  1048575*(5275+2636)+2636*tau<= W/\1048575*(5271+2635)+2635*tau<= W-WF/\WF<= W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem wen (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<= H):
  q*(5275+2636)+h*2636<= wcj q+1/\q*(5275+2636-5)+h*2635<= wcj q-H+1/\H<= wcj q:=by
 rcases hq with rfl | rfl<;>simp only[wcj]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 2636 q (wcj q) 5275 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,wcj]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<= W) (hH:H<= wcj q):
  rectangleDimension 1048575 (W-WF) 2635 q (wcj q-H) 5271 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,wcj,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<= count f.k 2:=by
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
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*wcu q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1653 2635=4356272120/\localMoment 1653 2635=9649131353875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1654 2635=4361999095/\localMoment 1654 2635=9664342269770:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcG:
  rankKerD 1655 2635=4367730360/\localMoment 1655 2635=9679569481230:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcr:
  rankKerD 1655 2636=4369100700/\localMoment 1655 2636=9684692725710:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 2634 2635=12193459865/\localMoment 2634 2635=34124730603865:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcP:
  rankKerD 2636 2636=12217773012/\localMoment 2636 2636=34213200030591:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2631 2636=12165705412/\localMoment 2631 2636=34030332782866:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2628 2635=12131073570/\localMoment 2628 2635=33905789270925:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 1771 2636=5063505062/\localMoment 1771 2636=0xa84bea33d55:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 1769 2635=5049468980/\localMoment 1769 2635=0xa7b59d92c70:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 1770 2635=5055700265/\localMoment 1770 2635=0xa7f59461481:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=wcj q
  wca q T H 1771 2-wca q T H 1655 2 +
   (319232*((T:ℤ)+1)+2637459404*H) <=
  wca q T H 1771 1-wca q T H 1655 1 +
   (957696*((T:ℤ)+1)+2674691344*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[wcj,wca,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,wcr.1,wcr.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q)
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
 have src:=(ufl 1048575 wt 2636 q T 5275 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2635 q (T-H) 5271 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 2636 2636 981 5275 q (T+2636*H)):ℤ)
   = 3551220*((T:ℤ)+2636*H+1)-49593470730*q:=by
  have rcpt:=ubo.uvV 2636 2636 981 5275 q (T+2636*H) (by decide) (by decide) (by
   dsimp [T,wcj]
   rcases hq with rfl|rfl<;>omega)
  rw[show ubo.usd 2636 2636 981 5275=297560824380 by decide] at rcpt
  zify at rcpt
  omega
 have zt:0<= t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[wcg,wcK,show wY=1048575 from rfl,
  show 2636-1=2635 by decide,show 5275-4=5271 by decide,
  show 5275+2636=7911 by decide,Nat.cast_add,Nat.cast_mul]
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
theorem wiy (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+309160<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+8000)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+0xf423709680<=4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+0xf423709680<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+0xf423709680<=4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hEhi,hDen]
 ·unfold affineWeight
  linarith only[hr_le,hNo,hMark,hGlo,hn0,hn3,hEhi,hDen]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hGlo,hn0,hn3,hE,hf,hr,hTilt,hDen]
 ·linarith only[hGlo,hn0,hn3,hE,hf,hr,hTilt,hDen]
 ·linarith only[hGlo,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn0,hn3,hE,hf,hr,hTilt,hDen]
 ·linarith only[hGlo,hn0,hn3,hE,hf,hr,hTilt,hDen]
 ·linarith only[hGlo,hn3,hE,hf,hr,hInvoice,hTilt,hDen]
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+wcB q <=
   0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q:=by
 unfold escapeReserve wcl
 simp only[wcB]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5667430)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=282504)
  (smallOnes:count f.k 1<=262535)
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
  exact (by decide:A6430<= ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<= wcj q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<= f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  wcg wcK (wcj q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<= wcC:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<= wcS q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<= wY:=d.message ▸ d.D.hPdeg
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
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<= wcU:=by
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund676
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund776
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
  affineMoments 1048575 2740 5557 2741 = ![3757911,6864450760,0,7197888023441620,0xcd4cece8b29c4201,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgm:
  affineMoments 1048575 2740 5557 5557 = ![11475159,38879454792,0,0x90d64a1476e754,0x8a435d95651960001,0,0,0]:=by
 apply udB 1048575 2740 5557 2741 1408 0 2740 0 2741 0 (0) (by decide) _ _ wgt
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgq:
  affineMoments 1048575 2740 5557 5558 = ![11477899,38894680972,0,0x90e4cf67955022,0x8a5710d6b94aeffa7,0,0,0]:=by
 rw[show (5558:ℕ)=5557+1 by decide,momentsNext,wgm]
 decide +kernel
private theorem wo3:
  affineMoments 1048575 2740 5557 8298 = ![15231699,63184894682,3430347110,0xeb61bc1bf16ff6,0x11ab7647d44ae8eaba,0x159cb7c41a27b062f,23762871548180,4700432657910]:=by
 apply udB 1048575 2740 5557 5558 1370 1 2740 2 2738 2 (-2) (by decide) _ _ wgq
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2740 5557 8298 = ![15231699,63184894682,3430347110,0xeb61bc1bf16ff6,0x11ab7647d44ae8eaba,0x159cb7c41a27b062f,23762871548180,4700432657910]:=
 wo3
private theorem wgp:
  affineMoments 1048575 2739 5553 2740 = ![3755170,6856940420,0,7190012872431290,0xcd0043e92574e3b9,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgl:
  affineMoments 1048575 2739 5553 5554 = ![11464123,38822114738,0,0x909f9b0fa35435,0x89fc993b42d265389,0,0,0]:=by
 apply udB 1048575 2739 5553 2740 1407 0 2739 0 2740 0 (0) (by decide) _ _ wgp
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgs:
  affineMoments 1048575 2739 5553 8292 = ![15215183,63078344228,3426593310,0xeafc1ed8b88c1b,0x11a10b86658098ba9e,0x159312c148e30e30f,23721448367920,4693575717490]:=by
 apply udB 1048575 2739 5553 5554 1369 1 2738 2 2738 2 (-2) (by decide) _ _ wgl
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgn:
  affineMoments 1048575 2739 5553 8293 = ![15215183,63078344228,3426593310,0xeafc1ed8b88c1b,0x11a10b86658098ba9e,0x159312c148e30e30f,23721448367920,4693575717490]:=by
 rw[show (8293:ℕ)=8292+1 by decide,momentsNext,wgs]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2739 5553 8293 = ![15215183,63078344228,3426593310,0xeafc1ed8b88c1b,0x11a10b86658098ba9e,0x159312c148e30e30f,23721448367920,4693575717490]:=
 wgn
open ucT.Weighted udo
noncomputable abbrev base:ℕ:=1755
noncomputable abbrev wcg:ℕ:=2740
noncomputable abbrev regularDepth:ℕ:=1012
noncomputable abbrev wcd:ℕ:=38
noncomputable abbrev wcb:ℕ:=107
noncomputable abbrev wcK:ℕ:=5557
abbrev wdh:ℕ:=16517
abbrev wcC:ℕ:=17856090407
abbrev wcU:ℕ:=232391999
abbrev wcj (q:ℕ):=650689103*q
abbrev wcS (q:ℕ):=650804183*q
abbrev wcB (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,889,11094952115,103,136,428109,9126186306,(if q=1 then 20219041269 else 35876072018),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base wdh wcC wcU q (wcS q)
   (wcB q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  wcj q+wcg*H<= wcS q:=by
 simp only[wcj,wcg,wcS]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5667430) (three:nFinite<=45000) (hv:nThree<=94168)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574)):
  W<= wcC:=by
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
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574))
  (wf:1048574<= WF)
  (credit:(wcg:ℤ)*G+2*(wcb:ℤ)*((nFinite:ℤ)-fitFinite)<=wcU+1) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*wcd*nThree+2*wcb*fitFinite+wcg*charge<= lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<= wcU:=by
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
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<= A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0))) =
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
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<= Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1755+r+t+b) k wcg<= l+2*r):
  (2*1755:ℤ)+2*t+2*b+wcg*(2*(k:ℤ)-1)<= l:=by
 interval_cases k<;>simp[resultantOrder,wcg] at eq ⊢<;>omega
theorem wem {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) wcg <=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*wcd*(three f).card +
   2*wcb*(Az ∩ uhD f).card+wcg*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*wcd:ℤ) else 0) +
    (if i∈uhD f then (2*wcb:ℤ) else 0)+wcg*(2*(f.k i:ℤ)-1)<= L i:=by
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
  (regular f).card*Fintype.card (ubo.TightTests 2767 s 1012 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>107)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>107) ui7)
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
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2767/\missed f i marks=1012:=by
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
  (i:I) (hit:i∈uhD f):missed f i marks=107:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,wcb]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=2767):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 1012 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 2767 s 1012 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hi:i∈wel f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 3 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=zze f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<= s) (hH:H<= T) (room:4<= J+s)
  (height:mixed q f.F<= H) (wf:wY-1<= f.WF) (surplus:wdi f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<= J+4*s/\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q wY+2*regularDepth*(regular f).card<= W f marks+s*(f.WF-(wY-1))/\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s<= lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<= wY->evalContact (ubu f.F z) P=0->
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
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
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
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 1012 J q (T+s*H))) +
    Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>107)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>107) ui7):=by
  rw[uzc _ s J q _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1012:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\1012=missed f i marks)\/(∃ j,e j=i/\107=missed f i marks):=by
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
  (fun _=>1012) (fun _=>107) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (ubo.TightTests 2767 s 1012 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>107)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>107) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  wcy f d marks↔
   0 < uo2 f d.natDegree (seedDegree d) wcK (wcj q) marks:=by
 unfold wcy wdi uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def wca (q T H m k:ℕ):ℤ:=
 (rankKerD m 2740:ℤ)*(T+1)-q*localMoment m 2740 -
  ((rankKerD (m-k) 2739:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2739)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=wca q T H 1755 2
 let a:=wca q T H 1755 1
 2097152*c+(n₀:ℤ)*(wca q T H 1755 0-c)+n₁*(a-c) +
  n₃*(wca q T H 1793 3-c)+nReg*(wca q T H 2767 2-c) +
  nFin*(wca q T H 1862 2-c)+nSh*(wca q T H 1862 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,wca q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=wca q T H 1755 2
 let a:=wca q T H 1755 1
 have term (i:I):
   wca q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then wca q T H 1755 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then wca q T H 1793 3-c else 0) +
    (if i∈regular f then wca q T H 2767 2-c else 0) +
    (if i∈uiB f then wca q T H 1862 2-c else 0) +
    (if i∈uno f then wca q T H 1862 1-a else 0):=by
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
private theorem wd3 (q T H m k:ℕ) (height:H<= T)
  (p:q*(2740+2*m)<= T+1) (c:q*(2739+2*(m-k))<= T-H+1):
  (Fintype.card (Seeds m 2740 q T):ℤ)-Fintype.card (Seeds (m-k) 2739 q (T-H)) =
   wca q T H m k:=by
 have a:=udb m 2740 q T p
 have b:=udb (m-k) 2739 q (T-H) c
 unfold wca
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=wcj q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2740 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2739 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<= T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<= T/\q*(2740+2*m)<= T+1/\q*(2739+2*(m-k))<= T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2740 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2739 q (T-H)) =
   wca q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact wd3 q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 107,((2740:ℤ)+2*i+1))=304629:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 107,((2740:ℤ)+2*i+1)*(3*(i:ℤ)+8297+5*i+1))=2658607386:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2740 8297 T H (fun _=>107)):ℤ) -
   Fintype.card (ud7 (Fin n) 2740 8297 T H (fun _=>107) (fun _=>3)) <=
   n*(913887*((T:ℤ)+1)+2658607386*H):=by
 have single:
   (∑ i:Fin 107,(((ugH 2740 8297 T H i.val).card:ℤ)-(ugN 2740 8297 T H 3 i.val).card)) <=
    913887*((T:ℤ)+1)+2658607386*H:=by
  have hsum:(∑ i∈Finset.range 107,((2740:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8297+5*(i:ℤ)+1)*H)) =
    913887*((T:ℤ)+1)+2658607386*H:=by
   have hsplit:(∑ i∈Finset.range 107,((2740:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8297+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 107,((2740:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 107,((2740:ℤ)+2*i+1)*(3*(i:ℤ)+8297+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=8297+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2740:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2740 8297 T H (fun _=>107)):ℤ) =
   (n:ℤ)*(∑ i:Fin 107,((ugH 2740 8297 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2740 8297 T H (fun _=>107) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 107,((ugN 2740 8297 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 107,((2740:ℤ)+2*i+1)*(1*(i:ℤ)+8297+5*i+1))=2625908400:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2740 8297 T H (fun _=>107)):ℤ) -
   Fintype.card (ud7 (Fin n) 2740 8297 T H (fun _=>107) (fun _=>1)) <=
   n*(304629*((T:ℤ)+1)+2625908400*H):=by
 have single:
   (∑ i:Fin 107,(((ugH 2740 8297 T H i.val).card:ℤ)-(ugN 2740 8297 T H 1 i.val).card)) <=
    304629*((T:ℤ)+1)+2625908400*H:=by
  have hsum:(∑ i∈Finset.range 107,((2740:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8297+5*(i:ℤ)+1)*H)) =
    304629*((T:ℤ)+1)+2625908400*H:=by
   have hsplit:(∑ i∈Finset.range 107,((2740:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8297+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 107,((2740:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 107,((2740:ℤ)+2*i+1)*(1*(i:ℤ)+8297+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=8297+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2740:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2740 8297 T H (fun _=>107)):ℤ) =
   (n:ℤ)*(∑ i:Fin 107,((ugH 2740 8297 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2740 8297 T H (fun _=>107) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 107,((ugN 2740 8297 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (wcN n₁ n₂ n₄) 2740 8297 T H (fun _=>107)):ℤ) -
   Fintype.card (ud7 (wcN n₁ n₂ n₄) 2740 8297 T H (fun _=>107) ui7) <=
   n₁*(913887*((T:ℤ)+1)+2658607386*H) +
   n₂*(304629*((T:ℤ)+1)+2625908400*H) +
   n₄*(304629*((T:ℤ)+1)+2625908400*H):=by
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
 9428273847-2024*(n₀+n₁+E)+(-1948)*n₃+214*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=650689103*q
 (W+1)*((T+1)*15231699-q*63184894682-h*3430347110) -
  (T+1)*0xeb61bc1bf16ff6+q*0x11ab7647d44ae8eaba+h*0x159cb7c41a27b062f -
  tau*((T+1)*3430347110-q*23762871548180-h*4700432657910)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=650689103*q
 (W-WF+2)*((T-H+1)*15215183-q*63078344228-h*3426593310) -
  (T-H+1)*0xeafc1ed8b88c1b+q*0x11a10b86658098ba9e+h*0x159312c148e30e30f -
  tau*((T-H+1)*3426593310-q*23721448367920-h*4693575717490)
def wcu (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=650689103*q
 let c:=wca q T H 1755 2
 let a:=wca q T H 1755 1
 2097152*c+n₀*(wca q T H 1755 0-c)+n₁*(a-c) +
  n₃*(wca q T H 1793 3-c)+nReg*(wca q T H 2767 2-c) +
  f*(wca q T H 1862 1-a) +
  nReg*(3820300*((T:ℤ)+2740*H+1)-55718250214*q)+f*(913887*((T:ℤ)+1)+2658607386*H)-r₄*(609258*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*wcu q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def wct (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(5557+2740)+2740*tau<= affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(5557+2740-5)+2739*tau<= affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<= H) (hi:H<=42*q) (seed:h+5*q<= H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:wct q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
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
  1048575*(5557+2740)+2740*tau<= W/\1048575*(5553+2739)+2739*tau<= W-WF/\WF<= W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem wen (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<= H):
  q*(5557+2740)+h*2740<= wcj q+1/\q*(5557+2740-5)+h*2739<= wcj q-H+1/\H<= wcj q:=by
 rcases hq with rfl | rfl<;>simp only[wcj]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 2740 q (wcj q) 5557 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,wcj]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<= W) (hH:H<= wcj q):
  rectangleDimension 1048575 (W-WF) 2739 q (wcj q-H) 5553 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,wcj,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<= count f.k 2:=by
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
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*wcu q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1753 2739=5110254444/\localMoment 1753 2739=0xacb777f9090:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1754 2739=5116597785/\localMoment 1754 2739=0xacf969923e1:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcG:
  rankKerD 1755 2739=5122945620/\localMoment 1755 2739=0xad3b6c50ab9:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcr:
  rankKerD 1755 2740=5124486510/\localMoment 1755 2740=0xad51dd1bd19:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 2765 2739=14000917435/\localMoment 2765 2739=40960679959395:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcP:
  rankKerD 2767 2740=14027557788/\localMoment 2767 2740=41062080047127:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 1793 2740=5369111605/\localMoment 1793 2740=0xb7516dd9ee2:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 1790 2739=5347958835/\localMoment 1790 2739=0xb66c4dbe148:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 1862 2740=5830074684/\localMoment 1862 2740=0xca77bb2d6a4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 1860 2739=5814675890/\localMoment 1860 2739=0xc9cb42d62e5:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 1861 2739=5821505760/\localMoment 1861 2739=0xca1499a9443:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=wcj q
  wca q T H 1862 2-wca q T H 1755 2 +
   (304629*((T:ℤ)+1)+2625908400*H) <=
  wca q T H 1862 1-wca q T H 1755 1 +
   (913887*((T:ℤ)+1)+2658607386*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[wcj,wca,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,wcr.1,wcr.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q)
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
 have src:=(ufl 1048575 wt 2740 q T 5557 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2739 q (T-H) 5553 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 2767 2740 1012 5557 q (T+2740*H)):ℤ)
   = 3820300*((T:ℤ)+2740*H+1)-55718250214*q:=by
  have rcpt:=ubo.uvV 2767 2740 1012 5557 q (T+2740*H) (by decide) (by decide) (by
   dsimp [T,wcj]
   rcases hq with rfl|rfl<;>omega)
  rw[show ubo.usd 2767 2740 1012 5557=334309501284 by decide] at rcpt
  zify at rcpt
  omega
 have zt:0<= t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[wcg,wcK,show wY=1048575 from rfl,
  show 2740-1=2739 by decide,show 5557-4=5553 by decide,
  show 5557+2740=8297 by decide,Nat.cast_add,Nat.cast_mul]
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
theorem wiy (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+309160<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+8000<=E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+0xf423709680<=4000146*t+6231389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+0xf423709680<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hDen:3936928*n₃+383376*E+1013588*tau+0xf423709680<=4000146*t+6241389*n₀+3024636*n₁+56791*f+224671*r₄):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hDen]
 ·unfold affineWeight
  linarith only[hr_le,hfhi,hNo,hMark,hGlo,hn0,hn3,hDen]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
 ·linarith only[hGlo,hn3,hf,hr,hElo,hInvoice,hTilt,hDen]
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+wcB q <=
   0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q:=by
 unfold escapeReserve wcl
 simp only[wcB]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5667430)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=282504)
  (smallOnes:count f.k 1<=262535)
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
  exact (by decide:A6430<= ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<= wcj q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<= f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  wcg wcK (wcj q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<= wcC:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<= wcS q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<= wY:=d.message ▸ d.D.hPdeg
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
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<= wcU:=by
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFourstrongdenrefund776
