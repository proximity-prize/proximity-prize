import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x4
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x5
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyZero76
import ProximityPrize.SubmissionBinaryLower.CrossPrelude76
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.CutSumF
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
   ![2552670,3842619240,0,0xe509a1ef16ce4,0x5eb5c7b239d2317f,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDce:
  affineMoments 1048575 2258 4504 4505 =
   ![7625261,20995586268,0,0x4e36ece284dd24,0x3c9ca69d6d8246250,0,0,0]:=by
 apply udB 1048575 2258 4504 2259 1123 0 2258 0 2259 0 0 (by decide) _ _ uDcB
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDci:
  affineMoments 1048575 2258 4504 6763 =
   ![10174543,34397587375,1920034979,0x80240dcc26a796,0x7d59339bfd2641c7a,0x9d64d4da83bdf47a,0x9d64e1a5d4d,2168200456581]:=by
 apply udB 1048575 2258 4504 4505 1129 1 2257 2 2257 2 (-2) (by decide) _ _ uDce
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2258 4504 6763 =
   ![10174543,34397587375,1920034979,0x80240dcc26a796,0x7d59339bfd2641c7a,0x9d64d4da83bdf47a,0x9d64e1a5d4d,2168200456581]:=
 uDci
private theorem uBew:
  affineMoments 1048575 2257 4500 2258 =
   ![2550411,3837518418,0,0xe4bbcce062c85,0x5e8adf9e7ed46b91,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBfQ:
  affineMoments 1048575 2257 4500 4500 =
   ![7611726,20937171706,0,0x4dff3788eff0dc,0x3c612f135a5f1b3a0,0,0,0]:=by
 apply udB 1048575 2257 4500 2258 1121 0 2257 0 2258 0 0 (by decide) _ _ uBew
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfR:
  affineMoments 1048575 2257 4500 4501 =
   ![7613983,20947328206,0,0x4e08e7256e1e20,0x3c6bd34207fe562f0,0,0,0]:=by
 rw[show (4501:ℕ)=4500+1 by decide,momentsNext,uBfQ]
 decide +kernel
private theorem uBfY:
  affineMoments 1048575 2257 4500 6757 =
   ![10161007,34326419646,1917483440,0x7fe02ee28b4350,0x7cfe88f10fda8bad4,0x9d0f21e83971a824,0x9d0f2eacd80,2164357841856]:=by
 apply udB 1048575 2257 4500 4501 1128 1 2257 2 2255 2 (-2) (by decide) _ _ uBfR
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfZ:
  affineMoments 1048575 2257 4500 6758 =
   ![10161008,34326426403,1917485697,0x7fe03088db201a,0x7cfe8ba9bb7975a86,0x9d0f30737f8b390e,0x9d0f3d381f5,2164362935905]:=by
 rw[show (6758:ℕ)=6757+1 by decide,momentsNext,uBfY]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2257 4500 6758 =
   ![10161008,34326426403,1917485697,0x7fe03088db201a,0x7cfe8ba9bb7975a86,0x9d0f30737f8b390e,0x9d0f3d381f5,2164362935905]:=
 uBfZ
open ucT.Weighted udo
abbrev base:ℕ:=1410
abbrev wcg:ℕ:=2258
abbrev regularDepth:ℕ:=1002
abbrev wcd:ℕ:=842
abbrev wcb:ℕ:=120
abbrev wcK:ℕ:=4504
abbrev wdh:ℕ:=13536
abbrev wcC:ℕ:=14763388159
abbrev wcU:ℕ:=194375399
abbrev wcj (q:ℕ):=777648498*q
abbrev wcS (q:ℕ):=777743334*q
abbrev wcB (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,744,10860258316,87,158,428087,7636729649,(if q=1 then 18494890813 else 33172493536),0,0⟩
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
  (full:nFinite<= fitFinite+45000) (wf:1048574<= WF)
  (gap:G<81301) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*wcd*nThree+2*wcb*fitFinite+wcg*charge<= lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<= wcU:=by
 have sp:1<=2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite):=by
  simp only[base,A6430,regularDepth,wcd,wcb]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,wcd,wcb,wcg,wcU] at raw order ⊢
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
theorem fit_load {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<= Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1410+r+t+b) k wcg<= l+2*r):
  (2*1410:ℤ)+2*t+2*b+wcg*(2*(k:ℤ)-1)<= l:=by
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
abbrev wcN (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:wcN n₁ n₂ n₄->ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def wdi {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2412 s 1002 J (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120) ui7)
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
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2412/\missed f i marks=1002:=by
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
  (i:I) (hit:i∈uhD f):missed f i marks=120:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,wcb]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J T:ℕ)
  (h: ∀ i,m i=2412):
  (∑ i,Fintype.card (ubo.Tests (m i) s 1002 J T)) =
   Fintype.card R*Fintype.card (ubo.Tests 2412 s 1002 J T):=by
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
    (∑ j,Fintype.card (ubo.Tests (primary f (r j) marks) s 1002 J (T+s*H))) +
    Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120) ui7):=by
  rw[uzc _ s J _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1002:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\1002=missed f i marks)\/(∃ j,e j=i/\120=missed f i marks):=by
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
  (fun i=>primary f i marks) (fun i=>missed f i marks)
  (fun _=>1002) (fun _=>120) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=>exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at loss
 exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩
noncomputable def uo2 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=wcg
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2412 s 1002 J (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  wcy f d marks↔
   0 < uo2 f d.natDegree (seedDegree d) wcK (wcj q) marks:=by
 unfold wcy wdi uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def wca (q T H m k:ℕ):ℤ:=
 (rankKerD m 2258:ℤ)*(T+1)-q*localMoment m 2258 -
  ((rankKerD (m-k) 2257:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2257)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=wca q T H 1410 2
 let a:=wca q T H 1410 1
 2097152*c+(n₀:ℤ)*(wca q T H 1410 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2252 3-c)+nReg*(wca q T H 2412 2-c) +
  nFin*(wca q T H 1530 2-c)+nSh*(wca q T H 1530 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,wca q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=wca q T H 1410 2
 let a:=wca q T H 1410 1
 have term (i:I):
   wca q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then wca q T H 1410 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then wca q T H 2252 3-c else 0) +
    (if i∈regular f then wca q T H 2412 2-c else 0) +
    (if i∈uiB f then wca q T H 1530 2-c else 0) +
    (if i∈uno f then wca q T H 1530 1-a else 0):=by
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
  (p:q*(2258+2*m)<= T+1) (c:q*(2257+2*(m-k))<= T-H+1):
  (Fintype.card (Seeds m 2258 q T):ℤ)-Fintype.card (Seeds (m-k) 2257 q (T-H)) =
   wca q T H m k:=by
 have a:=udb m 2258 q T p
 have b:=udb (m-k) 2257 q (T-H) c
 unfold wca
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=wcj q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2258 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2257 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<= T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<= T/\q*(2258+2*m)<= T+1/\q*(2257+2*(m-k))<= T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2258 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2257 q (T-H)) =
   wca q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact wd3 q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1))=285360:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*(i:ℤ)+6762+5*i+1))=2068024880:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ) -
   Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>3)) <=
   n*(856080*((T:ℤ)+1)+2068024880*H):=by
 have single:
   (∑ i:Fin 120,(((ugH 2258 6762 T H i.val).card:ℤ)-(ugN 2258 6762 T H 3 i.val).card)) <=
    856080*((T:ℤ)+1)+2068024880*H:=by
  have hsum:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
    856080*((T:ℤ)+1)+2068024880*H:=by
   have hsplit:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*(i:ℤ)+6762+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=6762+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2258:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugH 2258 6762 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugN 2258 6762 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*(i:ℤ)+6762+5*i+1))=2033491080:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ) -
   Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>1)) <=
   n*(285360*((T:ℤ)+1)+2033491080*H):=by
 have single:
   (∑ i:Fin 120,(((ugH 2258 6762 T H i.val).card:ℤ)-(ugN 2258 6762 T H 1 i.val).card)) <=
    285360*((T:ℤ)+1)+2033491080*H:=by
  have hsum:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
    285360*((T:ℤ)+1)+2033491080*H:=by
   have hsplit:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*(i:ℤ)+6762+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=6762+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2258:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugH 2258 6762 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugN 2258 6762 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (wcN n₁ n₂ n₄) 2258 6762 T H (fun _=>120)):ℤ) -
   Fintype.card (ud7 (wcN n₁ n₂ n₄) 2258 6762 T H (fun _=>120) ui7) <=
   n₁*(856080*((T:ℤ)+1)+2068024880*H) +
   n₂*(285360*((T:ℤ)+1)+2033491080*H) +
   n₄*(285360*((T:ℤ)+1)+2033491080*H):=by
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
 8367325007-2004*(n₀+n₁+E)-320*n₃+240*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=777648498*q
 (W+1)*((T+1)*10174543-q*34397587375-h*1920034979) -
  (T+1)*0x80240dcc26a796+q*0x7d59339bfd2641c7a+h*0x9d64d4da83bdf47a -
  tau*((T+1)*1920034979-q*0x9d64e1a5d4d-h*2168200456581)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=777648498*q
 (W-WF+2)*((T-H+1)*10161008-q*34326426403-h*1917485697) -
  (T-H+1)*0x7fe03088db201a+q*0x7cfe8ba9bb7975a86+h*0x9d0f30737f8b390e -
  tau*((T-H+1)*1917485697-q*0x9d0f3d381f5-h*2164362935905)
def wcu (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=777648498*q
 let c:=wca q T H 1410 2
 let a:=wca q T H 1410 1
 2097152*c+n₀*(wca q T H 1410 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2252 3-c)+nReg*(wca q T H 2412 2-c) +
  f*(wca q T H 1530 1-a) +
  nReg*2945880*((T:ℤ)+2258*H+1)+f*(856080*((T:ℤ)+1)+2068024880*H)-r₄*(570720*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*wcu q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def wct (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(4504+2258)+2258*tau<= affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(4504+2258-5)+2257*tau<= affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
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
  1048575*(4504+2258)+2258*tau<= W/\1048575*(4500+2257)+2257*tau<= W-WF/\WF<= W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem wen (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<= H):
  q*(4504+2258)+h*2258<= wcj q+1/\q*(4504+2258-5)+h*2257<= wcj q-H+1/\H<= wcj q:=by
 rcases hq with rfl | rfl<;>simp only[wcj]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 2258 q (wcj q) 4504 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,wcj]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<= W) (hH:H<= wcj q):
  rectangleDimension 1048575 (W-WF) 2257 q (wcj q-H) 4500 tau h 2 =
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
  rankKerD 1408 2257=2705009472/\localMoment 1408 2257=5119566692064:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1409 2257=2709182930/\localMoment 1409 2257=5129033268505:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcG:
  rankKerD 1410 2257=2713360055/\localMoment 1410 2257=5138511733360:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcr:
  rankKerD 1410 2258=2714354810/\localMoment 1410 2258=5141692296680:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 2410 2257=8892388651/\localMoment 2410 2257=22152670509500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcP:
  rankKerD 2412 2258=8911990203/\localMoment 2412 2258=22216442870532:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2252 2258=7634311528/\localMoment 2252 2258=18284179914877:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2249 2257=7608929250/\localMoment 2249 2257=18206034799875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 1530 2258=3242703930/\localMoment 1530 2258=6368683792290:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 1528 2257=3232287652/\localMoment 1528 2257=6342919449614:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 1529 2257=3236908290/\localMoment 1529 2257=6353875910415:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=wcj q
  wca q T H 1530 2-wca q T H 1410 2 +
   (285360*((T:ℤ)+1)+2033491080*H) <=
  wca q T H 1530 1-wca q T H 1410 1 +
   (856080*((T:ℤ)+1)+2068024880*H):=by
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
 have zt:0<= t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[wcg,wcK,show wY=1048575 from rfl,
  show 2258-1=2257 by decide,show 4504-4=4500 by decide,
  show 4504+2258=6762 by decide,Nat.cast_add,Nat.cast_mul]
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
def uos (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD localMoment in
theorem ux3 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau:0<= tau)
  (hf:0<= f) (hr:0<= r₄) (tauCap:tau<=424556) (hfail:uos q corner t n₀ n₁ n₃ E f r₄ tau<=0):
  -0xf44767b880+4000000*t+6291243*n₀+3002490*n₁-3936928*n₃-1003588*tau+113583*f+449343*r₄-283376*E<=0:=by
 rcases hq with rfl | rfl<;>fin_cases corner <;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,wcu,wca,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,
   wcr.1,wcr.2,usM.1,usM.2,wcP.1,wcP.2,
   usO.1,usO.2,usN.1,usN.2] at hfail <;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr,tauCap]
private theorem zcO (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E)
  (htau:0<= tau) (hf:0<= f) (hr:0<= r₄)
  (tauCap:tau<=424556)
  (hh:4002410*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=ux3 q hq corner hn0 hn1 hn3 hE htau hf hr tauCap bad
 linarith only[hc,hh,htau,hf,hr,hE,hn0,hn1,hn3,tauCap]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<= t) (hthi:t<=424556)
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau0:0<= tau)
  (h01:t+2*(n₀+n₁)<=527181) (hEn3:E+n₃<=282504) (htau_le:tau<= t)
  (hf:0<= f) (hr:0<= r₄) (hr_le:r₄<= f)
  (zZO:1000*t+1317*(n₀+n₁)<=321267000+1145*n₃) (ev47:E+3*n₃ <=282504)
  (hineq:4002410*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;omega
 ·unfold affineWeight;omega
 ·exact ⟨zcO q hq 0 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq,
   zcO q hq 1 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq,
   zcO q hq 2 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq⟩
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
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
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
  have eq:(uhD f).card<=(Az z ∩ uhD f).card+45000:=by omega
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADf
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
def wfy:Rate:=⟨6226243,2925490,3936928,954588,76791,383376,244671⟩
private theorem qvA {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+76791*(i)+244671*(m)-954588*((a%2))+2925490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have f26:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f31:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f32:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f33:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f34:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f35:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f38:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f39:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f40:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f42:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+76791*(i)+244671*(m)-954588*((a%2))+2925490):=by clear*-zB;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (((wci 2 τ)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 15 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4)))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_B 2 (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2))))) (_L (_p _v0)))) (_B 4 (_L (_p (_s (_n 1) _v0))) (_B 5 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))))) (_B 9 (_B 7 (_L (_p (_g (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 8 (_L (_p _v1)) (_L (_p _v6)))) (_B 11 (_B 10 (_L (_p _v7)) (_L (_p _v8))) (_B 12 (_L (_p (_s _v6 (_m 2 _v9)))) (_L (_p (_g (_s _v6 (_m 2 _v9))))))))) (_B 20 (_B 16 (_B 14 (_L (_p (_a _v4 (_n 1)))) (_B 15 (_L (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 8)))) (_L (_p _v11)))) (_B 18 (_B 17 (_L (_p (_a (_s _v11 _v6) (_n 2)))) (_L (_al (_p (_s (_n 3) _v6)) (_al (_p (_s _v6 (_n 5))) (_p (_s _v11 _v6)))))) (_B 19 (_L (_al (_p (_s (_n 7) _v6)) (_al (_p (_s _v6 (_n 9))) (_p (_s _v11 _v6))))) (_L (_p _v5))))) (_B 23 (_B 21 (_L (_p (_s (_n 1) _v5))) (_B 22 (_L (_al (_bo (_p (_g _v6)) (_p (_g _v5))) (_bo (_p (_s _v6 (_n 1))) (_p (_s _v5 (_n 1)))))) (_L (_al (_p (_g _v6)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 4 _v4)) (_m 4 _v1)) (_n 12))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_m 16 _v6)) (_m 3 _v4)) (_n 11))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 3 _v1)) (_m 32 _v6)) (_n 15))))))))) (_B 25 (_B 24 (_L (_al (_p (_s _v6 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_n 11))))) (_L (_al (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 7))) (_bo (_p (_s (_s _v4 _v1) (_n 1))) (_p (_s _v6 (_n 1))))))) (_B 26 (_L (_p (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12)))) (_L (_p (_g (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12)))))))))) (_B 41 (_B 34 (_B 30 (_B 28 (_L (_p (_s _v3 (_m 2 _v13)))) (_B 29 (_L (_p (_g (_s _v3 (_m 2 _v13))))) (_L (_p (_s (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3) (_m 2 _v14)))))) (_B 32 (_B 31 (_L (_p (_a (_s (_n 1) (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_m 2 _v14)))) (_L (_p (_s _v14 (_m 2 _v15))))) (_B 33 (_L (_p (_a (_s (_n 1) _v14) (_m 2 _v15)))) (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_p (_s (_s (_m 2 _v14) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) _v3))))))))))))) (_B 37 (_B 35 (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p _v14) (_p (_s (_m 2 _v15) _v14)))))))))) (_B 36 (_L (_al (_p (_s (_n 1) _v6)) (_al (_p (_s _v6 (_n 3))) (_al (_p (_s (_n 1) _v3)) (_al (_p (_s _v3 (_n 3))) (_al (_p (_s (_s (_n 3) _v1) _v5)) (_al (_p (_s (_a _v1 _v5) (_n 5))) (_al (_p (_s _v10 (_n 1))) (_al (_p (_s (_g _v10) (_n 1))) (_al (_p (_s (_g _v5) (_n 1))) (_p (_s _v5 (_n 2))))))))))))) (_L (_p (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6))) (_m 2257344 _v4)) (_m 227312 _v5)) (_m 2257169 _v6)) (_m 2906816 _v11)) (_m 76791 _v7)) (_m 244671 _v8)) (_m 954588 _v0)) (_n 2925490))))))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))))) (_B 48 (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0)))) (_B 51 (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))))))) (_E _v3 (-1) (_V 5 0x225010701050113010d) (_J 21 (_J 24 (_E _v10 (-1) (_E _v1 1 (_V 4 0x828142708080118) (_E _v3 0 (_V 5 0x229012801050113010d) (_E _v13 0 (_V 3 0x22a0129011c) (_J 23 (_Z 21 23) (_E _v14 1 (_V 13 0x72d0800eaff25e003aa012bf70e2489c7003860e90dc0e0ce5a10039e7e4bc00e6c18c6e03987e4b110e544dfa403932c5ac00e3c0eeefc38a0124) (_E _v15 0 (_V 3 0x22c012b0120) (_E _v2 1 (_V 13 0x89c7000ea9138e003ad012bf70e2489c70038631029c0e0d138e0039b2271c00e000d4ba039825e9b00e9889c4443952c5ac00e3c0eeefc38a0124) (_E _v1 4 (_V 13 0x89c7000ea8c40a703ae1d21b80eb404afdc3892271c00e19138e0039b0e90dc0e040d4ba039825e9b00e9889c4443952c5ac00e3c0eeefc38a0124) (_E _v12 1 (_V 6 0x282f0c2e141a011820151413) (_E _v10 (-3) (_E _v2 3 (_E _v13 1 (_V 8 0x4320130022f02080105021c0119010d) (_V 14 0x2271c003b294a9400ec613d1003af012bf70e251fafbc3882271c00e196395f038344e3800e6d09e8803994a54a00e01a18f403a62c5ac00e3c0eeefc38a0124)) (_E _v3 3 (_V 7 0x23202310105010201010113010d) (_E _v15 1 (_V 14 0x51af0404b39692840ec87486e03b1012bf70e2489c700386a35e080e8146bc1039e0e90dc0e041da1d4398a522b10e54af15503932c5ac00e3c0eeefc38a0124) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-1) (_V 12 0x2dafb403b444e3800ec87486e03b1012bf70e2489c7003860e90dc0e04c40a7039725e9b00e9889c4443952c5ac00e3c0eeefc38a0124) (_E _v13 2 (_E _v10 (-4) (_V 8 0x1436203508080805101c01180813080d) (_V 11 0x427a200ed8d4ba003b1012bf70e243019903821a97400e040ddfc03a63d08510e54b16b0038f2271c00e340eeefc38a0124)) (_V 12 0x352e803b5012bf70e240d4ba03860e90dc0e0c1a974039b0352e80e5c1b2b603a62271110e54b16b0038f1f1ed80e340eeefc38a0124)))))) (_V 11 0x27e2e00ec0d4ba003af012bf70e243a43703831a97400e64783cc03a607d9d10e54b16b0038f2271c00e340eeefc38a0124))))))))))) (_V 10 0x109e8803a7012bf70e243019903870e90dc0e100ddfc03a63d08510e54b16b0038f2271c00e340eeefc38a0124)) (_Z 21 39)) (_J 24 (_E _v9 0 (_V 3 0x2270115010c) (_E _v10 0 (_J 22 (_Z 21 22) (_J 22 (_E _v13 0 (_V 9 0x2029142810270805101c01180826080d080b) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-2) (_V 2 0x42a0118) (_E _v1 1 (_V 5 0x82b142810270118080b) (_E _v2 0 (_V 4 0x22c012b01030100) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-1) (_E _v12 (-1) (_E _v6 2 (_V 6 0xc2b202f282e141a01181426) (_E _v9 1 (_V 3 0x230012f010c) (_V 12 0x18790803a84901de0ec03ed4003ae012bf70e243a437038307da800e682271c03960462900e98b16b003902480ef0e2c0eeefc38a0124))) (_V 12 0x1cb47783a772d0800eb88285803ad012bf70e243a43703833968400e642271c03963ce0300e50b16b0038f3968ef0e2c0eeefc38a0124)) (_J 35 (_V 3 0x2270123010b) (_J 35 (_E _v9 1 (_V 3 0x22e0123010c) (_J 17 (_V 3 0x22e0111010b) (_J 17 (_V 10 0x109e8803a8012bf70e243a437038306a5d00e580ddfc03942480ef0e44b16b0039007da800e340eeefc38a0124) (_V 10 0x4f4d783ae012bf70e243a43703830352e80e600ddfc03942c5ac00e4489c70038d09e9af0e2c0eeefc38a0124)))) (_J 35 (_V 3 0x2290123011b) (_J 35 (_E _v13 1 (_V 3 0x22e0123011c) (_V 12 0xd4ba003ae012bf70e24352e803860e90dc0e0c6a5d0039b0352e80e58430e403942271110e4027a6bc38f07da800e340eeefc38a0124)) (_J 35 (_V 13 0x1d21b80eb2271c003a90d4ba00eb4c40a703a3012bf70e2489c70038644e3800e6c3a43703810b18ec0e9889c44439009e9af0e3c0eeefc38a0124) (_J 35 (_E _v2 1 (_V 5 0x22e0123010301000114) (_E _v12 0 (_E (_s (_a _v3 (_m 4 _v6)) _v5) 10 (_V 9 0x830282f282e04051402141a140101161026) (_E _v4 0 (_E _v3 2 (_E _v6 2 (_V 9 0x20330431282f202e1002141a100101161426) (_E _v9 1 (_V 3 0x2340133010c) (_V 7 0x142810340832040501160426080b))) (_E _v10 (-1) (_V 6 0x10330431082f041a01160426) (_J 17 (_V 11 0x427a200eccd4ba003b2012bf70e246a5d003860e90dc0e0c783cc039410ad910e44b16b0039007da800e340eeefc38a0124) (_J 17 (_V 10 0x109e8803a8012bf70e243a437038306a5d00e580ddfc03942480ef0e44b16b0039007da800e340eeefc38a0124) (_V 11 0xc641ac0ece7a6bc03ae095fb80e2494e5a03834f4d780e0442b6443981bbf800e50058b580049101138e0012347777e038a0824))))) (_V 11 0x1526200ec46a5d003ae012bf70e240514f03830d4ba00e040d4ba03960377f00e5089c44439009e9af0e3c0eeefc38a0124))) (_E _v3 2 (_V 13 0x8fd7de0e9d3f17003b084f4400ebc04afdc38927e2e00e143a4370383427a200e64783cc03942c5ac00e3d29528038d47ebef0e2c0eeefc38a0124) (_E _v13 1 (_V 3 0x2310130011c) (_V 12 0xd4ba003b1012bf70e24352e803860e90dc0e0c6a5d0039b0352e80e58430e403942271110e4027a6bc38f07da800e340eeefc38a0124))))) (_J 35 (_Z 35 40) (_J 35 (_E _v3 3 (_V 7 0x1027082e1423040501160426080b) (_V 11 0x1a97400eb804afdc3890d4ba00e183a43703830352e80e58430e403942271110e4027a6bc38f07da800e340eeefc38a0124)) (_J 35 (_Z 19 35) (_Z 20 35))))))))))))))) (_J 22 (_E _v3 2 (_V 8 0xe29142830270705011607260a0d180b) (_V 12 0x1a97403a9257ade0e9c04afdc3890352e80e183a43703830352e80e581b2b603942c5ac00e3ca45e4038d12bd6f0e2c0eeefc38a0124)) (_V 11 0xc76e600ea017b3c3584a705dbd30e252351303831a97400e58455ec0394ddc5c00e3eb0e30038d02f6786b122c4aaaec38a0524)))) (_E _v15 (-1) (_J 34 (_Z 21 34) (_J 34 (_Z 34 37) (_J 34 (_V 5 0x1280c2701070122060b) (_J 34 (_V 4 0x428040701220326) (_J 34 (_V 5 0x827012501220114040b) (_J 34 (_V 6 0x1280427012501070122020b) (_J 34 (_V 3 0x22901220120) (_J 33 (_Z 21 33) (_J 33 (_Z 33 37) (_J 33 (_V 4 0x128010701210615) (_J 33 (_V 4 0x428040701210326) (_J 33 (_V 8 0x42901280225010702220121011e0215) (_J 33 (_V 5 0x1280125010701210215) (_J 33 (_V 4 0x42902220121011e) (_E _v9 1 (_V 9 0x42a0429012801250107022201210126020c) (_J 17 (_V 3 0x22a0111010b) (_J 17 (_E _v9 2 (_V 3 0x22b0111010c) (_E _v12 (-5) (_E _v15 (-3) (_J 18 (_V 8 0x502d14250c0728221421011814262012) (_J 18 (_E _v9 4 (_V 3 0x22e0112010c) (_E _v10 3 (_J 22 (_Z 21 22) (_J 22 (_V 11 0x427a200ebd2407783ae012bf70e243a437038306a5d00e580ddfc03942c5ac00e401f6a0038d2480ef0e2c0eeefc38a0124) (_J 22 (_V 11 0x427a200ebc104b78484ae0833c10e2597d8103831a97400e58611e4039401367b4012400503880048d02096f09122c6888e438a0724) (_V 11 0xc76e600ebc1ea1f1584ae05dbd30e252351303831a97400e58455ec0394ddc5c00e42b0e30038d03d43e2b122c4aaaec38a0524)))) (_J 22 (_Z 21 22) (_J 22 (_V 10 0x31906b03af095fb80e25d21b80384075f370e602539683961bbf800e50058b5800490ee54980e347777e038a0824) (_J 22 (_V 10 0x4bed52b04af9f5b380e241ef3d380484abda690e6094e5a039601d7b78012505e40d80049012bc1a38123407eef5e048a8824) (_V 10 0x1622cf704af2ede980e24091a898048438cd1d0e601545603968abd800e501bb8b8004900561c600123655576038a2824)))))) (_V 10 0x4f4d783ab012bf70e243a43703830352e80e600ddfc03942c5ac00e4889c70038d09e9af0e2c0eeefc38a0124))) (_J 18 (_V 14 0x44e38004adfc97800eb004afdc3892271c00e183a437038389c7000e7d138e0039d7e4bc00e6818c6e0398137e900e9947c1443922c5ac00e400eeefc38a0124) (_J 18 (_J 22 (_Z 21 22) (_J 22 (_V 13 0x213d10012b43cee2c389427a200e1af56cb03830109e880127e13d10039d248ff80e5bd21640394015597e3124809026f00490eb0cc00e34c222cc38a0d24) (_J 22 (_V 10 0x4afdc3890352e80e1c3a43703830352e80e580ddfc03943f182f0e48b16b003902c6a780e340eeefc38a0124) (_V 13 0x31db98012b4752c7c38963b7300e1805b095f0483018edcc0127f1db98039d491ff00e58060770004940b5ae71712481153730049002f96490123575569c38a1924)))) (_V 10 0x4f4d783ab012bf70e243a43703830352e80e600ddfc03942c5ac00e4889c70038d09e9af0e2c0eeefc38a0124)))) (_E _v3 0 (_V 13 0x4fc5c00eb613d1003ace88d5e0eac04afdc38927e2e00e143a4370383427a200e64783cc03942c5ac00e4129528038d7446af0e2c0eeefc38a0124) (_E _v13 0 (_V 3 0x22e012d011c) (_J 22 (_Z 21 22) (_J 22 (_E _v12 (-4) (_V 13 0x18c835812bc2480ef004ae257ee00e2409203bc048601d21b80120c1240778049bc641ac0e69d11abc39601f0cb441250162d6000490350e540e35dddf8038a2024) (_E _v2 1 (_V 13 0x4fc5c00ec213d1003afe88d5e0eac04afdc3893673bc0e0d09e88039927e2e00e0117c8403942c5ac00e4089c70038d7446af0e2c0eeefc38a0124) (_V 12 0x1968b03a81d21b80ec03af9b83ab012bf70e243a43703810301990e580ddfc03942c5ac00e4059ad7038d075f370e2c0eeefc38a0124))) (_J 22 (_V 13 0xd4ba00eb9f8c1783ab012bf70e240d4ba03860e90dc0e0c1a974039b0352e80e581b2b603942c5ac00e40a45e4038d3f182f0e2c0eeefc38a0124) (_V 13 0x27e2e00ebba235783ab012bf70e2427e2e03860e90dc0e0c4fc5c039b0352e80e5835c2a03942c5ac00e4061e42038d7446af0e2c0eeefc38a0124)))))))) (_V 10 0x31906b03a8095fb80e253d35e03842539680e0c42b6443981bbf800e50058b580049101138e0012347777e038a0824)))))))))))))))))) (_E _v3 0 (_V 14 0x248ff803aa0109e88012a63f5f783a7012bf70e249f8b803850e90dc0e0e13d10039f427a200e74783cc03942c5ac00e3d29528038d47ebef0e2c0eeefc38a0124) (_E _v13 0 (_V 3 0x22b012a011c) (_V 14 0x1c2a2683ab42b6440ea5d11abc3a80257ee0e249203bc3861d21b80e0c856c8839f10ad910e74e1513439b3c1e600e5162d6003902062910e341dddf838a0224)))))) (_E _v13 0 (_V 6 0x42802070105021c01180126) (_V 12 0x1138e003a8012bf70e2444e3803860e90dc0e0c89c70039b1138e00e6052c3403942271110e4027a6bc38f0352e80e380eeefc38a0124))))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19.1⟩⟩⟩,⟨⟨f19.2,⟨f20,f21⟩⟩,⟨⟨f22,f26⟩,⟨f31.1,f31.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f32.1,⟨f32.2,f33.1⟩⟩,⟨⟨f33.2,f35.1⟩,⟨f35.2,f42⟩⟩⟩,⟨⟨f43,⟨f97,bad⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qsC {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+76791*(i)+244671*(m)-954588*((a%2))-383376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f36:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+76791*(i)+244671*(m)-954588*((a%2))-383376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-zB;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (i))))) (_B 11 (_B 9 (_B 8 (_L (m)) (_L (ρ))) (_B 10 (_L (τ)) (_L (((wci 2 τ)))))) (_B 13 (_B 12 (_L (((if (1:ℤ) <= a then (1:ℤ) else 0)))) (_L (t/2))) (_B 14 (_L (τ/2)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2)))))) (_B 3 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0))))) (_B 6 (_B 5 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 7 (_L (_p (_g (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 8 (_L (_p _v1)) (_L (_p _v6)))))) (_B 14 (_B 11 (_B 10 (_L (_p _v7)) (_L (_p _v4))) (_B 12 (_L (_p (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)))) (_B 13 (_L (_p _v10)) (_L (_p (_a (_s _v10 _v9) (_n 2))))))) (_B 16 (_B 15 (_L (_al (_p (_s (_n 3) _v9)) (_al (_p (_s _v9 (_n 5))) (_p (_s _v10 _v9))))) (_L (_p _v5))) (_B 17 (_L (_p (_s (_n 1) _v5))) (_B 18 (_L (_al (_bo (_p (_g _v9)) (_p (_g _v5))) (_bo (_p (_s _v9 (_n 1))) (_p (_s _v5 (_n 1)))))) (_L (_al (_p (_g _v9)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) (_m 4 _v4)) (_m 4 _v1)) (_g (_n 4)))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) _v1) (_m 16 _v9)) (_m 3 _v4)) (_n 3))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) (_m 3 _v1)) (_m 32 _v9)) (_n 5)))))))))))) (_B 28 (_B 23 (_B 21 (_B 20 (_L (_al (_p (_s _v9 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) _v1) (_n 0))))) (_L (_al (_bo (_p (_g _v1)) (_p (_g _v11))) (_bo (_p (_s _v1 (_n 1))) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11))))))) (_B 22 (_L (_p (_s (_n 1) _v11))) (_L (_p (_s _v3 (_m 2 _v12)))))) (_B 25 (_B 24 (_L (_p (_g (_s _v3 (_m 2 _v12))))) (_L (_p (_s _v9 (_m 2 _v13))))) (_B 26 (_L (_p (_s (_m 2 _v13) _v9))) (_B 27 (_L (_p (_s (_s (_a (_a _v1 _v5) _v8) (_m 2 _v9)) (_m 2 _v14)))) (_L (_p (_s (_m 2 _v14) (_s (_a (_a _v1 _v5) _v8) (_m 2 _v9))))))))) (_B 33 (_B 30 (_B 29 (_L (_p (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9))) (_m 2257344 _v4)) (_m 227312 _v5)) (_m 2257169 _v9)) (_m 2906816 _v10)) (_m 76791 _v6)) (_m 244671 _v7)) (_m 954588 _v0)) (_m 383376 _v11)) (_n 0))))) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0)))) (_B 35 (_B 34 (_L _0) (_L _0)) (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))))))) (_J 20 (_J 17 (_V 11 0x12bf70e203a437038405d9900e743a43703940377f00e7889c4443912c5ac00e300d4ba038b2271c00e280eeefc389011c) (_J 18 (_Z 17 18) (_J 18 (_E _v13 0 (_V 3 0x21f01110119) (_E _v12 0 (_V 6 0x420010701050217011e010a) (_V 13 0x89c7000e8004afdc3882271c00e183a437038444e3800e5817664039d31029c0e5097a6c03902271110e3427a6bc38c0352e80e2c0eeefc389011c))) (_J 18 (_V 11 0x12bf70e203a437038405d9900e742cf7d03940352e80e484af5bc3910377f00e40b16b0038c2c6a780e280eeefc389011c) (_V 11 0x12bf70e2027e2e03870e90dc0e0c17664039d0352e80e491fafbc3910377f00e40b16b0038c2271c00e280eeefc389011c))))) (_J 17 (_E _v3 0 (_V 5 0x22001050114010f010a) (_J 19 (_Z 17 19) (_E _v12 0 (_V 3 0x22101200117) (_E (_s (_a (_a _v1 _v5) _v8) (_m 2 _v9)) 2 (_V 13 0x26e68e012881bfc6c004a10f3b8b0e2006ff1b00486bd5b2c0e0c0dfe36004964c0c500e5529528039305a398dd1246062bc038f02409bc01230c222cc3890d1c) (_E _v14 1 (_V 14 0x1cb42003a389c7000e8404afdc3882271c00e183a437038344e3800e581766403957e4b110e444dfa4038f2c5ac00e3018c6e038b3968400e6c0eeefc389011c) (_V 12 0x213d1003a30f3b8b0e22f56cb03834c0c500e549f8b803936f91500e7c0555837449102409bc0123006ff1b0048a427a200e68c222cc3890d1c)))))) (_J 18 (_Z 17 18) (_J 18 (_E _v13 0 (_V 3 0x22001110119) (_E _v2 0 (_E _v12 0 (_V 6 0x422010502170114011f010a) (_E _v8 0 (_V 14 0xac355504a3044e380012881138b4404a1095fb80e20044e3800486029b9d68120c089c7000496022716881200bb3200395012f4d801240058b580048c3d08510e2c7777e0389081c) (_E _v13 1 (_V 14 0x856c883a4427a200e8da974003a2012bf70e206a5d003860e90dc0e0cd4ba0039605d9900e54783cc03902c5ac00e341f6a0038a10ad910e640eeefc389011c) (_J 14 (_V 3 0x224010e0118) (_J 14 (_V 14 0x2271c003a244e3800e8404afdc3882271c00e18c40a7038344e3800e5889c70038005d9900e5497a6c039009e9af0e38b16b0038d0352e80e2c0eeefc389011c) (_V 11 0xc641ac0e8c257ee03887486e00e0cbb320039e4f4d780e506efe003900162d600123842b64438b01138e0012287777e0389081c)))))) (_E _v3 2 (_E _v3 1 (_V 7 0x2230221010501020101011f010a) (_E _v8 0 (_V 7 0x14240822102004050112041f0818) (_J 14 (_E _v13 1 (_V 14 0x856c883a5427a200e906033203a31d21b80e8404afdc3880c06640e183a437038105d9900e543df9503902c5ac00e3459ad7038a10ad910e640eeefc389011c) (_V 3 0x225010e0118)) (_J 14 (_E _v13 2 (_V 3 0x225010e0119) (_V 14 0x4f4d783a5028a780e887486e03a1012bf70e200514f03850e90dc0e041766403950352e80e4808cad03902c5ac00e3459ad7038a09e9af0e600eeefc389011c)) (_V 13 0xc641ac0e9129cb403a2e90dc00e84257ee03882539680e15d21b803812ecc800e5425e7a039f0162d600123842b64438b0138c76812287777e0389081c))))) (_E _v12 1 (_V 3 0x22301220117) (_V 13 0x352e800e8c04afdc3880d4ba00e183a43703831a97400e581766403950352e80e48430e403902271110e3427a6bc38c07da800e280eeefc389011c))))) (_J 18 (_E _v13 0 (_V 3 0x22001110119) (_V 12 0x95eb783a0012bf70e203a437038305d9900e540d4ba03940352e80e480ddfc03902c5ac00e30b1a9e038a12bd6f0e600eeefc389011c)) (_V 11 0x12bf70e203a437038305d9900e7827e2e03940352e80e491fafbc3910377f00e40b16b0038c2271c00e280eeefc389011c)))))) 29 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,⟨f7,f9⟩⟩⟩⟩,⟨⟨⟨f10,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,f19.1⟩,⟨f19.2,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f26⟩,⟨f27,f36.1⟩⟩,⟨⟨f36.2,f110.1⟩,⟨f110.2,⟨f113.1,f113.2⟩⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem qrS {j:ℕ} (lev:2<=j):
 zj9 ⟨217832,2257344,0,-227312,-2257169,2906816,0⟩ wfy 2 5 j:=by
 intro k a H ρ τ y t φ i m site div pole info
 have cap:=site.kind
 have hy:0<=y:=by
  by_cases hk:k<=3
  ·rw[site.node hk];split_ifs<;>omega
  ·exact (site.out (by omega)).1.1
 have par:0<=a%2:=Int.emod_nonneg _ (by decide)
 have fi:=site.nn
 have fm:=site.mn
 interval_cases k
 ·have p:=zKo lev site div pole info
  norm_num [wgS,wfy,Rate.pen,Rate.node,Mix.eval] at p ⊢
  linarith only[p,par,fi,fm,hy]
 ·have p:=qvA site div info lev
  norm_num [wfy,Rate.pen,Rate.node,Mix.eval] at p ⊢
  linarith only[p]
 ·have p:=qsC site div info lev
  by_cases ap:1<=a<;>norm_num [wfy,Rate.pen,Rate.node,Mix.eval,ap] at p ⊢<;>linarith only[p]
 ·have p:=zKo lev site div pole info
  norm_num [wgS,wfy,Rate.pen,Rate.node,Mix.eval] at p ⊢
  linarith only[p,par,fi,fm,hy]
 ·have p:=zKo lev site div pole info
  norm_num [wgS,wfy,Rate.pen,Rate.node,Mix.eval] at p ⊢
  linarith only[p,par,fi,fm,hy]
def wfT:Rate:=⟨6226243,3144490,3936928,1173588,56791,158376,224671⟩
private theorem qNp {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+6226243:=by
 have ht:=s.ht
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f27:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f28:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f29:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f32:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f33:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f34:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f36:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f37:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+6226243):=by clear*-zB;omega
 obtain f20|f20:=f20
 ·linarith only[bad,f10,f13,f14,f15,f20,f4,f9]
 ·obtain hh1|hh1:=lt_or_ge (τ/2) 1
  ·linarith only[f11,f20,hh1]
  ·obtain hh2|hh2:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
   ·obtain hh3|hh3:=lt_or_ge ρ 1
    ·obtain f17|f17|f17:=f17
     ·linarith only[f113,f14,f17,f20,hh2,hh3]
     ·obtain f23|f23|f23:=f23
      ·linarith only[f20,f23]
      ·linarith only[bad,f10,f13,f16,f17,f19,f23,f4,f9,hh3]
      ·linarith only[bad,f10,f13,f16,f17,f19,f23,f4,f9,hh3]
     ·linarith only[bad,f10,f11,f13,f14,f17,f19,f4,f9,hh1]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 2
     ·linarith only[bad,f10,f11,f13,f15,f19,f5,f7,f9,hh3,hh4]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f11,f17,hh4]
      ·obtain hh6|hh6:=lt_or_ge (τ/2) 3
       ·linarith only[f11,f17,hh6]
       ·obtain hh7|hh7:=lt_or_ge (ρ/2) 1
        ·obtain f23|f23|f23:=f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,f9,hh6,hh7]
         ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,f9,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
         ·obtain hh9|hh9:=lt_or_ge τ 7
          ·linarith only[bad,f10,f12,f13,f16,f19,f5,f7,f9,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 4
           ·linarith only[f11,hh10,hh9]
           ·obtain f23|f23|f23:=f23
            ·linarith only[f20,f23]
            ·linarith only[bad,f10,f11,f13,f16,f19,f23,f4,f5,f9,hh10]
            ·linarith only[bad,f10,f11,f13,f16,f19,f23,f4,f5,f9,hh10]
         ·linarith only[bad,f10,f113,f12,f13,f16,f19,f5,f7,f9,hh7,hh8]
      ·linarith only[bad,f10,f13,f14,f17,f19,f4,f5,f9,hh3]
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
    ·obtain f36|f36|f36|f36|f36|f36|f36|f36:=f36
     ·linarith only[f20,f36]
     ·linarith only[f13,f20,f36,f6,f7]
     ·linarith only[f11,f113,f19,f36,hh1,hh2]
     ·linarith only[f11,f113,f19,f36,hh1,hh2]
     ·linarith only[bad,f10,f11,f113,f13,f15,f19,f36,f5,f6,f9,hh1,hh2]
     ·linarith only[bad,f10,f11,f113,f13,f15,f19,f36,f5,f6,f9,hh1,hh2]
     ·linarith only[f27,f29,f36,hh3]
     ·linarith only[bad,f10,f11,f113,f13,f15,f19,f29,f36,f5,f6,f9,hh1,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain f23|f23|f23:=f23
      ·linarith only[f20,f23]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[f20,f21]
       ·linarith only[bad,f10,f13,f15,f16,f19,f21,f4,f9,hh4]
       ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f9,hh1,hh4]
       ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f9,hh1,hh4]
      ·linarith only[bad,f10,f13,f15,f16,f19,f23,f4,f9,hh4]
     ·obtain hh5|hh5:=lt_or_ge a 2
      ·linarith only[bad,f10,f11,f13,f15,f19,f27,f29,f4,f6,f9,hh1,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f114,f13,f20,f6,hh5,hh6]
       ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
        rcases divided with zP|zP
        ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2)+6226243 < 0:=by clear*-zB;omega
         have w1:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
         have w2:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
         have w3:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
         have w5:-H-1<=(0:ℤ):=by clear*-mh zP dv ht;omega
         have w11:a-2*((a)/2)<=(1:ℤ):=by clear*-f4 zP dv ht;omega
         have w34:y-1<=(0:ℤ):=by clear*-f19 zP dv ht;omega
         have w58:-a-y-ρ+2*τ+2*((a+ρ-2*τ+y)/2)<=(0:ℤ):=by clear*-f113 zP dv ht;omega
         have w62:-t+2*((t)/2)<=(0:ℤ):=by clear*-f114 zP dv ht;omega
         have w68:-((a+ρ-2*τ+y)/2)-1<=(0:ℤ):=by clear*-hh2 zP dv ht;omega
         have w70:-ρ<=(0:ℤ):=by clear*-hh4 zP dv ht;omega
         have w72:-((t)/2)+1<=(0:ℤ):=by clear*-hh6 zP dv ht;omega
         have w84:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         linarith only[w1,w2,w3,w5,w11,w34,w58,w62,w68,w70,w72,w84,zL]
        ·obtain cut0|cut0:(τ<=(3:ℤ))\/(4:ℤ)<=τ:=by omega
         ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2)+6226243 < 0:=by clear*-zB;omega
          have w1:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
          have w2:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
          have w3:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0;omega
          have w5:-H-1<=(0:ℤ):=by clear*-mh zP dv ht cut0;omega
          have w11:a-2*((a)/2)<=(1:ℤ):=by clear*-f4 zP dv ht cut0;omega
          have w32:-(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          have w34:y-1<=(0:ℤ):=by clear*-f19 zP dv ht cut0;omega
          have w62:-t+2*((t)/2)<=(0:ℤ):=by clear*-f114 zP dv ht cut0;omega
          have w70:-ρ<=(0:ℤ):=by clear*-hh4 zP dv ht cut0;omega
          have w72:-((t)/2)+1<=(0:ℤ):=by clear*-hh6 zP dv ht cut0;omega
          have w85:τ<=(3:ℤ):=by clear*-zP dv ht cut0;omega
          linarith only[w1,w2,w3,w5,w11,w32,w34,w62,w70,w72,w85,zL]
         ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2)+6226243 < 0:=by clear*-zB;omega
          have w1:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
          have w2:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
          have w5:-H-1<=(0:ℤ):=by clear*-mh zP dv ht cut0;omega
          have w11:a-2*((a)/2)<=(1:ℤ):=by clear*-f4 zP dv ht cut0;omega
          have w32:-(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          have w34:y-1<=(0:ℤ):=by clear*-f19 zP dv ht cut0;omega
          have w58:-a-y-ρ+2*τ+2*((a+ρ-2*τ+y)/2)<=(0:ℤ):=by clear*-f113 zP dv ht cut0;omega
          have w68:-((a+ρ-2*τ+y)/2)-1<=(0:ℤ):=by clear*-hh2 zP dv ht cut0;omega
          have w70:-ρ<=(0:ℤ):=by clear*-hh4 zP dv ht cut0;omega
          have w85:-τ<=(-4:ℤ):=by clear*-zP dv ht cut0;omega
          linarith only[w1,w2,w5,w11,w32,w34,w58,w68,w70,w85,zL]
private theorem qQJ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+3144490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have f26:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f31:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f32:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f33:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f34:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f35:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f38:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f39:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f40:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f42:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+3144490):=by clear*-zB;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (((wci 2 τ)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 15 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4)))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_B 2 (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2))))) (_L (_p _v0)))) (_B 4 (_L (_p (_s (_n 1) _v0))) (_B 5 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))))) (_B 9 (_B 7 (_L (_p (_g (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 8 (_L (_p _v1)) (_L (_p _v6)))) (_B 11 (_B 10 (_L (_p _v7)) (_L (_p _v8))) (_B 12 (_L (_p (_s _v6 (_m 2 _v9)))) (_L (_p (_g (_s _v6 (_m 2 _v9))))))))) (_B 20 (_B 16 (_B 14 (_L (_p (_a _v4 (_n 1)))) (_B 15 (_L (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 8)))) (_L (_p _v11)))) (_B 18 (_B 17 (_L (_p (_a (_s _v11 _v6) (_n 2)))) (_L (_al (_p (_s (_n 3) _v6)) (_al (_p (_s _v6 (_n 5))) (_p (_s _v11 _v6)))))) (_B 19 (_L (_al (_p (_s (_n 7) _v6)) (_al (_p (_s _v6 (_n 9))) (_p (_s _v11 _v6))))) (_L (_p _v5))))) (_B 23 (_B 21 (_L (_p (_s (_n 1) _v5))) (_B 22 (_L (_al (_bo (_p (_g _v6)) (_p (_g _v5))) (_bo (_p (_s _v6 (_n 1))) (_p (_s _v5 (_n 1)))))) (_L (_al (_p (_g _v6)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 4 _v4)) (_m 4 _v1)) (_n 12))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_m 16 _v6)) (_m 3 _v4)) (_n 11))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 3 _v1)) (_m 32 _v6)) (_n 15))))))))) (_B 25 (_B 24 (_L (_al (_p (_s _v6 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_n 11))))) (_L (_al (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 7))) (_bo (_p (_s (_s _v4 _v1) (_n 1))) (_p (_s _v6 (_n 1))))))) (_B 26 (_L (_p (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12)))) (_L (_p (_g (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12)))))))))) (_B 41 (_B 34 (_B 30 (_B 28 (_L (_p (_s _v3 (_m 2 _v13)))) (_B 29 (_L (_p (_g (_s _v3 (_m 2 _v13))))) (_L (_p (_s (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3) (_m 2 _v14)))))) (_B 32 (_B 31 (_L (_p (_a (_s (_n 1) (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_m 2 _v14)))) (_L (_p (_s _v14 (_m 2 _v15))))) (_B 33 (_L (_p (_a (_s (_n 1) _v14) (_m 2 _v15)))) (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_p (_s (_s (_m 2 _v14) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) _v3))))))))))))) (_B 37 (_B 35 (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p _v14) (_p (_s (_m 2 _v15) _v14)))))))))) (_B 36 (_L (_al (_p (_s (_n 1) _v6)) (_al (_p (_s _v6 (_n 3))) (_al (_p (_s (_n 1) _v3)) (_al (_p (_s _v3 (_n 3))) (_al (_p (_s (_s (_n 3) _v1) _v5)) (_al (_p (_s (_a _v1 _v5) (_n 5))) (_al (_p (_s _v10 (_n 1))) (_al (_p (_s (_g _v10) (_n 1))) (_al (_p (_s (_g _v5) (_n 1))) (_p (_s _v5 (_n 2))))))))))))) (_L (_p (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6))) (_m 2257344 _v4)) (_m 227312 _v5)) (_m 2257169 _v6)) (_m 2906816 _v11)) (_m 56791 _v7)) (_m 224671 _v8)) (_m 1173588 _v0)) (_n 3144490))))))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))))) (_B 48 (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0)))) (_B 51 (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))))))) (_E _v3 (-1) (_V 5 0x225010701050113010d) (_J 21 (_J 24 (_E _v10 (-1) (_E _v1 1 (_V 4 0x828142708080118) (_E _v3 0 (_V 5 0x229012801050113010d) (_E _v13 0 (_V 3 0x22a0129011c) (_J 23 (_Z 21 23) (_E _v14 1 (_V 13 0x72d0800eaff25e003aaddd70a2489c70038611e8540e0ce5a10039e7e4bc00e6c18c6e03987e4b110e544dfa403932c5ac00e3c0db67c38a0124) (_E _v15 0 (_V 3 0x22c012b0120) (_E _v2 1 (_V 13 0x89c7000ea9138e003adddd70a2489c700386345a140e0d138e0039b2271c00e000d4ba039825e9b00e9889c4443952c5ac00e3c0db67c38a0124) (_E _v1 4 (_V 13 0x89c7000ea8d168503ae23d0a80eb7775c2892271c00e19138e0039b11e8540e040d4ba039825e9b00e9889c4443952c5ac00e3c0db67c38a0124) (_E _v12 1 (_V 6 0x282f0c2e141a011820151413) (_E _v10 (-3) (_E _v2 3 (_E _v13 1 (_V 8 0x4320130022f02080105021c0119010d) (_V 14 0x2271c003b294a9400ec613d1003afddd70a251fafbc3882271c00e1970f3d038344e3800e6d09e8803994a54a00e01a18f403a62c5ac00e3c0db67c38a0124)) (_E _v3 3 (_V 7 0x23202310105010201010113010d) (_E _v15 1 (_V 14 0x5740cc04b39c244c0ec88f42a03b1ddd70a2489c700386ae81980e815d033039e11e8540e041ebefc398ae0bf10e54c55c703932c5ac00e3c0db67c38a0124) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-1) (_V 12 0x31072c03b444e3800ec88f42a03b1ddd70a2489c70038611e8540e04d1685039725e9b00e9889c4443952c5ac00e3c0db67c38a0124) (_E _v13 2 (_E _v10 (-4) (_V 8 0x1436203508080805101c01180813080d) (_V 11 0x427a200ed8d4ba003b1ddd70a2422bbb03821a97400e040ddfc03a63d08510e54b16b0038f2271c00e340db67c38a0124)) (_V 12 0x352e803b5ddd70a240d4ba038611e8540e0c1a974039b0352e80e5c1b2b603a62271110e54b16b0038f1f1ed80e340db67c38a0124)))))) (_V 11 0x27e2e00ec0d4ba003afddd70a2447a1503831a97400e64783cc03a607d9d10e54b16b0038f2271c00e340db67c38a0124))))))))))) (_V 10 0x109e8803a7ddd70a2422bbb038711e8540e100ddfc03a63d08510e54b16b0038f2271c00e340db67c38a0124)) (_Z 21 39)) (_J 24 (_E _v9 0 (_V 3 0x2270115010c) (_E _v10 0 (_J 22 (_Z 21 22) (_J 22 (_E _v13 0 (_V 9 0x2029142810270805101c01180826080d080b) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-2) (_V 2 0x42a0118) (_E _v1 1 (_V 5 0x82b142810270118080b) (_E _v2 0 (_V 4 0x22c012b01030100) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-1) (_E _v12 (-1) (_E _v6 2 (_V 6 0xc2b202f282e141a01181426) (_E _v9 1 (_V 3 0x230012f010c) (_V 12 0x18790803a84901de0ec03ed4003aeddd70a2447a15038307da800e682271c03960462900e98b16b003902480ef0e2c0db67c38a0124))) (_V 12 0x1cb47783a772d0800eb88285803adddd70a2447a1503833968400e642271c03963ce0300e50b16b0038f3968ef0e2c0db67c38a0124)) (_J 35 (_V 3 0x2270123010b) (_J 35 (_E _v9 1 (_V 3 0x22e0123010c) (_J 17 (_V 3 0x22e0111010b) (_J 17 (_V 10 0x109e8803a8ddd70a2447a15038306a5d00e580ddfc03942480ef0e44b16b0039007da800e340db67c38a0124) (_V 10 0x4f4d783aeddd70a2447a1503830352e80e600ddfc03942c5ac00e4489c70038d09e9af0e2c0db67c38a0124)))) (_J 35 (_V 3 0x2290123011b) (_J 35 (_E _v13 1 (_V 3 0x22e0123011c) (_V 12 0xd4ba003aeddd70a24352e8038611e8540e0c6a5d0039b0352e80e58430e403942271110e4027a6bc38f07da800e340db67c38a0124)) (_J 35 (_V 13 0x23d0a80eb2271c003a90d4ba00eb4d168503a3ddd70a2489c70038644e3800e6c47a1503810e70640e9889c44439009e9af0e3c0db67c38a0124) (_J 35 (_E _v2 1 (_V 5 0x22e0123010301000114) (_E _v12 0 (_E (_s (_a _v3 (_m 4 _v6)) _v5) 10 (_V 9 0x830282f282e04051402141a140101161026) (_E _v4 0 (_E _v3 2 (_E _v6 2 (_V 9 0x20330431282f202e1002141a100101161426) (_E _v9 1 (_V 3 0x2340133010c) (_V 7 0x142810340832040501160426080b))) (_E _v10 (-1) (_V 6 0x10330431082f041a01160426) (_J 17 (_V 11 0x427a200eccd4ba003b2ddd70a246a5d0038611e8540e0c783cc039410ad910e44b16b0039007da800e340db67c38a0124) (_J 17 (_V 10 0x109e8803a8ddd70a2447a15038306a5d00e580ddfc03942480ef0e44b16b0039007da800e340db67c38a0124) (_V 11 0xc641ac0ece7a6bc03ae06eeb80e24ffd4a03834f4d780e0442b6443981bbf800e50058b580049101138e0012346db3e038a0824))))) (_V 11 0x1526200ec46a5d003aeddd70a241272d03830d4ba00e040d4ba03960377f00e5089c44439009e9af0e3c0db67c38a0124))) (_E _v3 2 (_V 13 0x8fd7de0e9d3f17003b084f4400ebf775c28927e2e00e1447a150383427a200e64783cc03942c5ac00e3d29528038d47ebef0e2c0db67c38a0124) (_E _v13 1 (_V 3 0x2310130011c) (_V 12 0xd4ba003b1ddd70a24352e8038611e8540e0c6a5d0039b0352e80e58430e403942271110e4027a6bc38f07da800e340db67c38a0124))))) (_J 35 (_Z 35 40) (_J 35 (_E _v3 3 (_V 7 0x1027082e1423040501160426080b) (_V 11 0x1a97400ebb775c2890d4ba00e1847a1503830352e80e58430e403942271110e4027a6bc38f07da800e340db67c38a0124)) (_J 35 (_Z 19 35) (_Z 20 35))))))))))))))) (_J 22 (_E _v3 2 (_V 8 0xe29142830270705011607260a0d180b) (_V 12 0x1a97403a9257ade0e9f775c2890352e80e1847a1503830352e80e581b2b603942c5ac00e3ca45e4038d12bd6f0e2c0db67c38a0124)) (_V 11 0xc76e600ea017b3c3584a70455330e256626903831a97400e58455ec0394ddc5c00e3eb0e30038d02f6786b122c44906c38a0524)))) (_E _v15 (-1) (_J 34 (_Z 21 34) (_J 34 (_Z 34 37) (_J 34 (_V 5 0x1280c2701070122060b) (_J 34 (_V 4 0x428040701220326) (_J 34 (_V 5 0x827012501220114040b) (_J 34 (_V 6 0x1280427012501070122020b) (_J 34 (_V 3 0x22901220120) (_J 33 (_Z 21 33) (_J 33 (_Z 33 37) (_J 33 (_V 4 0x128010701210615) (_J 33 (_V 4 0x428040701210326) (_J 33 (_V 8 0x42901280225010702220121011e0215) (_J 33 (_V 5 0x1280125010701210215) (_J 33 (_V 4 0x42902220121011e) (_E _v9 1 (_V 9 0x42a0429012801250107022201210126020c) (_J 17 (_V 3 0x22a0111010b) (_J 17 (_E _v9 2 (_V 3 0x22b0111010c) (_E _v12 (-5) (_E _v15 (-3) (_J 18 (_V 8 0x502d14250c0728221421011814262012) (_J 18 (_E _v9 4 (_V 3 0x22e0112010c) (_E _v10 3 (_J 22 (_Z 21 22) (_J 22 (_V 11 0x427a200ebd2407783aeddd70a2447a15038306a5d00e580ddfc03942c5ac00e401f6a0038d2480ef0e2c0db67c38a0124) (_J 22 (_V 11 0x427a200ebc104b78484ae0610e10e25f569303831a97400e58611e4039401367b4012400503880048d02096f09122c5ffd6438a0724) (_V 11 0xc76e600ebc1ea1f1584ae0455330e256626903831a97400e58455ec0394ddc5c00e42b0e30038d03d43e2b122c44906c38a0524)))) (_J 22 (_Z 21 22) (_J 22 (_V 10 0x31906b03af06eeb80e263d0a80384b0470a603ff5283961bbf800e50058b5800490d398d80e346db3e038a0824) (_J 22 (_V 10 0x5ca2aab04af75da380e24260db2804845ba7290e60ffd4a039601d7b78012505e40d800490130c4d7812340748f1e048a8824) (_V 10 0x2f17970412bfca8ca038913961be01210041fc42c4983ff5280e580f2cba0049430834200124096b1a80048d03bfe5e8122804602a4)))))) (_V 10 0x4f4d783abddd70a2447a1503830352e80e600ddfc03942c5ac00e4889c70038d09e9af0e2c0db67c38a0124))) (_J 18 (_V 14 0x44e38004adfc97800eb3775c2892271c00e1847a15038389c7000e7d138e0039d7e4bc00e6818c6e0398137e900e9947c1443922c5ac00e400db67c38a0124) (_J 18 (_J 22 (_Z 21 22) (_J 22 (_V 13 0x213d10012b42d0fac389427a200e1ba331103830109e880127e13d10039d248ff80e5bd21640394015597e3124809026f00490eb0cc00e34b2444c38a0d24) (_J 22 (_V 10 0x3775c2890352e80e1c47a1503830352e80e580ddfc03943f182f0e48b16b003902c6a780e340db67c38a0124) (_V 13 0x31db98012b456a7fc38963b7300e1806fec0d0483018edcc0127f1db98039d491ff00e58060770004940b5ae71712481153730049002f96490123556d21c38a1924)))) (_V 10 0x4f4d783abddd70a2447a1503830352e80e600ddfc03942c5ac00e4889c70038d09e9af0e2c0db67c38a0124)))) (_E _v3 0 (_V 13 0x4fc5c00eb613d1003ace88d5e0eaf775c28927e2e00e1447a150383427a200e64783cc03942c5ac00e4129528038d7446af0e2c0db67c38a0124) (_E _v13 0 (_V 3 0x22e012d011c) (_J 22 (_Z 21 22) (_J 22 (_E _v12 (-4) (_V 13 0x18c835812bc2480ef004ae1bbae00e2409203bc0486023d0a80120c1240778049bc641ac0e69d11abc39601f0cb441250162d6000490350e540e35b6cf8038a2024) (_E _v2 1 (_V 13 0x4fc5c00ec213d1003afe88d5e0eaf775c28939cb340e0d09e88039927e2e00e0117c8403942c5ac00e4089c70038d7446af0e2c0db67c38a0124) (_V 12 0x5c3e103a823d0a80ec00582383abddd70a2447a150381022bbb0e580ddfc03942c5ac00e40670b5038db0470a2c0db67c38a0124))) (_J 22 (_V 13 0xd4ba00eb9f8c1783abddd70a240d4ba038611e8540e0c1a974039b0352e80e581b2b603942c5ac00e40a45e4038d3f182f0e2c0db67c38a0124) (_V 13 0x27e2e00ebba235783abddd70a2427e2e038611e8540e0c4fc5c039b0352e80e5835c2a03942c5ac00e4061e42038d7446af0e2c0db67c38a0124)))))))) (_V 10 0x31906b03a806eeb80e253d35e03843ff5280e0c42b6443981bbf800e50058b580049101138e0012346db3e038a0824)))))))))))))))))) (_E _v3 0 (_V 14 0x248ff803aa0109e88012a63f5f783a7ddd70a249f8b8038511e8540e0e13d10039f427a200e74783cc03942c5ac00e3d29528038d47ebef0e2c0db67c38a0124) (_E _v13 0 (_V 3 0x22b012a011c) (_V 14 0x1c2a2683ab42b6440ea5d11abc3a801bbae0e249203bc38623d0a80e0c856c8839f10ad910e74e1513439b3c1e600e5162d6003902062910e341b6cf838a0224)))))) (_E _v13 0 (_V 6 0x42802070105021c01180126) (_V 12 0x1138e003a8ddd70a2444e38038611e8540e0c89c70039b1138e00e6052c3403942271110e4027a6bc38f0352e80e380db67c38a0124))))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19.1⟩⟩⟩,⟨⟨f19.2,⟨f20,f21⟩⟩,⟨⟨f22,f26⟩,⟨f31.1,f31.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f32.1,⟨f32.2,f33.1⟩⟩,⟨⟨f33.2,f35.1⟩,⟨f35.2,f42⟩⟩⟩,⟨⟨f43,⟨f97,bad⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qIC {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))-158376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ht:=s.ht
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f36:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))-158376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-zB;omega
 obtain f26|f26:=f26
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f13,f14,f15,f20,f26,f5,f9]
  ·obtain f21|f21|f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f110,f20,hh3]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f13,f20,f36,f6,f7,hh4]
     ·linarith only[bad,f10,f14,f15,f16,f19,f26,f36,f5,f6,f9,hh4]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f5,f9]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f4,f7,f9]
 ·obtain f20|f20:=f20
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[f13,f19,f26,f6,hh2]
   ·obtain f22|f22:=f22
    ·linarith only[f20,f22]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f36,hh2,hh4]
     ·obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      ·linarith only[bad,f10,f15,f19,f20,f22,f27,f36,f4,f6,f9,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       ·linarith only[bad,f10,f113,f14,f15,f19,f20,f27,f36,f4,f6,f9,hh4,hh6]
       ·linarith only[bad,f10,f113,f13,f15,f20,f22,f27,f4,f9,hh6]
  ·obtain f21|f21|f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f110,f20,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f13,f20,f26,f36,f6,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f14,f15,f19,f27,f3,f36,f4,f6,f9,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 2
        ·linarith only[bad,f10,f110,f13,f16,f19,f27,f36,f4,f6,f9,hh5,hh6,hh7]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f110,f17,hh7]
         ·linarith only[bad,f10,f14,f16,f17,f19,f27,f3,f36,f4,f6,f9,hh4,hh5]
         ·linarith only[bad,f10,f13,f14,f17,f19,f26,f27,f4,f9,hh6]
     ·obtain hh5|hh5:=lt_or_ge t 3
      ·obtain hh6|hh6:=lt_or_ge t 2
       ·linarith only[f13,f20,f3,f4,f6,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f110,f20,f21,f6,hh3,hh5,hh7]
        ·obtain f17|f17|f17:=f17
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·linarith only[bad,f10,f110,f13,f16,f19,f27,f3,f6,f9,hh4,hh6,hh7,hh9]
          ·linarith only[f110,f17,hh9]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 3
          ·linarith only[f110,f17,hh9]
          ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
           rcases divided with zP|zP
           ·by_cases hExc:1<=a
            ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2)-158376*(if 1<=a then (1:ℤ) else 0) < 0:=by clear*-zB;omega
             have w1:-m<=(0:ℤ):=by clear*-mn zP dv ht hExc;omega
             have w2:-i<=(0:ℤ):=by clear*-hn zP dv ht hExc;omega
             have w4:-2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht hExc;omega
             have w5:-H<=(0:ℤ):=by clear*-mh zP dv ht hExc;omega
             have w33:(if 1<=a then (1:ℤ) else 0)-1<=(0:ℤ):=by clear*-f27 zP dv ht hExc;omega
             have w38:-τ+2*((τ)/2)<=(0:ℤ):=by clear*-f110 zP dv ht hExc;omega
             have w54:-y+1<=(0:ℤ):=by clear*-f20 zP dv ht hExc;omega
             have w55:-4*a-20*ρ+8*τ-4*H+4<=(0:ℤ):=by clear*-f21 zP dv ht hExc;omega
             have w57:-((a)/2)+1<=(0:ℤ):=by clear*-hh4 zP dv ht hExc;omega
             have w58:t-3<=(-1:ℤ):=by clear*-hh5 zP dv ht hExc;omega
             have w62:-((τ)/2)+3<=(0:ℤ):=by clear*-hh9 zP dv ht hExc;omega
             have w74:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             linarith only[w1,w2,w4,w5,w33,w38,w54,w55,w57,w58,w62,w74,zL]
            ·have w16:-a+2*((a)/2)<=(0:ℤ):=by clear*-f3 zP dv ht hExc;omega
             have w57:-((a)/2)+1<=(0:ℤ):=by clear*-hh4 zP dv ht hExc;omega
             have w77:a<=(0:ℤ):=by clear*-zP dv ht hExc;omega
             linarith only[w16,w57,w77]
           ·by_cases hExc:1<=a
            ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2)-158376*(if 1<=a then (1:ℤ) else 0) < 0:=by clear*-zB;omega
             have w1:-m<=(0:ℤ):=by clear*-mn zP dv ht hExc;omega
             have w2:-i<=(0:ℤ):=by clear*-hn zP dv ht hExc;omega
             have w4:-2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht hExc;omega
             have w5:-H<=(0:ℤ):=by clear*-mh zP dv ht hExc;omega
             have w30:-(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w33:(if 1<=a then (1:ℤ) else 0)-1<=(0:ℤ):=by clear*-f27 zP dv ht hExc;omega
             have w38:-τ+2*((τ)/2)<=(0:ℤ):=by clear*-f110 zP dv ht hExc;omega
             have w54:-y+1<=(0:ℤ):=by clear*-f20 zP dv ht hExc;omega
             have w55:-4*a-20*ρ+8*τ-4*H+4<=(0:ℤ):=by clear*-f21 zP dv ht hExc;omega
             have w57:-((a)/2)+1<=(0:ℤ):=by clear*-hh4 zP dv ht hExc;omega
             have w58:t-3<=(-1:ℤ):=by clear*-hh5 zP dv ht hExc;omega
             have w62:-((τ)/2)+3<=(0:ℤ):=by clear*-hh9 zP dv ht hExc;omega
             linarith only[w1,w2,w4,w5,w30,w33,w38,w54,w55,w57,w58,w62,zL]
            ·have w51:-(if 1<=a then (1:ℤ) else 0)+1<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w75:(if 1<=a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-zP dv ht hExc;omega
             linarith only[w51,w75]
         ·linarith only[bad,f10,f13,f14,f17,f20,f27,f3,f6,f9,hh4,hh5,hh7]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 2
       ·linarith only[f36,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f16,f19,f21,f27,f36,f4,f6,f9,hh6]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f110,f20,hh3]
    ·linarith only[bad,f10,f110,f13,f15,f19,f21,f26,f27,f4,f9,hh3]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f27,f4,f9]
private theorem qNI {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0 <= a-1/\0 <= -(a-1):=by clear*-sim;omega
 have f25:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))-3936928):=by clear*-zB;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (((wci 2 τ))))) (_B 12 (_L (t/2)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p (_s (_n 1) _v0))) (_L (_p (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4))))) (_B 5 (_B 4 (_L (_p (_g (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4)))) (_L (_p _v5))) (_B 6 (_L (_p _v6)) (_L (_p (_s _v7 (_m 2 _v8))))))) (_B 10 (_B 8 (_L (_p (_g (_s _v7 (_m 2 _v8))))) (_B 9 (_L (_p _v3)) (_L (_p (_s (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7)) (_n 16)))))) (_B 12 (_B 11 (_L (_p _v10)) (_L (_p (_a (_s _v10 _v7) (_n 2))))) (_B 13 (_L (_p _v4)) (_L (_p (_s (_n 1) _v4))))))) (_B 21 (_B 17 (_B 15 (_L (_al (_bo (_p (_g _v7)) (_p (_g _v4))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v4 (_n 1)))))) (_B 16 (_L (_p (_s _v2 (_n 1)))) (_L (_p (_g (_s _v2 (_n 1))))))) (_B 19 (_B 18 (_L (_p (_s _v1 (_m 2 _v11)))) (_L (_p (_g (_s _v1 (_m 2 _v11)))))) (_B 20 (_L (_p (_s (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) (_m 2 _v12)))) (_L (_p (_s (_m 2 _v12) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))))))) (_B 25 (_B 23 (_B 22 (_L (_al (_p (_s (_n 3) _v7)) (_al (_p (_s _v7 (_n 5))) (_p (_s _v10 _v7))))) (_L (_p (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7))) (_m 2257344 _v3)) (_m 227312 _v4)) (_m 2257169 _v7)) (_m 2906816 _v10)) (_m 56791 _v5)) (_m 224671 _v6)) (_m 1173588 _v0)) (_n 3936928)))))) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_E _v1 0 (_V 5 0x2170102010f010c0108) (_J 14 (_V 11 0x44e3800e5f775c2842271c00e0c47a1503812271c00e4097a6c03982271110e38b16b0038a0352e80e240db67c3850116) (_E _v8 0 (_V 3 0x219010e0107) (_E _v11 0 (_V 3 0x21a01170112) (_E _v12 (-1) (_E _v9 1 (_V 5 0x141c1019081001090806) (_J 21 (_V 12 0x109e88039c89c7000e6b775c2842271c00e0c47a15038144e3800e441f6a0039025e9b00e34b16b0038b10ad910e540db67c3850116) (_J 21 (_V 12 0x2271c0039addd70a1089c70038311e8540e05138e003912271c00e4097a6c038d2c5ac00e2c0d4ba038909e9af0e540db67c3850116) (_V 10 0x31906b039c06eeb80e123d0a803814f4d780e3c6efe0038d10ad910e24044e38004880162d60012546db3e03850816)))) (_V 14 0x213d10039b89c7000e6a3f5f78399ddd70a1089c70038311e8540e05138e003914a54a00e41a18f4038d2c5ac00e2909e88039347ebef0e180db67c3850116)))))) 23 ⟨⟨⟨⟨f4.1,⟨f4.2,f6.1⟩⟩,⟨⟨f6.2,f9⟩,⟨f10,f11.1⟩⟩⟩,⟨⟨f11.2,⟨f13,f14⟩⟩,⟨⟨f15,f16⟩,⟨f19.1,f19.2⟩⟩⟩⟩,⟨⟨⟨f20,⟨f22.1,f22.2⟩⟩,⟨⟨f25.1,f25.2⟩,⟨f113.1,f113.2⟩⟩⟩,⟨⟨⟨f104,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qNo {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-yl yh;omega
 have f20:0 <= -τ\/0 <= -y:=by clear*-yu;omega
 have f22:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f24:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= -(a%2)\/0 <= -ρ-2/\0 <= 3*a-8*τ:=by clear*-pos d;omega
 have f31:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f33:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f34:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f35:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f36:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f37:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f40:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f44:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+0):=by clear*-zB;omega
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain f22|f22:=f22
  ·obtain hh2|hh2:=lt_or_ge a 1
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[bad,f10,f13,f14,f15,f5,f6,f9,hh0,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh6]
       ·obtain hh7|hh7:=lt_or_ge τ 2
        ·linarith only[bad,f10,f13,f15,f5,f7,f9,hh0,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·linarith only[f19,f33,f7,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 2
           ·linarith only[f11,hh10,hh9]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,hh10]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f11,f17,hh12]
             ·obtain hh13|hh13:=lt_or_ge ρ 3
              ·linarith only[f11,f14,hh12,hh13,hh2]
              ·obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 27
               ·linarith only[bad,f10,f13,f16,f5,f6,f7,f9,hh0,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) 2
                ·obtain hh16|hh16:=lt_or_ge (τ/2) 4
                 ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh13,hh16]
                 ·obtain f18|f18|f18:=f18
                  ·linarith only[f11,f18,hh16]
                  ·linarith only[bad,f10,f13,f14,f16,f18,f5,f9,hh0,hh2]
                  ·linarith only[bad,f10,f11,f13,f14,f18,f4,f9,hh0,hh16]
                ·linarith only[bad,f10,f13,f16,f5,f6,f9,hh0,hh14,hh15,hh2]
            ·linarith only[bad,f10,f11,f13,f14,f17,f4,f9,hh0,hh10]
         ·linarith only[bad,f10,f13,f15,f33,f5,f9,hh0,hh2,hh7,hh8]
      ·linarith only[bad,f10,f13,f14,f15,f33,f5,f9,hh0,hh2,hh5]
     ·linarith only[bad,f10,f13,f15,f5,f6,f9,hh0,hh2,hh3,hh4]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f13,f19,f6,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f34,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge (2*a+5*ρ-2*τ) 1
      ·linarith only[bad,f10,f15,f16,f22,f34,f4,f6,f9,hh0,hh4,hh5]
      ·obtain f31|f31|f31:=f31
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f31,f34,f4,f6,f9,f97,hh0,hh4]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 2
         ·linarith only[f11,f97,hh8]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f11,f17,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,f17,hh10]
           ·linarith only[bad,f10,f11,f13,f16,f31,f34,f4,f6,f9,hh0,hh10,hh4]
          ·linarith only[bad,f10,f11,f13,f14,f17,f4,f9,hh0,hh8]
        ·linarith only[f34,f97,hh4]
        ·obtain hh8|hh8:=lt_or_ge (t/2) 2
         ·linarith only[f34,f97,hh8]
         ·linarith only[bad,f10,f13,f15,f16,f31,f34,f4,f6,f9,hh0,hh8]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[bad,f10,f14,f15,f16,f3,f34,f4,f6,f9,hh0,hh4,hh9]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-1)
           ·obtain hh11|hh11:=lt_or_ge a 3
            ·first | linarith only[bad,f10,f14,f15,f16,f3,f34,f6,f9,hh0,hh11,hh4,hh9] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
             ·obtain f17|f17|f17:=f17
              ·linarith only[f17,f19,f22,f34,f35,hh11,hh12,hh4]
              ·linarith only[bad,f10,f16,f17,f31,f34,f4,f6,f9,f97,hh0,hh4]
              ·linarith only[bad,f10,f13,f14,f17,f34,f35,f4,f6,f9,hh0,hh12,hh4]
             ·obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 13
              ·linarith only[f19,f31,f6,hh10,hh11,hh13]
              ·obtain hh14|hh14:=lt_or_ge ρ 1
               ·linarith only[f19,f31,f6,hh10,hh11,hh14,hh8]
               ·linarith only[bad,f10,f13,f16,f34,f35,f4,f6,f9,hh0,hh12,hh14,hh4]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            ·linarith only[f33,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
             ·linarith only[f33,f34,f35,hh11,hh12,hh4]
             ·obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 8
              ·linarith only[bad,f10,f15,f31,f34,f4,f6,f9,f97,hh0,hh13,hh4]
              ·linarith only[bad,f10,f15,f33,f34,f4,f6,f9,f97,hh0,hh11,hh13,hh4]
         ·linarith only[bad,f10,f15,f16,f31,f4,f6,f9,f97,hh0,hh8]
        ·obtain hh8|hh8:=lt_or_ge (t/2) 2
         ·linarith only[f13,f34,f6,f97,hh8]
         ·linarith only[bad,f10,f13,f15,f16,f31,f34,f4,f6,f9,hh0,hh8]
        ·obtain f17|f17|f17:=f17
         ·linarith only[bad,f10,f13,f16,f17,f34,f4,f6,f9,f97,hh0,hh4]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 3
          ·linarith only[f11,f17,hh9]
          ·linarith only[bad,f10,f11,f13,f16,f31,f34,f4,f6,f9,hh0,hh4,hh9]
         ·linarith only[bad,f10,f13,f14,f17,f4,f6,f9,f97,hh0,hh3]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f19,f97]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[bad,f10,f15,f3,f31,f34,f4,f6,f8,f9,hh0,hh4,hh7]
        ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
         rcases divided with zP|zP
         ·obtain cut0|cut0:(t<=(2:ℤ))\/(3:ℤ)<=t:=by omega
          ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2) < 0:=by clear*-zB;omega
           have w1:-τ<=(0:ℤ):=by clear*-ht zP dv ht cut0;omega
           have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
           have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
           have w5:-2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0;omega
           have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0;omega
           have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht cut0;omega
           have w82:-7*a-20*ρ+8*τ-3*y<=(0:ℤ):=by clear*-f22 zP dv ht cut0;omega
           have w88:-((a)/2)+2<=(0:ℤ):=by clear*-hh7 zP dv ht cut0;omega
           have w100:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           have w101:t<=(2:ℤ):=by clear*-zP dv ht cut0;omega
           linarith only[w1,w2,w3,w5,w6,w7,w82,w88,w100,w101,zL]
          ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2) < 0:=by clear*-zB;omega
           have w1:-τ<=(0:ℤ):=by clear*-ht zP dv ht cut0;omega
           have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
           have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
           have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0;omega
           have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0;omega
           have w24:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0;omega
           have w81:y-1<=(-1:ℤ):=by clear*-hh0 zP dv ht cut0;omega
           have w87:-7*a-20*ρ+24*τ-3*y+3*H<=(0:ℤ):=by clear*-f31 zP dv ht cut0;omega
           have w100:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           have w101:-t<=(-3:ℤ):=by clear*-zP dv ht cut0;omega
           linarith only[w1,w2,w3,w4,w6,w24,w81,w87,w100,w101,zL]
         ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2) < 0:=by clear*-zB;omega
          have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
          have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
          have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
          have w24:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
          have w47:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          have w81:y-1<=(-1:ℤ):=by clear*-hh0 zP dv ht;omega
          have w87:-7*a-20*ρ+24*τ-3*y+3*H<=(0:ℤ):=by clear*-f31 zP dv ht;omega
          have w88:-((a)/2)+2<=(0:ℤ):=by clear*-hh7 zP dv ht;omega
          have w99:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          linarith only[w2,w3,w6,w24,w47,w81,w87,w88,w99,zL]
       ·linarith only[bad,f10,f13,f15,f31,f34,f4,f6,f8,f9,hh0,hh4]
  ·obtain hh2|hh2:=lt_or_ge a 1
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[bad,f10,f13,f14,f15,f5,f6,f9,hh0,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh6]
       ·obtain hh7|hh7:=lt_or_ge τ 2
        ·linarith only[bad,f10,f13,f15,f5,f7,f9,hh0,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·linarith only[f19,f33,f7,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 2
           ·linarith only[f11,hh10,hh9]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,hh10]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f11,f17,hh12]
             ·obtain hh13|hh13:=lt_or_ge ρ 3
              ·linarith only[f11,f14,hh12,hh13,hh2]
              ·obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 27
               ·linarith only[bad,f10,f13,f16,f5,f6,f7,f9,hh0,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) 2
                ·obtain hh16|hh16:=lt_or_ge (τ/2) 4
                 ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh13,hh16]
                 ·obtain f18|f18|f18:=f18
                  ·linarith only[f11,f18,hh16]
                  ·linarith only[bad,f10,f13,f14,f16,f18,f5,f9,hh0,hh2]
                  ·linarith only[bad,f10,f11,f13,f14,f18,f4,f9,hh0,hh16]
                ·linarith only[bad,f10,f13,f16,f5,f6,f9,hh0,hh14,hh15,hh2]
            ·linarith only[bad,f10,f11,f13,f14,f17,f4,f9,hh0,hh10]
         ·linarith only[bad,f10,f13,f15,f33,f5,f9,hh0,hh2,hh7,hh8]
      ·linarith only[bad,f10,f13,f14,f15,f33,f5,f9,hh0,hh2,hh5]
     ·linarith only[bad,f10,f13,f15,f5,f6,f9,hh0,hh2,hh3,hh4]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f13,f19,f6,hh2,hh3]
    ·obtain f24|f24|f24|f24:=f24
     ·linarith only[bad,f10,f13,f15,f22,f24,f4,f6,f9,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f34,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge a 2
       ·linarith only[bad,f10,f15,f16,f24,f34,f4,f6,f9,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[f3,f4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f24,hh8]
         ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
          ·linarith only[bad,f10,f13,f15,f22,f34,f4,f6,f9,f97,hh0,hh5]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 2
           ·linarith only[f11,f97,hh10]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,hh10]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f11,f17,hh12]
             ·linarith only[bad,f10,f11,f13,f16,f22,f34,f4,f6,f9,hh0,hh12,hh5]
            ·linarith only[bad,f10,f11,f13,f17,f24,f4,f9,hh0,hh10]
          ·linarith only[f34,f97,hh5]
          ·obtain hh10|hh10:=lt_or_ge (a/2) 3
           ·linarith only[bad,f10,f15,f16,f22,f3,f4,f6,f9,f97,hh0,hh10]
           ·linarith only[bad,f10,f13,f15,f16,f22,f3,f4,f9,hh0,hh10]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-1)
           ·obtain hh11|hh11:=lt_or_ge a 3
            ·linarith only[bad,f10,f15,f16,f24,f3,f34,f6,f9,hh0,hh11,hh5,hh7]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
             ·obtain f17|f17|f17:=f17
              ·linarith only[f17,f19,f24,f34,f35,hh11,hh12,hh5]
              ·linarith only[bad,f10,f16,f17,f22,f34,f4,f6,f9,f97,hh0,hh5]
              ·linarith only[bad,f10,f13,f17,f24,f34,f35,f4,f6,f9,hh0,hh12,hh5]
             ·obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 13
              ·linarith only[f19,f22,f6,hh10,hh11,hh13]
              ·obtain hh14|hh14:=lt_or_ge ρ 1
               ·linarith only[bad,f10,f16,f19,f22,f4,f9,hh10,hh11,hh14]
               ·linarith only[bad,f10,f13,f16,f34,f35,f4,f6,f9,hh0,hh12,hh14,hh5]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
             ·linarith only[f33,hh10,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
              ·linarith only[f33,f34,f35,hh12,hh13,hh5]
              ·obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 8
               ·linarith only[bad,f10,f15,f22,f3,f34,f4,f6,f9,hh0,hh11,hh14,hh5]
               ·linarith only[bad,f10,f15,f3,f33,f34,f4,f6,f9,hh0,hh11,hh12,hh14,hh5]
            ·linarith only[f19,f3,f4,f97,hh11]
          ·obtain hh10|hh10:=lt_or_ge t 3
           ·linarith only[f13,f6,f97,hh10]
           ·obtain hh11|hh11:=lt_or_ge (t/2) 2
            ·linarith only[f34,hh10,hh11]
            ·linarith only[bad,f10,f13,f15,f16,f22,f34,f4,f6,f9,hh0,hh11]
          ·obtain f17|f17|f17:=f17
           ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
            rcases divided with zP|zP
            ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2) < 0:=by clear*-zB;omega
             have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
             have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
             have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
             have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
             have w15:-t+2*((t)/2)<=(0:ℤ):=by clear*-te zP dv ht;omega
             have w24:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
             have w81:y-1<=(-1:ℤ):=by clear*-hh0 zP dv ht;omega
             have w86:-((t)/2)+1<=(0:ℤ):=by clear*-hh5 zP dv ht;omega
             have w90:-ρ+1<=(0:ℤ):=by clear*-f97 zP dv ht;omega
             have w91:τ-3<=(0:ℤ):=by clear*-f17 zP dv ht;omega
             have w103:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             linarith only[w2,w3,w4,w6,w15,w24,w81,w86,w90,w91,w103,zL]
            ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2) < 0:=by clear*-zB;omega
             have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
             have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
             have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
             have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
             have w15:-t+2*((t)/2)<=(0:ℤ):=by clear*-te zP dv ht;omega
             have w24:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
             have w48:-(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w81:y-1<=(-1:ℤ):=by clear*-hh0 zP dv ht;omega
             have w86:-((t)/2)+1<=(0:ℤ):=by clear*-hh5 zP dv ht;omega
             have w90:-ρ+1<=(0:ℤ):=by clear*-f97 zP dv ht;omega
             have w91:τ-3<=(0:ℤ):=by clear*-f17 zP dv ht;omega
             linarith only[w2,w3,w4,w6,w15,w24,w48,w81,w86,w90,w91,zL]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,f17,hh11]
            ·linarith only[bad,f10,f11,f13,f16,f22,f34,f4,f6,f9,hh0,hh11,hh5]
           ·linarith only[bad,f10,f13,f17,f24,f3,f4,f9,f97,hh0,hh7]
          ·linarith only[bad,f10,f13,f15,f16,f22,f4,f9,f97,hh0]
          ·linarith only[f19,f97]
          ·linarith only[f19,f97]
     ·obtain hh5|hh5:=lt_or_ge (a/2) 1
      ·linarith only[f24,f3,hh2,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh3,hh6]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f22,f24,f34,f6,f9,f97,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 2
         ·linarith only[f11,f97,hh8]
         ·linarith only[bad,f10,f11,f13,f16,f22,f24,f34,f6,f9,hh0,hh6,hh8]
        ·linarith only[f34,f97,hh6]
        ·linarith only[bad,f10,f13,f15,f16,f22,f24,f6,f9,f97,hh0]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·first | linarith only[bad,f10,f15,f16,f22,f24,f34,f6,f9,hh0,hh6,hh8] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·first | linarith only[bad,f10,f14,f15,f16,f24,f34,f6,f9,hh0,hh6,hh9] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·linarith only[f24,f3,hh10,hh9]
           ·linarith only[f19,f3,f4,f97,hh10]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 3
         ·linarith only[f24,f3,f97,hh0,hh8]
         ·linarith only[bad,f10,f13,f15,f16,f22,f24,f3,f9,hh0,hh8]
        ·linarith only[bad,f10,f13,f16,f22,f24,f34,f6,f9,f97,hh0,hh6]
        ·linarith only[bad,f10,f13,f15,f16,f22,f24,f9,f97,hh0]
        ·linarith only[f19,f97]
        ·linarith only[f19,f97]
     ·linarith only[bad,f10,f13,f15,f16,f22,f24,f4,f9,hh0]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·obtain f20|f20:=f20
   ·obtain hh3|hh3:=lt_or_ge (t/2) 1
    ·linarith only[f34,hh1,hh3]
    ·obtain f31|f31|f31:=f31
     ·linarith only[bad,f10,f13,f15,f19,f20,f31,f34,f4,f6,f9,hh3]
     ·obtain hh5|hh5:=lt_or_ge (a/2) 2
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
       ·linarith only[bad,f10,f14,f15,f20,f34,f35,f37,f4,f6,f9,hh0,hh3,hh6]
       ·obtain hh7|hh7:=lt_or_ge (ρ/2) 0
        ·obtain hh8|hh8:=lt_or_ge a 3
         ·linarith only[f12,f14,f8,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
          ·linarith only[f14,f20,f33,hh0,hh8,hh9]
          ·linarith only[bad,f10,f13,f15,f19,f3,f33,f4,f8,f9,hh5,hh9]
        ·linarith only[bad,f10,f12,f13,f15,f19,f20,f5,f6,f9,hh1,hh7]
      ·obtain hh6|hh6:=lt_or_ge t 3
       ·linarith only[f13,f3,f4,f6,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 2
        ·linarith only[f34,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ρ (-2)
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) (-1)
          ·obtain hh10|hh10:=lt_or_ge (a/2) 4
           ·linarith only[f14,f3,f4,f8,hh10,hh8]
           ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
            rcases divided with zP|zP
            ·obtain cut0|cut0:(((t)/2)<=(2:ℤ))\/(3:ℤ)<=((t)/2):=by omega
             ·have w5:-2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0;omega
              have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0;omega
              have w16:t-2*((t)/2)<=(0:ℤ):=by clear*-te zP dv ht cut0;omega
              have w25:-a+2*((a)/2)<=(0:ℤ):=by clear*-f3 zP dv ht cut0;omega
              have w81:-y+1<=(0:ℤ):=by clear*-hh0 zP dv ht cut0;omega
              have w91:-((a)/2)+4<=(0:ℤ):=by clear*-hh10 zP dv ht cut0;omega
              have w104:((t)/2)<=(2:ℤ):=by clear*-zP dv ht cut0;omega
              linarith only[w5,w6,w16,w25,w81,w91,w104]
             ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2) < 0:=by clear*-zB;omega
              have w1:-τ<=(0:ℤ):=by clear*-ht zP dv ht cut0;omega
              have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
              have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
              have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0;omega
              have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0;omega
              have w8:y-1<=(0:ℤ):=by clear*-yh zP dv ht cut0;omega
              have w15:-t+2*((t)/2)<=(0:ℤ):=by clear*-te zP dv ht cut0;omega
              have w24:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0;omega
              have w47:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              have w85:-7*a-20*ρ+24*τ-3*y+3*H<=(0:ℤ):=by clear*-f31 zP dv ht cut0;omega
              have w104:-((t)/2)<=(-3:ℤ):=by clear*-zP dv ht cut0;omega
              linarith only[w1,w2,w3,w4,w6,w8,w15,w24,w47,w85,w104,zL]
            ·have w47:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w83:τ<=(0:ℤ):=by clear*-f20 zP dv ht;omega
             have w102:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             linarith only[w47,w83,w102]
          ·linarith only[f12,hh8,hh9]
         ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
          rcases divided with zP|zP
          ·have zL:569068*a+4356640*ρ-3999825*τ+2257344*H-227312*y+2906816*(wci 2 τ)+56791*i+224671*m+2347176*((a)/2) < 0:=by clear*-zB;omega
           have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
           have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
           have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
           have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
           have w8:y-1<=(0:ℤ):=by clear*-yh zP dv ht;omega
           have w15:-t+2*((t)/2)<=(0:ℤ):=by clear*-te zP dv ht;omega
           have w24:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
           have w47:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           have w83:τ<=(0:ℤ):=by clear*-f20 zP dv ht;omega
           have w88:-((t)/2)+2<=(0:ℤ):=by clear*-hh7 zP dv ht;omega
           have w89:-ρ-2<=(0:ℤ):=by clear*-hh8 zP dv ht;omega
           linarith only[w2,w3,w4,w6,w8,w15,w24,w47,w83,w88,w89,zL]
          ·have w47:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           have w83:τ<=(0:ℤ):=by clear*-f20 zP dv ht;omega
           have w100:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           linarith only[w47,w83,w100]
     ·obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       ·linarith only[f12,f14,f20,f33,hh0,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f31,f33,f4,f8,f9,hh6]
      ·linarith only[bad,f10,f12,f13,f15,f19,f20,f5,f6,f9,hh1,hh5]
   ·linarith only[f20,hh0]
theorem qPS {j:ℕ} (lev:2<=j):
 zj9 ⟨217832,2257344,0,-227312,-2257169,2906816,0⟩ wfT 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=qNp s div info lev
  norm_num [wfT,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qQJ s div info lev
  norm_num [wfT,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qIC s div info lev
  by_cases ap:(1:ℤ) <= a<;>norm_num [wfT,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=qNI s div info lev
  norm_num [wfT,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qNo s div info lev
  norm_num [wfT,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem zsj {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6226243,2925490,3936928,954588,76791,383376,244671⟩:Rate).total
  ((⟨217832,2257344,0,-227312,-2257169,2906816,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  wcE ⟨6226243,2925490,3936928,954588,76791,383376,244671⟩
   3999610 500 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold wcE
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem zwX {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6226243,3144490,3936928,1173588,56791,158376,224671⟩:Rate).total
  ((⟨217832,2257344,0,-227312,-2257169,2906816,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  wcE ⟨6226243,3144490,3936928,1173588,56791,158376,224671⟩
   3999610 500 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold wcE
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
private theorem xfd {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1083588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-yl yh;omega
 have f20:0 <= -τ\/0 <= -y:=by clear*-yu;omega
 have f22:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f24:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= -(a%2)\/0 <= -ρ-2/\0 <= 3*a-8*τ:=by clear*-pos d;omega
 have f28:0 <= τ-(2)\/0 <= (0)-τ\/0 <= (8*a+20*ρ-8*τ)-(5)\/0 <= (3)-(8*a+20*ρ-8*τ)\/0 <= H-1:=by clear*-e1 mh;omega
 have f30:0 <= (8*a+20*ρ-8*τ)-1\/0 <= τ-1\/0 <= -a:=by have hn70:=s.ht;clear*-d e0 hn70;omega
 have f31:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f33:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f34:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f35:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f36:0 <= φ+1:=by clear*-floor0;omega
 have f37:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f41:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f42:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f43:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f44:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f47:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1083588*((a%2))+0):=by clear*-zB;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 ·obtain hh1|hh1:=lt_or_ge (t/2) 0
  ·linarith only[f13,f19,f34,f6,f7,hh1]
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge τ 1
      ·linarith only[f19,f30,f33,f7,hh3,hh5]
      ·obtain f20|f20:=f20
       ·linarith only[f20,hh5]
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·linarith only[f47,hh5]
        ·linarith only[f13,f19,f47,f6,f7]
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f19,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[f20,f35,f47,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·obtain f22|f22:=f22
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 1
           ·linarith only[f11,hh10,hh5]
           ·linarith only[f11,f20,f22,f47,hh10,hh4]
          ·linarith only[bad,f98,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
          ·linarith only[bad,f98,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 1
          ·linarith only[f11,hh5,hh9]
          ·linarith only[bad,f98,f10,f11,f20,f22,f36,f4,f47,f9,hh4,hh9]
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f19,f30,f4,f47,f5,f6,f9,hh0,hh5]
        ·linarith only[f20,f33,f47,hh0,hh3,hh5]
        ·linarith only[f20,f47,hh0,hh5]
        ·linarith only[f33,f47,hh0,hh3]
     ·obtain f20|f20:=f20
      ·linarith only[f19,f20,f30,f33,f7,hh3]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[f19,f30,f33,f47,f7,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[bad,f98,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f19,f35,f4,f47,f5,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f20,f35,f36,f4,f47,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f20,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·linarith only[f11,f19,f30,f33,f7,hh3,hh7]
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·linarith only[bad,f98,f10,f11,f13,f20,f3,f36,f4,f47,f9,hh10,hh7]
           ·linarith only[bad,f98,f10,f11,f13,f20,f3,f36,f47,f6,f9,hh10,hh7,hh9]
          ·linarith only[bad,f98,f10,f11,f20,f31,f36,f4,f47,f6,f9,hh7,hh9]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
       ·linarith only[bad,f98,f10,f13,f20,f35,f4,f47,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[bad,f98,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[f33,f47,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[bad,f98,f10,f13,f19,f33,f36,f4,f6,f8,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh5,hh6]
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f98,f10,f30,f31,f33,f35,f36,f4,f6,f7,f9,hh3,hh6]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f30,hh8]
         ·obtain hh9|hh9:=lt_or_ge ρ (-1)
          ·obtain hh10|hh10:=lt_or_ge a 6
           ·linarith only[f30,f8,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) 5
            ·linarith only[f13,f31,f8,hh10,hh11,hh4]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             ·linarith only[f13,f31,f33,f8,hh10,hh12,hh4]
             ·linarith only[f13,f19,f31,f33,f8,hh12,hh4]
          ·linarith only[bad,f98,f10,f19,f31,f35,f4,f6,f9,hh0,hh4,hh6,hh9]
        ·linarith only[bad,f98,f10,f13,f19,f31,f35,f4,f6,f8,f9,hh0,hh6]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge a 4
       ·linarith only[f8,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f3,f4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[bad,f98,f10,f13,f19,f3,f36,f6,f9,hh4,hh5,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 3
          ·obtain f20|f20:=f20
           ·linarith only[bad,f98,f10,f13,f20,f3,f36,f4,f6,f9,hh4,hh8,hh9]
           ·linarith only[bad,f98,f10,f20,f3,f33,f36,f4,f6,f9,hh3,hh4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 4
           ·obtain f31|f31|f31:=f31
            ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
             rcases divided with zP|zP
             ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
              have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
              have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
              have w5:-2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
              have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
              have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht;omega
              have w55:-φ-1<=(0:ℤ):=by clear*-f36 zP dv ht;omega
              have w81:ρ<=(-1:ℤ):=by clear*-hh5 zP dv ht;omega
              have w85:-((a)/2)+3<=(0:ℤ):=by clear*-hh9 zP dv ht;omega
              have w86:t-4<=(-1:ℤ):=by clear*-hh10 zP dv ht;omega
              have w87:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht;omega
              have w99:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              linarith only[w2,w3,w5,w6,w7,w55,w81,w85,w86,w87,w99,zL]
             ·have w5:-2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
              have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht;omega
              have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              have w81:ρ<=(-1:ℤ):=by clear*-hh5 zP dv ht;omega
              have w86:t-4<=(-1:ℤ):=by clear*-hh10 zP dv ht;omega
              have w87:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht;omega
              have w98:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              linarith only[w5,w7,w46,w81,w86,w87,w98]
            ·linarith only[bad,f98,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
            ·linarith only[bad,f98,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 4
            ·obtain f20|f20:=f20
             ·linarith only[bad,f98,f10,f13,f20,f3,f36,f4,f6,f9,hh10,hh11,hh4]
             ·obtain f31|f31|f31:=f31
              ·first | linarith only[bad,f98,f10,f19,f3,f30,f31,f36,f4,f9,hh5,hh9] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
              ·linarith only[bad,f98,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
              ·linarith only[bad,f98,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
            ·obtain f22|f22:=f22
             ·obtain f20|f20:=f20
              ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·obtain cut0|cut0:(y<=(0:ℤ))\/(1:ℤ)<=y:=by omega
                ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
                 have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
                 have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
                 have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0;omega
                 have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0;omega
                 have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w55:-φ-1<=(0:ℤ):=by clear*-f36 zP dv ht cut0;omega
                 have w87:-((a)/2)+4<=(0:ℤ):=by clear*-hh11 zP dv ht cut0;omega
                 have w88:-7*a-20*ρ+8*τ-3*y<=(0:ℤ):=by clear*-f22 zP dv ht cut0;omega
                 have w89:τ<=(0:ℤ):=by clear*-f20 zP dv ht cut0;omega
                 have w102:y<=(0:ℤ):=by clear*-zP dv ht cut0;omega
                 linarith only[w2,w3,w6,w23,w46,w55,w87,w88,w89,w102,zL]
                ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
                 have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
                 have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
                 have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0;omega
                 have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0;omega
                 have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w55:-φ-1<=(0:ℤ):=by clear*-f36 zP dv ht cut0;omega
                 have w80:-2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh4 zP dv ht cut0;omega
                 have w89:τ<=(0:ℤ):=by clear*-f20 zP dv ht cut0;omega
                 have w102:-y<=(-1:ℤ):=by clear*-zP dv ht cut0;omega
                 linarith only[w2,w3,w6,w23,w46,w55,w80,w89,w102,zL]
               ·have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                have w89:τ<=(0:ℤ):=by clear*-f20 zP dv ht;omega
                have w100:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                linarith only[w46,w89,w100]
              ·obtain f31|f31|f31:=f31
               ·first | linarith only[bad,f98,f10,f19,f3,f30,f31,f36,f4,f9,hh11,hh5] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
               ·linarith only[bad,f98,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
               ·linarith only[bad,f98,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
             ·first | linarith only[bad,f98,f10,f19,f22,f3,f30,f36,f4,f9,hh11,hh5] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
      ·linarith only[bad,f98,f10,f13,f19,f33,f36,f4,f8,f9,hh3,hh5]
   ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    ·linarith only[f30,f47]
    ·linarith only[f13,f19,f47,f6,f7]
    ·linarith only[f14,f30,f47,f7]
    ·linarith only[f14,f19,f30,f47,f7]
    ·linarith only[f13,f19,f30,f47,f6,f7]
    ·linarith only[f14,f30,f35,f47,f7,hh0,hh1]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f30,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[bad,f98,f10,f11,f13,f20,f34,f36,f4,f47,f6,f9,hh5,hh6]
       ·obtain f22|f22:=f22
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f98,f10,f11,f20,f31,f35,f36,f4,f47,f6,f9,hh5,hh6]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
        ·linarith only[bad,f98,f10,f11,f20,f22,f35,f36,f4,f47,f6,f9,hh5,hh6]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f98,f10,f14,f20,f30,f4,f47,f6,f7,f9,hh0]
    ·linarith only[bad,f98,f10,f14,f19,f30,f4,f47,f6,f7,f9,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
    ·linarith only[f19,f30,f47,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
       rcases divided with zP|zP
       ·obtain cut0|cut0:(((τ)/2)<=(0:ℤ))\/(1:ℤ)<=((τ)/2):=by omega
        ·have w39:τ-2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0;omega
         have w78:-τ+1<=(0:ℤ):=by clear*-f30 zP dv ht cut0;omega
         have w94:((τ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0;omega
         linarith only[w39,w78,w94]
        ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
         have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
         have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
         have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0;omega
         have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0;omega
         have w37:-τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0;omega
         have w76:φ<=(-1:ℤ):=by clear*-hh0 zP dv ht cut0;omega
         have w79:-φ-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht cut0;omega
         have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0;omega
         have w81:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht cut0;omega
         have w93:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         have w94:-((τ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0;omega
         linarith only[w2,w3,w6,w23,w37,w76,w79,w80,w81,w93,w94,zL]
       ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
        have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
        have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
        have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
        have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
        have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        have w76:φ<=(-1:ℤ):=by clear*-hh0 zP dv ht;omega
        have w79:-φ-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht;omega
        have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht;omega
        have w81:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht;omega
        have w92:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        linarith only[w2,w3,w6,w23,w46,w76,w79,w80,w81,w92,zL]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f98,f10,f14,f19,f20,f30,f35,f5,f6,f9,hh0,hh1]
    ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[f13,f19,f47,f6,f7]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f19,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f19,f30,f47,f5,f9,hh0,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
        ·first
         | (clear*-bad f98 ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze;omega)
         | linarith only[bad,f98,f8,f9,f10,f11,f19,f20,f30,f47,ze,hh0,hh3,hh4,hh5]
         | (clear*-bad f98 ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze
            obtain hτ|hτ:=lt_or_ge (τ/2) 3<;>omega)
       ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
        rcases divided with zP|zP
        ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
         have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
         have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
         have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
         have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
         have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht;omega
         have w15:a+y+ρ-2*τ-2*((a+ρ-2*τ+y)/2)<=(0:ℤ):=by clear*-ze zP dv ht;omega
         have w29:-2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
         have w78:-8*a-20*ρ+8*τ+1<=(0:ℤ):=by clear*-f30 zP dv ht;omega
         have w79:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
         have w81:((a+ρ-2*τ+y)/2)<=(-1:ℤ):=by clear*-hh5 zP dv ht;omega
         have w82:-2*φ+2*a+y+2*ρ+4*τ-2*t-2<=(0:ℤ):=by clear*-f47 zP dv ht;omega
         have w94:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         linarith only[w2,w3,w4,w6,w7,w15,w29,w78,w79,w81,w82,w94,zL]
        ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
         have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
         have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
         have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
         have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
         have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht;omega
         have w29:-2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
         have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         have w78:-8*a-20*ρ+8*τ+1<=(0:ℤ):=by clear*-f30 zP dv ht;omega
         have w79:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
         have w82:-2*φ+2*a+y+2*ρ+4*τ-2*t-2<=(0:ℤ):=by clear*-f47 zP dv ht;omega
         have w93:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         linarith only[w2,w3,w4,w6,w7,w29,w46,w78,w79,w82,w93,zL]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f9,hh3,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f98,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f9,hh0,hh3,hh4]
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge (a%2) 1
        ·obtain f20|f20:=f20
         ·linarith only[bad,f98,f10,f13,f19,f20,f30,f9,hh0,hh7]
         ·obtain f31|f31|f31:=f31
          ·linarith only[bad,f98,f10,f13,f19,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f98,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f98,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge y 1
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[f13,f19,f30,f6,f8,hh5,hh9]
          ·obtain f31|f31|f31:=f31
           ·first | linarith only[bad,f98,f10,f19,f30,f31,f4,f9,hh0,hh3,hh5] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
           ·linarith only[bad,f98,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
           ·linarith only[bad,f98,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge (t/2) 1
          ·linarith only[f13,f30,f34,f6,f8,hh5,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           ·obtain f20|f20:=f20
            ·linarith only[f20,f30,f33,hh10,hh5,hh8]
            ·linarith only[f20,hh8]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 1
            ·linarith only[f19,f22,f33,f8,hh10,hh11]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f98,f10,f13,f20,f4,f9,hh0,hh11,hh8]
             ·linarith only[f20,hh8]
       ·linarith only[f12,hh5,hh6]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f19,f4,f47,f9,hh0,hh3,hh5]
       ·linarith only[f47,hh4]
       ·linarith only[bad,f98,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·linarith only[f19,f47,hh3,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f4,f47,f6,f9,hh0,hh3,hh5]
       ·linarith only[bad,f98,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
         rcases divided with zP|zP
         ·obtain cut0|cut0:(((ρ)/2)<=(-1:ℤ))\/(0:ℤ)<=((ρ)/2):=by omega
          ·have w40:ρ-2*((ρ)/2)<=(1:ℤ):=by clear*-f12 zP dv ht cut0;omega
           have w81:-ρ<=(0:ℤ):=by clear*-hh5 zP dv ht cut0;omega
           have w96:((ρ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0;omega
           linarith only[w40,w81,w96]
          ·obtain cut1|cut1:(((τ)/2)<=(0:ℤ))\/(1:ℤ)<=((τ)/2):=by omega
           ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
            have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0 cut1;omega
            have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0 cut1;omega
            have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0 cut1;omega
            have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0 cut1;omega
            have w41:-ρ+2*((ρ)/2)<=(0:ℤ):=by clear*-f12 zP dv ht cut0 cut1;omega
            have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht cut0 cut1;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
            have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0 cut1;omega
            have w79:-a+1<=(0:ℤ):=by clear*-hh3 zP dv ht cut0 cut1;omega
            have w80:-t+1<=(0:ℤ):=by clear*-hh4 zP dv ht cut0 cut1;omega
            have w83:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0 cut1;omega
            have w90:τ-2*((τ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
            have w96:-((ρ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
            have w97:((τ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
            linarith only[w2,w3,w4,w23,w41,w46,w76,w79,w80,w83,w90,w96,w97,zL]
           ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
            have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0 cut1;omega
            have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0 cut1;omega
            have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0 cut1;omega
            have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0 cut1;omega
            have w37:-τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0 cut1;omega
            have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0 cut1;omega
            have w81:-ρ<=(0:ℤ):=by clear*-hh5 zP dv ht cut0 cut1;omega
            have w82:-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht cut0 cut1;omega
            have w83:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0 cut1;omega
            have w95:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
            have w97:-((τ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0 cut1;omega
            linarith only[w2,w3,w6,w23,w37,w76,w81,w82,w83,w95,w97,zL]
         ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
          have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
          have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
          have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
          have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
          have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht;omega
          have w81:-ρ<=(0:ℤ):=by clear*-hh5 zP dv ht;omega
          have w82:-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht;omega
          have w83:y<=(0:ℤ):=by clear*-f20 zP dv ht;omega
          have w94:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          linarith only[w2,w3,w6,w23,w46,w76,w81,w82,w83,w94,zL]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f30,hh8]
         ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh3,hh4,hh5,hh8]
       ·linarith only[bad,f98,f10,f13,f30,f4,f47,f6,f9,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain f31|f31|f31:=f31
         ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
          rcases divided with zP|zP
          ·obtain cut0|cut0:(((ρ)/2)<=(-1:ℤ))\/(0:ℤ)<=((ρ)/2):=by omega
           ·have w40:ρ-2*((ρ)/2)<=(1:ℤ):=by clear*-f12 zP dv ht cut0;omega
            have w81:-ρ<=(0:ℤ):=by clear*-hh5 zP dv ht cut0;omega
            have w97:((ρ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0;omega
            linarith only[w40,w81,w97]
           ·obtain cut1|cut1:(((τ)/2)<=(0:ℤ))\/(1:ℤ)<=((τ)/2):=by omega
            ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
             have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0 cut1;omega
             have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0 cut1;omega
             have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0 cut1;omega
             have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0 cut1;omega
             have w41:-ρ+2*((ρ)/2)<=(0:ℤ):=by clear*-f12 zP dv ht cut0 cut1;omega
             have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht cut0 cut1;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0 cut1;omega
             have w79:-a+1<=(0:ℤ):=by clear*-hh3 zP dv ht cut0 cut1;omega
             have w80:-t+1<=(0:ℤ):=by clear*-hh4 zP dv ht cut0 cut1;omega
             have w83:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0 cut1;omega
             have w91:τ-2*((τ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
             have w97:-((ρ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
             have w98:((τ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
             linarith only[w2,w3,w4,w23,w41,w46,w76,w79,w80,w83,w91,w97,w98,zL]
            ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
             have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0 cut1;omega
             have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0 cut1;omega
             have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0 cut1;omega
             have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0 cut1;omega
             have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0 cut1;omega
             have w37:-τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0 cut1;omega
             have w80:-t+1<=(0:ℤ):=by clear*-hh4 zP dv ht cut0 cut1;omega
             have w82:-φ-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht cut0 cut1;omega
             have w83:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0 cut1;omega
             have w84:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht cut0 cut1;omega
             have w96:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w98:-((τ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0 cut1;omega
             linarith only[w2,w3,w4,w6,w23,w37,w80,w82,w83,w84,w96,w98,zL]
          ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
           have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
           have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
           have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
           have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
           have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
           have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           have w80:-t+1<=(0:ℤ):=by clear*-hh4 zP dv ht;omega
           have w82:-φ-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht;omega
           have w83:y<=(0:ℤ):=by clear*-f20 zP dv ht;omega
           have w84:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht;omega
           have w95:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           linarith only[w2,w3,w4,w6,w23,w46,w80,w82,w83,w84,w95,zL]
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
   ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    ·linarith only[f30,f47]
    ·linarith only[f13,f19,f47,f6,f7]
    ·linarith only[f14,f30,f47,f7]
    ·linarith only[f14,f19,f30,f47,f7]
    ·linarith only[f13,f19,f30,f47,f6,f7]
    ·linarith only[f13,f14,f19,f30,f47,f6,f7]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
       rcases divided with zP|zP
       ·obtain cut0|cut0:(((ρ)/2)<=(-1:ℤ))\/(0:ℤ)<=((ρ)/2):=by omega
        ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
         have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
         have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
         have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht cut0;omega
         have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0;omega
         have w40:ρ-2*((ρ)/2)<=(1:ℤ):=by clear*-f12 zP dv ht cut0;omega
         have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0;omega
         have w77:-7*a-20*ρ+8*τ-3*y<=(0:ℤ):=by clear*-f22 zP dv ht cut0;omega
         have w78:-τ+1<=(0:ℤ):=by clear*-f30 zP dv ht cut0;omega
         have w81:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht cut0;omega
         have w93:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         have w94:((ρ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0;omega
         linarith only[w2,w3,w7,w23,w40,w76,w77,w78,w81,w93,w94,zL]
        ·obtain cut1|cut1:(((τ)/2)<=(0:ℤ))\/(1:ℤ)<=((τ)/2):=by omega
         ·have w39:τ-2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0 cut1;omega
          have w78:-τ+1<=(0:ℤ):=by clear*-f30 zP dv ht cut0 cut1;omega
          have w95:((τ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
          linarith only[w39,w78,w95]
         ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
          have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0 cut1;omega
          have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0 cut1;omega
          have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0 cut1;omega
          have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0 cut1;omega
          have w37:-τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0 cut1;omega
          have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0 cut1;omega
          have w79:-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht cut0 cut1;omega
          have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0 cut1;omega
          have w81:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht cut0 cut1;omega
          have w93:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          have w95:-((τ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0 cut1;omega
          linarith only[w2,w3,w6,w23,w37,w76,w79,w80,w81,w93,w95,zL]
       ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
        have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
        have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
        have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
        have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
        have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht;omega
        have w79:-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht;omega
        have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht;omega
        have w81:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht;omega
        have w92:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        linarith only[w2,w3,w6,w23,w46,w76,w79,w80,w81,w92,zL]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f30,hh4]
     ·obtain f20|f20:=f20
      ·linarith only[f20,f30]
      ·linarith only[bad,f98,f10,f11,f13,f14,f20,f4,f47,f5,f6,f9,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f98,f10,f13,f20,f22,f30,f4,f47,f5,f6,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f22,f30,f31,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·linarith only[bad,f98,f10,f13,f14,f19,f30,f4,f47,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
       rcases divided with zP|zP
       ·obtain cut0|cut0:(t<=(0:ℤ))\/(1:ℤ)<=t:=by omega
        ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
         have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
         have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
         have w5:-2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0;omega
         have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0;omega
         have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht cut0;omega
         have w9:-8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht cut0;omega
         have w29:-2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht cut0;omega
         have w78:-τ+1<=(0:ℤ):=by clear*-f30 zP dv ht cut0;omega
         have w79:-φ-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht cut0;omega
         have w93:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         have w94:t<=(0:ℤ):=by clear*-zP dv ht cut0;omega
         linarith only[w2,w3,w5,w6,w7,w9,w29,w78,w79,w93,w94,zL]
        ·obtain cut1|cut1:(((ρ)/2)<=(-1:ℤ))\/(0:ℤ)<=((ρ)/2):=by omega
         ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
          have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0 cut1;omega
          have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0 cut1;omega
          have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht cut0 cut1;omega
          have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0 cut1;omega
          have w40:ρ-2*((ρ)/2)<=(1:ℤ):=by clear*-f12 zP dv ht cut0 cut1;omega
          have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0 cut1;omega
          have w77:-7*a-20*ρ+8*τ-3*y<=(0:ℤ):=by clear*-f22 zP dv ht cut0 cut1;omega
          have w78:-τ+1<=(0:ℤ):=by clear*-f30 zP dv ht cut0 cut1;omega
          have w81:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht cut0 cut1;omega
          have w93:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          have w95:((ρ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0 cut1;omega
          linarith only[w2,w3,w7,w23,w40,w76,w77,w78,w81,w93,w95,zL]
         ·obtain cut2|cut2:(((τ)/2)<=(0:ℤ))\/(1:ℤ)<=((τ)/2):=by omega
          ·have w39:τ-2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0 cut1 cut2;omega
           have w78:-τ+1<=(0:ℤ):=by clear*-f30 zP dv ht cut0 cut1 cut2;omega
           have w96:((τ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1 cut2;omega
           linarith only[w39,w78,w96]
          ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
           have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0 cut1 cut2;omega
           have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0 cut1 cut2;omega
           have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0 cut1 cut2;omega
           have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0 cut1 cut2;omega
           have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0 cut1 cut2;omega
           have w37:-τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0 cut1 cut2;omega
           have w79:-φ-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht cut0 cut1 cut2;omega
           have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0 cut1 cut2;omega
           have w81:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht cut0 cut1 cut2;omega
           have w93:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0 cut1 cut2;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           have w94:-t<=(-1:ℤ):=by clear*-zP dv ht cut0 cut1 cut2;omega
           have w96:-((τ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0 cut1 cut2;omega
           linarith only[w2,w3,w4,w6,w23,w37,w79,w80,w81,w93,w94,w96,zL]
       ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
        have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
        have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
        have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
        have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
        have w29:-2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
        have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        have w79:-φ-a-y-ρ+2*τ<=(0:ℤ):=by clear*-f47 zP dv ht;omega
        have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht;omega
        have w81:-4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht;omega
        have w92:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        linarith only[w2,w3,w6,w23,w29,w46,w79,w80,w81,w92,zL]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[bad,f98,f10,f13,f14,f19,f30,f5,f6,f9,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f14,f19,f30,f47,f5,f9,hh0]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f47,hh3]
       ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f98,f10,f13,f14,f19,f30,f5,f9,hh0,hh7]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f98,f10,f13,f19,f20,f4,f7,f9,hh0,hh7]
         ·linarith only[bad,f98,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh7]
       ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
        rcases divided with zP|zP
        ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
         have w0:-a<=(0:ℤ):=by clear*-ha zP dv ht;omega
         have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
         have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
         have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
         have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
         have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht;omega
         have w15:a+y+ρ-2*τ-2*((a+ρ-2*τ+y)/2)<=(0:ℤ):=by clear*-ze zP dv ht;omega
         have w29:-2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
         have w77:-7*a-20*ρ+8*τ-3*y<=(0:ℤ):=by clear*-f22 zP dv ht;omega
         have w81:((a+ρ-2*τ+y)/2)<=(-1:ℤ):=by clear*-hh5 zP dv ht;omega
         have w82:-2*φ+2*a+y+2*ρ+4*τ-2*t-2<=(0:ℤ):=by clear*-f47 zP dv ht;omega
         have w94:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         linarith only[w0,w2,w3,w4,w6,w7,w15,w29,w77,w81,w82,w94,zL]
        ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
         have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
         have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
         have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
         have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
         have w9:-8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
         have w29:-2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
         have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         have w77:-7*a-20*ρ+8*τ-3*y<=(0:ℤ):=by clear*-f22 zP dv ht;omega
         have w78:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
         have w82:-2*φ+2*a+y+2*ρ+4*τ-2*t-2<=(0:ℤ):=by clear*-f47 zP dv ht;omega
         have w93:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         linarith only[w2,w3,w4,w6,w9,w29,w46,w77,w78,w82,w93,zL]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f30,f33,f47,f5,f9,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f98,f10,f13,f14,f19,f20,f30,f5,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f6,f9,hh0,hh3,hh4]
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·linarith only[bad,f98,f10,f13,f14,f19,f22,f5,f6,f9,hh0,hh2]
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f9,hh0,hh4]
      ·linarith only[f13,f19,f47,f6,f7]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f47,hh2]
      ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh4]
      ·linarith only[f47,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f98,f10,f14,f19,f22,f33,f4,f47,f6,f9,hh4,hh6]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f7,f9,hh0,hh6]
        ·linarith only[bad,f98,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh6]
      ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
       rcases divided with zP|zP
       ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
        have w0:-a<=(0:ℤ):=by clear*-ha zP dv ht;omega
        have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
        have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
        have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
        have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht;omega
        have w9:-8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
        have w15:a+y+ρ-2*τ-2*((a+ρ-2*τ+y)/2)<=(0:ℤ):=by clear*-ze zP dv ht;omega
        have w29:-2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
        have w77:-4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
        have w80:((a+ρ-2*τ+y)/2)<=(-1:ℤ):=by clear*-hh4 zP dv ht;omega
        have w81:-2*φ+2*a+y+2*ρ+4*τ-2*t-2<=(0:ℤ):=by clear*-f47 zP dv ht;omega
        have w93:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        linarith only[w0,w2,w3,w4,w7,w9,w15,w29,w77,w80,w81,w93,zL]
       ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
        have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
        have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
        have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
        have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht;omega
        have w9:-8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
        have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
        have w29:-2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
        have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        have w77:-4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
        have w81:-2*φ+2*a+y+2*ρ+4*τ-2*t-2<=(0:ℤ):=by clear*-f47 zP dv ht;omega
        have w92:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        linarith only[w2,w3,w4,w7,w9,w23,w29,w46,w77,w81,w92,zL]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f19,f22,f33,f4,f47,f5,f9,hh4]
     ·linarith only[f33,hh3,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f98,f10,f13,f14,f19,f20,f22,f5,f9,hh0]
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[bad,f98,f10,f13,f20,f5,f6,f9,hh0,hh2,hh3,hh6]
       ·obtain f28|f28|f28|f28|f28:=f28
        ·linarith only[bad,f98,f10,f13,f20,f22,f28,f4,f9,hh0,hh3]
        ·linarith only[bad,f98,f10,f13,f19,f22,f28,f4,f9,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh6,hh8]
         ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
          rcases divided with zP|zP
          ·obtain cut0|cut0:(((ρ)/2)<=(-1:ℤ))\/(0:ℤ)<=((ρ)/2):=by omega
           ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
            have w1:-τ<=(0:ℤ):=by clear*-ht zP dv ht cut0;omega
            have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
            have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
            have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht cut0;omega
            have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0;omega
            have w40:ρ-2*((ρ)/2)<=(1:ℤ):=by clear*-f12 zP dv ht cut0;omega
            have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0;omega
            have w77:-4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht cut0;omega
            have w83:-8*a-20*ρ+8*τ+5<=(0:ℤ):=by clear*-f28 zP dv ht cut0;omega
            have w96:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
            have w97:((ρ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0;omega
            linarith only[w1,w2,w3,w7,w23,w40,w76,w77,w83,w96,w97,zL]
           ·obtain cut1|cut1:(((τ)/2)<=(0:ℤ))\/(1:ℤ)<=((τ)/2):=by omega
            ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
             have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0 cut1;omega
             have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0 cut1;omega
             have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht cut0 cut1;omega
             have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0 cut1;omega
             have w41:-ρ+2*((ρ)/2)<=(0:ℤ):=by clear*-f12 zP dv ht cut0 cut1;omega
             have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht cut0 cut1;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0 cut1;omega
             have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0 cut1;omega
             have w82:-a+1<=(0:ℤ):=by clear*-hh6 zP dv ht cut0 cut1;omega
             have w84:-t+1<=(0:ℤ):=by clear*-hh8 zP dv ht cut0 cut1;omega
             have w91:τ-2*((τ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
             have w97:-((ρ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
             have w98:((τ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
             linarith only[w2,w3,w4,w23,w41,w46,w76,w80,w82,w84,w91,w97,w98,zL]
            ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
             have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0 cut1;omega
             have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0 cut1;omega
             have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0 cut1;omega
             have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0 cut1;omega
             have w37:-τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0 cut1;omega
             have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0 cut1;omega
             have w77:-4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht cut0 cut1;omega
             have w79:-a-y-ρ+2*τ<=(0:ℤ):=by clear*-hh3 zP dv ht cut0 cut1;omega
             have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0 cut1;omega
             have w96:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w98:-((τ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0 cut1;omega
             linarith only[w2,w3,w6,w23,w37,w76,w77,w79,w80,w96,w98,zL]
          ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
           have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
           have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
           have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
           have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
           have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht;omega
           have w77:-4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
           have w79:-a-y-ρ+2*τ<=(0:ℤ):=by clear*-hh3 zP dv ht;omega
           have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht;omega
           have w95:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           linarith only[w2,w3,w6,w23,w46,w76,w77,w79,w80,w95,zL]
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         ·linarith only[bad,f98,f10,f19,f22,f28,f4,f6,f9,hh0,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge τ 1
           ·linarith only[bad,f98,f10,f20,f22,f30,f4,f6,f9,hh0,hh10,hh9]
           ·linarith only[bad,f98,f10,f20,f22,f28,f4,f9,hh0,hh10,hh3]
        ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
         rcases divided with zP|zP
         ·obtain cut0|cut0:(τ<=(0:ℤ))\/(1:ℤ)<=τ:=by omega
          ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
           have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
           have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
           have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht cut0;omega
           have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0;omega
           have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0;omega
           have w81:-8*a-20*ρ+8*τ+1<=(0:ℤ):=by clear*-f30 zP dv ht cut0;omega
           have w83:-H+1<=(0:ℤ):=by clear*-f28 zP dv ht cut0;omega
           have w96:τ<=(0:ℤ):=by clear*-zP dv ht cut0;omega
           linarith only[w2,w3,w7,w23,w46,w76,w81,w83,w96,zL]
          ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
           have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
           have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
           have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0;omega
           have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0;omega
           have w77:-4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht cut0;omega
           have w79:-a-y-ρ+2*τ<=(0:ℤ):=by clear*-hh3 zP dv ht cut0;omega
           have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0;omega
           have w83:-H+1<=(0:ℤ):=by clear*-f28 zP dv ht cut0;omega
           have w95:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
           have w96:-τ<=(-1:ℤ):=by clear*-zP dv ht cut0;omega
           linarith only[w2,w3,w23,w76,w77,w79,w80,w83,w95,w96,zL]
         ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
          have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
          have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
          have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
          have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht;omega
          have w77:-4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
          have w79:-a-y-ρ+2*τ<=(0:ℤ):=by clear*-hh3 zP dv ht;omega
          have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht;omega
          have w83:-H+1<=(0:ℤ):=by clear*-f28 zP dv ht;omega
          have w94:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          linarith only[w2,w3,w23,w46,w76,w77,w79,w80,w83,w94,zL]
      ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
       rcases divided with zP|zP
       ·obtain cut0|cut0:(((ρ)/2)<=(-1:ℤ))\/(0:ℤ)<=((ρ)/2):=by omega
        ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
         have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0;omega
         have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0;omega
         have w7:-y<=(0:ℤ):=by clear*-yl zP dv ht cut0;omega
         have w9:-8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht cut0;omega
         have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0;omega
         have w40:ρ-2*((ρ)/2)<=(1:ℤ):=by clear*-f12 zP dv ht cut0;omega
         have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0;omega
         have w77:-4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht cut0;omega
         have w81:-τ+1<=(0:ℤ):=by clear*-f30 zP dv ht cut0;omega
         have w93:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
         have w94:((ρ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0;omega
         linarith only[w2,w3,w7,w9,w23,w40,w76,w77,w81,w93,w94,zL]
        ·obtain cut1|cut1:(((τ)/2)<=(0:ℤ))\/(1:ℤ)<=((τ)/2):=by omega
         ·have w39:τ-2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0 cut1;omega
          have w81:-τ+1<=(0:ℤ):=by clear*-f30 zP dv ht cut0 cut1;omega
          have w95:((τ)/2)<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;omega
          linarith only[w39,w81,w95]
         ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
          have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht cut0 cut1;omega
          have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht cut0 cut1;omega
          have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht cut0 cut1;omega
          have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht cut0 cut1;omega
          have w37:-τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht cut0 cut1;omega
          have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht cut0 cut1;omega
          have w77:-4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht cut0 cut1;omega
          have w79:-a-y-ρ+2*τ<=(0:ℤ):=by clear*-hh3 zP dv ht cut0 cut1;omega
          have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht cut0 cut1;omega
          have w93:-(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht cut0 cut1;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
          have w95:-((τ)/2)<=(-1:ℤ):=by clear*-zP dv ht cut0 cut1;omega
          linarith only[w2,w3,w6,w23,w37,w76,w77,w79,w80,w93,w95,zL]
       ·have zL:1445500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+56791*i+224671*m+2167176*((a)/2) < 0:=by clear*-zB;omega
        have w2:-m<=(0:ℤ):=by clear*-mn zP dv ht;omega
        have w3:-i<=(0:ℤ):=by clear*-hn zP dv ht;omega
        have w6:-H<=(0:ℤ):=by clear*-mh zP dv ht;omega
        have w23:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
        have w46:-(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        have w76:-φ<=(0:ℤ):=by clear*-hh0 zP dv ht;omega
        have w77:-4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
        have w79:-a-y-ρ+2*τ<=(0:ℤ):=by clear*-hh3 zP dv ht;omega
        have w80:y<=(0:ℤ):=by clear*-f20 zP dv ht;omega
        have w92:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
        linarith only[w2,w3,w6,w23,w46,w76,w77,w79,w80,w92,zL]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f6,f9,hh0,hh2,hh3]
def whs:Rate:=⟨6371243,3094490,3856928,1083588,56791,194000,224671⟩
theorem xak {j:ℕ} (lev:j=1):
 zj9 ⟨316136,1470912,0,315511,-1472734,5000,1562000⟩ whs 2 5 j:=by
 intro k a H ρ τ y t φ i m s dv pol info
 have cap:=s.kind
 have v:=qgB lev s dv pol info
 have ha:=s.ha
 have rem:a%2 <= 1:=by clear * -;omega
 interval_cases k
 ·norm_num [whz,whs,Rate.pen,Rate.node] at v ⊢
  linarith only [v,rem]
 ·norm_num [whz,whs,Rate.pen,Rate.node] at v ⊢
  linarith only [v,rem]
 ·by_cases ap:(1:ℤ) <= a
  ·norm_num [whz,whs,Rate.pen,Rate.node,ap] at v ⊢
   linarith only [v,rem]
  ·have aa:a=0:=by clear*-ha ap;omega
   norm_num [whz,whs,Rate.pen,Rate.node,aa] at v ⊢
   exact v
 ·norm_num [whz,whs,Rate.pen,Rate.node] at v ⊢
  linarith only [v,rem]
 ·have u:=xfd s dv info lev
  norm_num [whs,Rate.pen,Rate.node,Mix.eval] at u ⊢
  linarith only [u]
theorem zAa {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6371243,3094490,3856928,1083588,56791,194000,224671⟩:Rate).total
  ((⟨316136,1470912,0,315511,-1472734,5000,1562000⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  wcE ⟨6371243,3094490,3856928,1083588,56791,194000,224671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold wcE
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end
section
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn
open J60
inductive wpD (t n₀ n₁ n₃ tau E F r₄:ℤ):Prop
 | one
   (paid:wcE wpv 4001610 1000 t n₀ n₁ n₃ tau E F r₄)
   (flat:wcE wgy 4017610 1000 t n₀ n₁ n₃ tau E F r₄)
 | twoZero
   (paid:wcE wi7 4001610 1000 t n₀ n₁ n₃ tau E F r₄)
   (flat:wcE wgP 4006410 1000 t n₀ n₁ n₃ tau E F r₄)
 | twoFirst
   (paid:wcE whz 4001610 1000 t n₀ n₁ n₃ tau E F r₄)
   (trade:wcE wgL 4001610 1000 t n₀ n₁ n₃ tau E F r₄)
   (flat:wcE wgR 4009610 1000 t n₀ n₁ n₃ tau E F r₄)
   (den:wcE whs 4001610 1000 t n₀ n₁ n₃ tau E F r₄)
 | twoDeep
   (paid:wcE wgS 3999610 500 t n₀ n₁ n₃ tau E F r₄)
   (trade:wcE wgO 3999610 500 t n₀ n₁ n₃ tau E F r₄)
   (tight:wcE wfy 3999610 500 t n₀ n₁ n₃ tau E F r₄)
   (wide:wcE wfT 3999610 500 t n₀ n₁ n₃ tau E F r₄)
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
local notation "Fld" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem qOX {u₀ u₁:I->Fld} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5667430)
 (height:mixed q f.F<=42*q) (cap:∀ i,f.k i<=3)
 (ev38:exceptionalCount f+3*(three f).card<=282504)
 (ones:count f.k 1<=262535)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=527181)
 (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=316745000+1210*count f.k 3)
 (middle38:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=321267000+1145*count f.k 3)
 (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<333107001+1053*count f.k 3)
 (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset I)
 (native:∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap:∀ z∈S,G_val f.WF f.k (Az z)<81301)
 :
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:ℤ:=count f.k 0
 let n₁:ℤ:=count f.k 1
 let n₃:ℤ:=count f.k 3
 let E:ℤ:=exceptionalCount f
 let F:ℤ:=(uhD f).card
 let r₄:ℤ:=(uh6 f).card
 let tau:ℤ:=den.natDegree
 let gapMax:=t+4*n₀+2*n₁-2*n₃-236160
 (noPay:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)->
 (geo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)->
 (wideGeo:4*E+31*n₃+4194354<=17*t+26*n₀+16*n₁+tau)->
 (sites:2*E<=t+tau)->
 (markCount:F<=n₁+E)->
 (fourthCount:r₄<=n₁)->
 (tauLe:tau<=t)->
 (hUncap:F<45000)->
 (legacy:Rate.paid ulU 3997610 t n₀ n₁ n₃ tau E F r₄)->
 (invoice:wpD t n₀ n₁ n₃ tau E F r₄)->
 (hiGap:30000<gapMax)->
 FamilyPayment u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q):=by
 intro t n₀ n₁ n₃ E F r₄ tau gapMax noPay geo wideGeo sites markCount fourthCount tauLe hUncap legacy invoice hiGap
 have hn0:0<=n₀:=Int.natCast_nonneg _
 have hn1:0<=n₁:=Int.natCast_nonneg _
 have hn3:0<=n₃:=Int.natCast_nonneg _
 have hE:0<=E:=Int.natCast_nonneg _
 have hf:0<=F:=Int.natCast_nonneg _
 have hr:0<=r₄:=Int.natCast_nonneg _
 have htau0:0<=tau:=Int.natCast_nonneg _
 have hr_le:r₄<=F:=Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)
 have hfhi:F<=45000:=le_of_lt hUncap
 have ht0:0<=t:=by clear*-wfLo;dsimp only[t];omega
 have hthi:t<=424556:=by clear*-wfHi;dsimp only[t];omega
 have h01:t+2*(n₀+n₁)<=527181:=by clear*-wfLo plane;dsimp only[t,n₀,n₁];omega
 have hSh:1000*t+1278*(2*n₀+n₁)<=316745000+1210*n₃:=by clear*-wfLo sh69;dsimp only[t,n₀,n₁,n₃];omega
 have zZO:1000*t+1317*(n₀+n₁)<=321267000+1145*n₃:=by clear*-wfLo middle38;dsimp only[t,n₀,n₁,n₃];omega
 have hD:1000*t+1360*(n₀+n₁)<=333107000+1053*n₃:=by clear*-wfLo deriv;dsimp only[t,n₀,n₁,n₃];omega
 have ev47:E+3*n₃<=282504:=by
  have eq:(three f).card=count f.k 3:=rfl
  clear*-eq ev38
  dsimp only[E,n₃]
  omega
 by_cases direct:4002410*262144+10000000+1003588*tau+3936928*n₃+283376*E<=
     4000000*t+6291243*n₀+3002490*n₁+113582*F+449342*r₄
 ·have price:4002410*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-
       3936928*n₃+113582*F+449342*r₄-283376*E:=by linarith only[direct]
  have pass:uADf.wc4 f den.natDegree false:=
   uADf.uxc (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    ht0 hthi hn0 hn1 hn3 hE htau0 h01 (by clear*-ev47 hn3;omega)
    tauLe hf hr hr_le zZO ev47 price
  exact uADf.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native gap (uADf.uzX hq f wfLo height cap den red pass)
 have hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*F+449342*r₄<=
     3936928*n₃+283376*E+1003588*tau+0xf44a40967f:=by clear*-direct;omega
 have hLegacy:3936928*n₃+283376*E+1003588*tau+0xf3ff409680<=
     4000000*t+6291243*n₀+3002490*n₁+56791*F+224671*r₄:=by
  simp only[Rate.paid,ulU] at legacy
  linarith only[legacy]
 have realGap (z:Fld) (hz:z∈S):G_val f.WF f.k (Az z)<=gapMax:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.A6430<=(Az z).card:=(by decide:ueX.A6430<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  have split (i:I):
     2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
       (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
   have hi:=cap i
   interval_cases f.k i<;>decide
  have forced:=uADf.upI d
  have one (k:ℕ):((Az z).filter (fun i=>f.k i=k)).card<=count f.k k:=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have third:(Az z).filter (fun i=>f.k i=3)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   exact ⟨And.right,fun hi=>⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
  have charge:=uld.uz9 d cap
  rw[charge]
  simp_rw[split]
  rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
   third,show (three f).card=count f.k 3 from rfl]
  have manyZ:(1476820:ℤ)<=(Az z).card:=by exact_mod_cast many
  have h0:(((Az z).filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
  have h1:(((Az z).filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
  dsimp [gapMax,t,n₀,n₁,n₃]
  linarith only[manyZ,h0,h1]
 have markedGap (z:Fld) (hz:z∈S):
   G_val f.WF f.k (Az z)+2*((uhD f).card:ℤ)-2*((Az z ∩ uhD f).card:ℤ)<=gapMax+2*E:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.A6430<=(Az z).card:=(by decide:ueX.A6430<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  exact zrX d cap many
 have creditAt {width depth limit eMax:ℤ} (hd:0<=depth) (hw:depth<=width)
     (hg:gapMax<=limit) (he:E<=eMax) (z:Fld) (hz:z∈S):
     width*G_val f.WF f.k (Az z)+2*depth*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=
       (width-depth)*limit+depth*(limit+2*eMax):=by
  have ag:=(realGap z hz).trans hg
  have jg:=markedGap z hz
  have joined:G_val f.WF f.k (Az z)+2*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=limit+2*eMax:=by
   linarith only[jg,hg,he]
  exact zbT ag joined hd hw
 by_cases zmt:gapMax<=50000/\E<=8000
 ·have pass:uADfEarlydirectrefund076.wc4 f den.natDegree false:=by
   cases invoice with
   | one paid flat=>
    have hInvoice:3936928*n₃+279000*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wpv] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+271000*E+979588*tau+0xf537c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgy] at flat
     linarith only[flat]
    exact uADfEarlydirectrefund076.whg (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear*-zmt hiGap;dsimp only [gapMax] at *;omega) (by clear*-zmt hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hf hr (by clear*-zmt hUncap;omega) hNoDirect hInvoice hTrade fourthCount
   | twoZero paid _=>
    have hInvoice:3936928*n₃+283376*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wi7] at paid
     linarith only[paid]
    exact uADfEarlydirectrefund076.zfa (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear*-zmt hiGap;dsimp only [gapMax] at *;omega) (by clear*-zmt hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hf hr htau0 (by clear*-zmt hUncap;omega) hNoDirect hInvoice fourthCount
   | twoFirst paid trade _ _=>
    have hInvoice:3936928*n₃+274000*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,whz] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+344000*E+913588*tau+0xf43dc09680<=4000250*t+6291493*n₀+2984740*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wgL] at trade
     linarith only[trade]
    exact uADfEarlydirectrefund076.zfv (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear*-zmt hiGap;dsimp only [gapMax] at *;omega) (by clear*-zmt hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hf hr (by clear*-zmt hUncap;omega) hNoDirect hInvoice hTrade fourthCount
   | twoDeep paid trade _ _=>
    have hInvoice:3936928*n₃+283376*E+1003588*tau+0xf41e809680<=4000125*t+6226368*n₀+3014615*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgS] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+348376*E+933588*tau+0xf41e809680<=4000125*t+6226368*n₀+2964615*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wgO] at trade
     linarith only[trade]
    exact uADfEarlydirectrefund076.wyG (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay markCount (by clear*-zmt hiGap;dsimp only [gapMax] at *;omega) (by clear*-zmt hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hf hr (by clear*-zmt hUncap;omega) hInvoice hTrade fourthCount
  have credit (z:Fld) (hz:z∈S):(3172:ℤ)*G_val f.WF f.k (Az z)+2*130*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=160680000:=
   creditAt (width:=3172) (depth:=130) (limit:=50000) (eMax:=8000) (by decide) (by decide) (by clear*-zmt;omega) (by clear*-zmt;omega) z hz
  exact uADfEarlydirectrefund076.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native credit (uADfEarlydirectrefund076.uzX hq f wfLo height cap den red pass)
 by_cases zWJ:gapMax<=50000/\45000<=E
 ·have pass:uADfEarlydirectrefund376.wc4 f den.natDegree false:=by
   cases invoice with
   | one paid flat=>
    have hInvoice:3936928*n₃+279000*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wpv] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+271000*E+979588*tau+0xf537c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgy] at flat
     linarith only[flat]
    exact uADfEarlydirectrefund376.whg (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay sites geo hn0 hn1 hf hr (by clear*-zWJ hUncap;omega) hNoDirect hInvoice hTrade fourthCount
   | twoZero paid _=>
    have hInvoice:3936928*n₃+283376*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wi7] at paid
     linarith only[paid]
    exact uADfEarlydirectrefund376.zfa (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le noPay geo (by clear*-zWJ hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hf (by clear*-zWJ hUncap;omega) hNoDirect hInvoice fourthCount
   | twoFirst paid trade _ _=>
    have hInvoice:3936928*n₃+274000*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,whz] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+344000*E+913588*tau+0xf43dc09680<=4000250*t+6291493*n₀+2984740*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wgL] at trade
     linarith only[trade]
    exact uADfEarlydirectrefund376.zfv (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le noPay geo hn0 hn1 hn3 (by clear*-zWJ hUncap;omega) hNoDirect hInvoice hTrade fourthCount
   | twoDeep paid trade _ _=>
    have hInvoice:3936928*n₃+283376*E+1003588*tau+0xf41e809680<=4000125*t+6226368*n₀+3014615*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgS] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+348376*E+933588*tau+0xf41e809680<=4000125*t+6226368*n₀+2964615*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wgO] at trade
     linarith only[trade]
    exact uADfEarlydirectrefund376.wyG (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay geo hn0 hn1 hn3 hf (by clear*-zWJ hUncap;omega) hNoDirect hInvoice hTrade fourthCount
  have credit (z:Fld) (hz:z∈S):(3104:ℤ)*G_val f.WF f.k (Az z)+2*83*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=162670000:=
   by have ag:=(realGap z hz).trans (show gapMax<=50000 by clear*-zWJ;omega)
      have hm:((uhD f).card:ℤ)-(Az z∩uhD f).card<=45000:=
       (sub_le_self _ (Int.natCast_nonneg _)).trans hfhi
      linarith only[ag,hm]
  exact uADfEarlydirectrefund376.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native credit (uADfEarlydirectrefund376.uzX hq f wfLo height cap den red pass)
 by_cases zwB:gapMax<=50000/\8000<=E/\E<=45000
 ·have pass:uADfEarlynewdirectrefund076.wc4 f den.natDegree false:=by
   cases invoice with
   | one paid flat=>
    have hInvoice:3936928*n₃+279000*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wpv] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+271000*E+979588*tau+0xf537c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgy] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund076.whg (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay geo (by clear*-zwB hiGap;dsimp only [gapMax] at *;omega) (by clear*-zwB hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hf hr (by clear*-zwB hUncap;omega) hNoDirect hInvoice hTrade fourthCount
   | twoZero paid flat=>
    have hInvoice:3936928*n₃+283376*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wi7] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+280376*E+989188*tau+0xf488c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgP] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund076.wkJ (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le noPay geo (by clear*-zwB hiGap;dsimp only [gapMax] at *;omega) (by clear*-zwB hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 (by clear*-zwB hUncap;omega) hNoDirect hInvoice hTrade fourthCount
   | twoFirst paid trade flat den=>
    have hThird:3936928*n₃+271000*E+979588*tau+0xf4bac09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgR] at flat
     linarith only[flat]
    have hFourth:3856928*n₃+194000*E+1083588*tau+0xf43dc09680<=4000250*t+6371493*n₀+3094740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,whs] at den
     linarith only[den]
    exact uADfEarlynewdirectrefund076.wnr (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le geo (by clear*-zwB hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hf hr (by clear*-zwB hUncap;omega) hNoDirect hThird hFourth
   | twoDeep paid trade tight wide=>
    have hThird:3936928*n₃+383376*E+954588*tau+0xf41e809680<=4000125*t+6226368*n₀+2925615*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wfy] at tight
     linarith only[tight]
    have hFourth:3936928*n₃+158376*E+1173588*tau+0xf41e809680<=4000125*t+6226368*n₀+3144615*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wfT] at wide
     linarith only[wide]
    exact uADfEarlynewdirectrefund076.wni (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le geo hn0 hn3 hf hr (by clear*-zwB hUncap;omega) hNoDirect hThird hFourth
  have credit (z:Fld) (hz:z∈S):(3044:ℤ)*G_val f.WF f.k (Az z)+2*79*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=159310000:=
   creditAt (width:=3044) (depth:=79) (limit:=50000) (eMax:=45000) (by decide) (by decide) (by clear*-zwB;omega) (by clear*-zwB;omega) z hz
  exact uADfEarlynewdirectrefund076.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native credit (uADfEarlynewdirectrefund076.uzX hq f wfLo height cap den red pass)
 by_cases cell3:50000<=gapMax/\gapMax<=65000/\E<=45000
 ·have pass:uADfEarlynewdirectrefund176.wc4 f den.natDegree false:=by
   cases invoice with
   | one paid flat=>
    have hTrade:3936928*n₃+271000*E+979588*tau+0xf537c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgy] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund176.whg (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear*-cell3 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hf hr (by clear*-cell3 hUncap;omega) hNoDirect hTrade fourthCount
   | twoZero paid flat=>
    have hInvoice:3936928*n₃+283376*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wi7] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+280376*E+989188*tau+0xf488c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgP] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund176.wkJ (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear*-cell3 hiGap;dsimp only [gapMax] at *;omega) (by clear*-cell3 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hf hr (by clear*-cell3 hUncap;omega) hNoDirect hInvoice hTrade fourthCount
   | twoFirst paid trade flat den=>
    have hThird:3936928*n₃+271000*E+979588*tau+0xf4bac09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgR] at flat
     linarith only[flat]
    have hFourth:3856928*n₃+194000*E+1083588*tau+0xf43dc09680<=4000250*t+6371493*n₀+3094740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,whs] at den
     linarith only[den]
    exact uADfEarlynewdirectrefund176.wnr (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay geo (by clear*-cell3 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hf hr (by clear*-cell3 hUncap;omega) hNoDirect hThird hFourth
   | twoDeep paid trade tight wide=>
    have hThird:3936928*n₃+383376*E+954588*tau+0xf41e809680<=4000125*t+6226368*n₀+2925615*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wfy] at tight
     linarith only[tight]
    have hFourth:3936928*n₃+158376*E+1173588*tau+0xf41e809680<=4000125*t+6226368*n₀+3144615*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wfT] at wide
     linarith only[wide]
    exact uADfEarlynewdirectrefund176.wni (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     geo (by clear*-cell3 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hf hr hNoDirect hThird hFourth
  have credit (z:Fld) (hz:z∈S):(2872:ℤ)*G_val f.WF f.k (Az z)+2*91*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=194870000:=
   creditAt (width:=2872) (depth:=91) (limit:=65000) (eMax:=45000) (by decide) (by decide) (by clear*-cell3;omega) (by clear*-cell3;omega) z hz
  exact uADfEarlynewdirectrefund176.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native credit (uADfEarlynewdirectrefund176.uzX hq f wfLo height cap den red pass)
 by_cases cell4:65000<=gapMax/\gapMax<=81300/\E<=45000
 ·have pass:uADfEarlynewdirectrefund276.wc4 f den.natDegree false:=by
   cases invoice with
   | one paid flat=>
    have hTrade:3936928*n₃+271000*E+979588*tau+0xf537c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgy] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund276.whg (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear*-cell4 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hf hr hNoDirect hTrade
   | twoZero paid flat=>
    have hInvoice:3936928*n₃+283376*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wi7] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+280376*E+989188*tau+0xf488c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgP] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund276.wkJ (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le noPay (by clear*-cell4 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hf (by clear*-cell4 hUncap;omega) hNoDirect hInvoice hTrade
   | twoFirst paid trade flat den=>
    have hThird:3936928*n₃+271000*E+979588*tau+0xf4bac09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgR] at flat
     linarith only[flat]
    have hFourth:3856928*n₃+194000*E+1083588*tau+0xf43dc09680<=4000250*t+6371493*n₀+3094740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,whs] at den
     linarith only[den]
    exact uADfEarlynewdirectrefund276.wnr (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le noPay (by clear*-cell4 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hf hr (by clear*-cell4 hUncap;omega) hNoDirect hThird hFourth
   | twoDeep paid trade tight wide=>
    have hThird:3936928*n₃+383376*E+954588*tau+0xf41e809680<=4000125*t+6226368*n₀+2925615*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wfy] at tight
     linarith only[tight]
    have hFourth:3936928*n₃+158376*E+1173588*tau+0xf41e809680<=4000125*t+6226368*n₀+3144615*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wfT] at wide
     linarith only[wide]
    exact uADfEarlynewdirectrefund276.wni (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le (by clear*-cell4 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hf hr hNoDirect hThird hFourth
  have credit (z:Fld) (hz:z∈S):(2808:ℤ)*G_val f.WF f.k (Az z)+2*74*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=234950400:=
   creditAt (width:=2808) (depth:=74) (limit:=81300) (eMax:=45000) (by decide) (by decide) (by clear*-cell4;omega) (by clear*-cell4;omega) z hz
  exact uADfEarlynewdirectrefund276.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native credit (uADfEarlynewdirectrefund276.uzX hq f wfLo height cap den red pass)
 by_cases cell5:50000<=gapMax/\gapMax<=81300/\45000<=E
 ·have pass:uADfEarlynewdirectrefund376.wc4 f den.natDegree false:=by
   cases invoice with
   | one paid flat=>
    have hTrade:3936928*n₃+271000*E+979588*tau+0xf537c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgy] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund376.whg (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear*-cell5 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hf hr (by clear*-cell5 hUncap;omega) hNoDirect hTrade fourthCount
   | twoZero paid flat=>
    have hInvoice:3936928*n₃+283376*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wi7] at paid
     linarith only[paid]
    have hTrade:3936928*n₃+280376*E+989188*tau+0xf488c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgP] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund376.wkJ (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le noPay sites (by clear*-cell5 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hr (by clear*-cell5 hUncap;omega) hNoDirect hInvoice hTrade fourthCount
   | twoFirst paid trade flat den=>
    have hTrade:3936928*n₃+344000*E+913588*tau+0xf43dc09680<=4000250*t+6291493*n₀+2984740*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wgL] at trade
     linarith only[trade]
    have hThird:3936928*n₃+271000*E+979588*tau+0xf4bac09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgR] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund376.wnr (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear*-cell5 hiGap;dsimp only [gapMax] at *;omega) hn0 hn1 hn3 hf hr (by clear*-cell5 hUncap;omega) hLegacy hNoDirect hTrade hThird fourthCount
   | twoDeep paid trade tight wide=>
    have hThird:3936928*n₃+383376*E+954588*tau+0xf41e809680<=4000125*t+6226368*n₀+2925615*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wfy] at tight
     linarith only[tight]
    have hFourth:3936928*n₃+158376*E+1173588*tau+0xf41e809680<=4000125*t+6226368*n₀+3144615*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wfT] at wide
     linarith only[wide]
    exact uADfEarlynewdirectrefund376.wni (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     (by clear*-cell5 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hf hr (by clear*-cell5 hUncap;omega) hNoDirect hThird hFourth
  have credit (z:Fld) (hz:z∈S):(2948:ℤ)*G_val f.WF f.k (Az z)+2*27*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=242102400:=
   by have ag:=(realGap z hz).trans (show gapMax<=81300 by clear*-cell5;omega)
      have hm:((uhD f).card:ℤ)-(Az z∩uhD f).card<=45000:=
       (sub_le_self _ (Int.natCast_nonneg _)).trans hfhi
      linarith only[ag,hm]
  exact uADfEarlynewdirectrefund376.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native credit (uADfEarlynewdirectrefund376.uzX hq f wfLo height cap den red pass)
 by_cases cell6:81300<=gapMax
 ·have pass:uADfEarlynewdirecthigh476.wc4 f den.natDegree false:=by
   cases invoice with
   | one paid flat=>
    have hTrade:3936928*n₃+271000*E+979588*tau+0xf537c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgy] at flat
     linarith only[flat]
    exact uADfEarlynewdirecthigh476.whg (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear*-cell6 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hf hr hNoDirect hTrade
   | twoZero paid flat=>
    have hTrade:3936928*n₃+280376*E+989188*tau+0xf488c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgP] at flat
     linarith only[flat]
    exact uADfEarlynewdirecthigh476.wkJ (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     noPay (by clear*-cell6 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hf hr hNoDirect hTrade
   | twoFirst paid trade flat den=>
    have hTrade:3936928*n₃+344000*E+913588*tau+0xf43dc09680<=4000250*t+6291493*n₀+2984740*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wgL] at trade
     linarith only[trade]
    have hThird:3936928*n₃+271000*E+979588*tau+0xf4bac09680<=4000250*t+6291493*n₀+3014740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wgR] at flat
     linarith only[flat]
    have hFourth:3856928*n₃+194000*E+1083588*tau+0xf43dc09680<=4000250*t+6371493*n₀+3094740*n₁+56791*F+224671*r₄:=by
     simp only[wcE,whs] at den
     linarith only[den]
    exact uADfEarlynewdirecthigh476.wnr (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     hr_le noPay (by clear*-cell6 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hf hr hNoDirect hTrade hThird hFourth
   | twoDeep paid trade tight wide=>
    have hThird:3936928*n₃+383376*E+954588*tau+0xf41e809680<=4000125*t+6226368*n₀+2925615*n₁+76791*F+244671*r₄:=by
     simp only[wcE,wfy] at tight
     linarith only[tight]
    have hFourth:3936928*n₃+158376*E+1173588*tau+0xf41e809680<=4000125*t+6226368*n₀+3144615*n₁+56791*F+224671*r₄:=by
     simp only[wcE,wfT] at wide
     linarith only[wide]
    exact uADfEarlynewdirecthigh476.wni (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
     (by clear*-cell6 hiGap;dsimp only [gapMax] at *;omega) hn0 hn3 hE hf hr hNoDirect hThird hFourth
  exact uADfEarlynewdirecthigh476.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native gap (uADfEarlynewdirecthigh476.uzX hq f wfLo height cap den red pass)
 exfalso
 clear*-hiGap zmt zWJ zwB cell3 cell4 cell5 cell6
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
local notation "Fld" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure Fld
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r} {g:Fld}
section
open ucb ucg udD udj ucZ ucV ucK ucu
local notation "K" =>BinaryIRSProfile.Field
inductive wt7 (order:ℕ) (W n0 n1 v den E i m:ℤ):Prop
 | one (ord:order=0) (paid:wcE wpv 4001610 1000 W n0 n1 v den E i m) (boosted:wcE wgy 4017610 1000 W n0 n1 v den E i m)
 | twoZero (ord:order=1) (paid:wcE wi7 4001610 1000 W n0 n1 v den E i m) (flat:wcE wgP 4006410 1000 W n0 n1 v den E i m)
 | twoFirst (ord:order=1) (paid:wcE whz 4001610 1000 W n0 n1 v den E i m) (trade:wcE wgL 4001610 1000 W n0 n1 v den E i m) (flat:wcE wgR 4009610 1000 W n0 n1 v den E i m) (denup:wcE whs 4001610 1000 W n0 n1 v den E i m)
 | twoDeep (ord:order=1) (paid:wcE wgS 3999610 500 W n0 n1 v den E i m) (trade:wcE wgO 3999610 500 W n0 n1 v den E i m) (tight:wcE wfy 3999610 500 W n0 n1 v den E i m) (wide:wcE wfT 3999610 500 W n0 n1 v den E i m)
theorem qnP (F:wdt data) (G:wfO D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (early:F.j<=1):
 wt7 F.j (wfE D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨g,c,_⟩:=data.rootK_form
 obtain ⟨T⟩:=tower (alpha data) (temp data g)
 obtain ⟨A,R,H,Y₀,S₀,U,C,B,bnd,uc,_,invoice⟩:=zq0 F T c G M p0 m21
 have lev:level F T=5:=by simp only[level,ite_eq_right (by omega:¬2<=F.j)]
 by_cases one:F.j=0
 ·have ord:(F.order:ℤ)=1:=by rw[wdt.order,one];rfl
  apply wt7.one one
  ·apply zN0 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact Vnz trivial s dv pol.1 info
  ·apply ztL bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact qu2 trivial s dv pol.1 info
 have two:F.j=1:=by omega
 have ord:(F.order:ℤ)=2:=by rw[wdt.order,two];rfl
 rcases (show T.j=0\/T.j=1\/2<=T.j by omega) with z|o|large
 ·apply wt7.twoZero two
  ·apply zQ3 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact VAS z s dv pol.1 info
  ·apply zxm bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact qFt z s dv pol.1 info
 ·apply wt7.twoFirst two
  ·apply zON bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact qgB o s dv pol.1 info
  ·apply zr8 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact qup o s dv pol.1 info
  ·apply zxk bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact qPy o s dv pol.1 info
  ·apply zAa bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact xak o s dv pol.1 info
 ·apply wt7.twoDeep two
  ·apply zRX bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact zKo large s dv pol.1 info
  ·apply zr5 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact qxQ large s dv pol.1 info
  ·apply zsj bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact qrS large s dv pol.1 info
  ·apply zwX bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv pol info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact qPS large s dv pol.1 info
theorem uCha (F:wdt data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:wfO D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (five:F.j=5) (three:level F D₁=3):
 Rate.paid uka 4105250 (wfE D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=jd1 data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 have bnd:Bounds (wfE D) (D.gj 2).natDegree (spatialDegree data.R)
  (∑ x∈s,whf D x) (∑ x∈s,wdW data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,max 0 (wdK data x-(F.order:ℤ))) (∑ x∈s,amount F D₁ x):=
  ⟨VR0 data G M.cap,(Vqy data G p0 m21).1,hsy,he,uAtE F,
   Int.natCast_nonneg _,qBz F D₁ c G.qNonzero,Xen data G⟩
 have levelEq:(F.order:ℤ)=32:=by rw[wdt.order,five];rfl
 let b:=zRx
 let w:=uka
 let cost (x:L):ℤ:=b.eval (8*wdk D x+20*wkv data x-8*wdK data x)
   (whf D x) (wdk D x) (wdW data x) (wdK data x)
   (max 0 (wdK data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(wdk D (uh4 i)%2)+w.pen (D.k i) (wdk D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i)+1578291*wdW data (uh4 i):=
  FLV (atNode F D₁ c G M i) (M.cap i) levelEq (F.u45 _) three (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=jRS data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[Fcj,VvV,jhf,FfN D G.middle]
   exact h)
 have hext (x:L) (hx:x∈ext):w.den*(wdk D x%2)<=cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,raw72⟩:=uAim data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:wmi (wdk D x) (whf D x) (wkv data x) (wdK data x):=by
   rw[FX2 D G.middle x hout]
   exact raw72
  exact uCdT (outside F D₁ c G x hout) levelEq (F.u45 x) three pole
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum_mark,sum_mark]
 have hyMark:(∑ i:I,1578291*wdW data (uh4 i))=
   1578291*∑ i:I,wdW data (uh4 i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(wdk D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+
     1578291*(∑ i:I,wdW data (uh4 i)):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,zLW,zxL D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 have sr:=wzT F
 rw[show F.order=32 from by unfold wdt.order;rw[five];rfl] at sr
 have srcGap:8*(data.e.natDegree:ℤ)+128<=data.source.natDegree:=by exact_mod_cast sr
 exact Vv7 bnd (uCRS F five) srcGap all
end
section
section
def other (D:ubN):Prop:=
 284085*1000000<=1000000*wfE D+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)
private theorem uBO2 (F:wdt data) (h:6<=F.j):(64:ℤ)∣(F.order:ℤ):=by
 have hh:64∣F.order:=by unfold wdt.order;exact pow_dvd_pow 2 h
 exact_mod_cast hh
theorem choose (F:wdt data) (G:wfO D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (no:¬other D):
 VpB (wfE D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card/\
 ((F.j<=2/\((Rate.paid ulU 3997610
   (wfE D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card/\
    (F.j=2-> zIX (wfE D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card)/\
    (F.j<=1-> wt7 F.j (wfE D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card))\/
   wzl
   (wfE D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card))\/
 (¬F.j<=2/\(Rate.paid tall 4086600
   (wfE D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card\/
   Rate.paid uka 4105250
   (wfE D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card))):=by
 obtain ⟨g,c,_⟩:=data.rootK_form
 obtain ⟨T⟩:=tower (alpha data) (temp data g)
 let A₁:ℤ:=(D.gj 2).natDegree
 obtain ⟨R₁,H₁,Y₁,s₁,U₁,C₁,B₁,b₁,sourceGap,strong⟩:=uBTL F T c G M p0 m21
 have invoice₁:∀ (p:Mix) (r:Rate),uik p r F.order (level F T)->
    r.total (p.eval (8*A₁+20*R₁-8*(262144+U₁)) H₁ A₁ Y₁ (262144+U₁) C₁ B₁) D.n0 D.n1 D.n3
     (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=
   fun p r h=>strong p r (fun x dv _ _ _=>h x dv)
 refine ⟨qjA b₁ (wqh data G p0 m21) strong,?_⟩
 by_cases sm:F.j<=1
 ·left
  have h:(F.order:ℤ)=1\/(F.order:ℤ)=2:=by
   unfold wdt.order
   interval_cases F.j<;>decide
  refine ⟨by omega,?_⟩
  left
  refine ⟨?_,(fun h=>by omega),qnP F G M p0 m21⟩
  exact uChU b₁ (fun p r g=>strong p r (fun x dv pole i _=>g x dv pole.1 i)) h (by simp only[level,ite_eq_right (by omega:¬2<=F.j)])
 have cap:level F T<=4:=by rw[level,ite_eq_left (by omega:2<=F.j)];exact T.cap
 by_cases four:F.j=2
 ·left
  have h:(F.order:ℤ)=4:=by rw[wdt.order,four];rfl
  refine ⟨by omega,?_⟩
  have invoice9:∀ (p:Mix) (r:Rate),zHW p r F.order (level F T)->
    r.total (p.eval (8*A₁+20*R₁-8*(262144+U₁)) H₁ A₁ Y₁ (262144+U₁) C₁ B₁) D.n0 D.n1 D.n3
     (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=
    fun p r h=>strong p r (fun x dv _ early _=>h x dv (by simpa [level,four] using early))
  by_cases active:level F T<=2
  ·right
   rcases b₁.alt with h0|h1
   ·by_cases ll:level F T=0
    ·exact pay9a b₁ invoice9 h ll h0
    exact pay9b b₁ invoice9 h (by omega) h0
   by_cases ll:level F T=0
   ·exact pay10 b₁ invoice9 h ll h1
   exact FRd b₁ invoice9 h (by omega) h1
  left
  refine ⟨?_,(fun _=>qwR F T c G M p0 m21 h (by omega)),(fun h=>by omega)⟩
  rcases b₁.alt with h0|h1
  ·exact pay0 b₁ invoice₁ h (by omega) h0
  exact pay1 b₁ invoice₁ h (by omega) h1
 have notSmall:¬F.j<=2:=by omega
 right
 refine ⟨notSmall,?_⟩
 obtain ⟨A,R,H,Y₀,s,U,C₀,B,b,invoice⟩:=aggregate F T c G M p0 m21
 have div8:(8:ℤ)∣(F.order:ℤ):=by
  have dd:8∣F.order:=by unfold wdt.order;exact pow_dvd_pow 2 (by omega:3<=F.j)
  exact_mod_cast dd
 by_cases z:level F T=0
 ·left;exact uCiF b invoice div8 z
 by_cases one:level F T=1
 ·left;exact uCiG b invoice div8 one
 by_cases two:level F T=2
 ·left;exact uCiH b invoice (if j3:F.j=3 then Or.inl (by rw[wdt.order,j3];rfl) else Or.inr (by have dd:16∣F.order:=(by unfold wdt.order;exact pow_dvd_pow 2 (by omega:4<=F.j));exact_mod_cast dd)) two
 by_cases eight:F.j=3
 ·have h:(F.order:ℤ)=8:=by rw[wdt.order,eight];rfl
  left;exact uChr b invoice h (by omega)
 by_cases lev:F.j=4
 ·have h:(F.order:ℤ)=16:=by rw[wdt.order,lev];rfl
  left;exact uChp b invoice h (by omega)
 by_cases u:level F T=3
 ·by_cases five:F.j=5
  ·right;exact uCha F T c G M p0 m21 five u
  right;exact uCiI b₁ (fun p r h=>strong p r (fun x dv pole _ _=>h x dv pole)) (uBO2 F (by omega)) u
 have fourL:level F T=4:=by omega
 by_cases five:F.j=5
 ·have h:(F.order:ℤ)=32:=by rw[wdt.order,five];rfl
  right;exact uChq b₁ (fun p r h=>strong p r (fun x dv pole _ _=>h x dv pole)) h fourL
 have div64:=uBO2 F (by omega)
 have hp:(0:ℤ)<F.order:=by unfold wdt.order;positivity
 have h5:¬(5:ℤ)∣(F.order:ℤ):=by
  unfold wdt.order
  intro h
  have hn:5∣2^F.j:=Int.ofNat_dvd.mp h
  have bad:=Nat.Prime.dvd_of_dvd_pow (by decide:Nat.Prime 5) hn
  omega
 right
 have lower:(256:ℤ)<=4*(F.order:ℤ):=by
  have hd:64∣F.order:=Int.ofNat_dvd.mp div64
  have hp':0<F.order:=by exact_mod_cast hp
  obtain ⟨q,hq⟩:=hd
  exact_mod_cast (show 256<=4*F.order by omega)
 exact ztV b₁ (by omega)
  (fun p r h=>strong p r (fun x dv pole _ g=>h x dv pole g)) div64 hp h5 fourL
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
local notation "Fld" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
private theorem uDGv {u₀ u₁:I->Fld} {q:ℕ}
  (f:Model u₀ u₁ q) (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
  (den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by
 have part:=ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
 have w:=part.2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 omega
private theorem uAhy {D:ubN} {p Q r:Fld[X]}
  (G:wfO D p Q r) (T:Finset I) (wf:D.W_F<=5634299+T.card)
  (ht:∀ i∈T,1<=Q.rootMultiplicity (BinaryIRSProfile.domain i))
  (J:Finset I) (sep:Disjoint J T) (b:ℕ)
  (many:∀ i∈J,b<=Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card*b<=1440000:=by
 have limits:=uj9 Q ((J∪T).map BinaryIRSProfile.domain)
 rw[Finset.sum_map,Finset.sum_union sep] at limits
 have low:=Finset.sum_le_sum (s:=J) (fun i hi=>many i hi)
 have high:=Finset.sum_le_sum (s:=T) (fun i hi=>ht i hi)
 rw[Finset.sum_const,nsmul_eq_mul] at low high
 have points:=le_trans (Nat.add_le_add low high) limits
 simp only[Nat.cast_id,mul_one] at points
 have qdeg:2*Q.natDegree<=(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw[<- natDegree_pow,G.qSquare]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.uh3 2
 have f1:=D.uh3 1
 change (D.gj 2).natDegree<= D.W_F+1-5242875 at f2
 change (D.gj 1).natDegree<= D.W_F+1-3145725 at f1
 omega
private def uAW0:J60.Rate:=⟨8990289,4494195,4447079,441041,242886,0,719648⟩
private def uBFx:J60.Rate:=⟨6291243,3002490,3936928,1003588,113582,283376,449342⟩
private theorem uDIU {w n₀ n₁ n₃ tau E f r:ℤ}
 (hn:0<=n₀) (hm:0<=n₁) (cap:n₃<=94168) (he:0<=E) (hf:0<=f) (hr:0<=r)
 (paid:J60.Rate.paid J60.tall 4086600 w n₀ n₁ n₃ tau E f r\/
       J60.Rate.paid J60.uka 4105250 w n₀ n₁ n₃ tau E f r):
 (tau<=261140/\J60.Rate.paid J60.tall 4086600 w n₀ n₁ n₃ tau E f r)\/
 J60.Rate.paid J60.uka 4105250 w n₀ n₁ n₃ tau E f r:=by
 rcases paid with h|h
 ·by_cases small:tau<=261140
  ·exact Or.inl ⟨small,h⟩
  right
  simp only[J60.Rate.paid,J60.tall,J60.uka] at h ⊢
  omega
 ·exact Or.inr h
theorem zjl {u₀ u₁:I->Fld} {q:ℕ} (f:Model u₀ u₁ q)
  {J J₄:Finset I} (sub:J⊆umK f) (sub₄:J₄⊆utI f) (small:(uhD f).card<45000):
  J.card<=(uhD f).card/\J₄.card<=(uh6 f).card:=by
  have eq:(uhD f).card=(umK f).card:=by
    rw[u2x] at small ⊢
    omega
  have subT:utI f⊆umK f:=fun i hi=>
    Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
  have xkO:(utI f).card<=45000:=(Finset.card_le_card subT).trans
    (eq ▸ Nat.le_of_lt small)
  have c:=uDit (f:=f)
  rw[min_eq_right xkO] at c
  exact ⟨(Finset.card_le_card sub).trans eq.ge,(Finset.card_le_card sub₄).trans c⟩
theorem zYV {u₀ u₁:I->Fld} {q:ℕ} {f:Model u₀ u₁ q}
  {x:Fld} {P:Fld[X]} {Az:Finset I} (d:NativeAt f x P Az):
  (uhD f).card<=count f.k 1+exceptionalCount f:=by
  have side₂:(udc f).card<=ucu.nativeExceptional d.D:=by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hk,he,_⟩:=ukj.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      d.orders.symm ▸ hk,(d.slopeFibre i).mpr he⟩
  have side₁:(wel f).card<=count f.k 1:=by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp hi).1⟩
  have joined:(umK f).card<=(udc f).card+(wel f).card:=
    Finset.card_union_le _ _
  rw[<-ucu.uss d] at side₂
  have sub:=Finset.card_le_card (u2y (f:=f))
  omega
theorem ztT {u₀ u₁:I->Fld} {q:ℕ} (f:Model u₀ u₁ q):
  (uh6 f).card<=count f.k 1:=by
  apply Finset.card_le_card
  intro i hi
  have ho:i∈wel f:=(Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp ho).1⟩
set_option maxHeartbeats 6500000 in
theorem uBVA {u₀ u₁:I->Fld} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (wfHi:f.WF<=5667430) (height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=316745000+1210*count f.k 3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=527181)
  (middle38:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=321267000+1145*count f.k 3)
  (ev38:exceptionalCount f+3*(three f).card<=282504)
  (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<333107001+1053*count f.k 3)
  (h01:count f.k 0+count f.k 1<=262535)
  (hEn3:exceptionalCount f+(three f).card<=282504)
  (hn3:(three f).card<=94168)
  (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  {z:Fld} (d:NativeAt f z (P z) (Az z))
  (s:ubh d.D) (p0:s.P0=0) (m21:s.M21≠0)
  {p Q r:Fld[X]} (data:NativeFlatBetaData s p Q r) (G:wfO d.D p Q r)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬J60.other d.D):
  FamilyPayment u₀ u₁ q S P Az
   (0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q):=by
 have capD: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ cap i
 have sc:=ueQ d cap
 have hwt:wfE d.D=(f.WF:ℤ)-5242874:=by
  unfold wfE;rw[d.weight]
 have hn0_eq:(d.D.n0:ℤ)=(count f.k 0:ℤ):=by exact_mod_cast sc.1
 have hn1_eq:(d.D.n1:ℤ)=(count f.k 1:ℤ):=by exact_mod_cast sc.2.1
 have hn3_eq:(d.D.n3:ℤ)=(count f.k 3:ℤ):=by exact_mod_cast sc.2.2.2
 have htau_le:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=uDGv f den red
 have hthree_eq:(three f).card=count f.k 3:=rfl
 obtain ⟨F⟩:=uCaf data
 let threshold:=if F.j<=2 then 16 else 32
 let chosen (U:Finset I):Finset I:=U.filter (fun i=>threshold<=Q.rootMultiplicity (BinaryIRSProfile.domain i))
 let J:=chosen (umK f)
 let J₄:=chosen (utI f)
 have threeQ (i:I) (hi:i∈three f):1<=Q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have k:d.D.k i=3:=by rw[d.orders];exact (Finset.mem_filter.mp hi).2
  obtain ⟨_,_,_,_,row,high,_,_⟩:=jRS data i ((capD i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  have y:=row.source_order
  have h:=high k
  have w:=row.wronskian_order
  clear*-y h w;split_ifs at y<;>omega
 have w:d.D.W_F<=5634299+(three f).card:=by
  rw[d.weight,hthree_eq]
  have u:=hn3;rw[hthree_eq] at u;clear*-deriv u;omega
 have budget (U:Finset I) (subU:U⊆umK f):
   (chosen U).card<=(if F.j<=2 then 2 else 1)*min 45000 U.card:=by
  have sub:(chosen U).card<=U.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have sep:Disjoint (chosen U) (three f):=by
   refine Finset.disjoint_left.mpr ?_
   intro i hi ht
   have k:f.k i=3:=(Finset.mem_filter.mp ht).2
   rcases Finset.mem_union.mp (subU (Finset.mem_filter.mp hi).1) with a|a
   ·exact (by decide:(2:ℕ)≠3) ((ukj.mp a).1.symm.trans k)
   exact (by decide:(1:ℕ)≠3) ((uir.mp a).1.symm.trans k)
  have few:=uAhy G (three f) w threeQ (chosen U) sep threshold (fun i h=>(Finset.mem_filter.mp h).2)
  unfold threshold at few
  clear*-few sub;split_ifs at *<;>omega
 have b1:J.card<=(if F.j<=2 then 2 else 1)*(uhD f).card:=by
  rw[u2x];exact budget _ (Finset.Subset.refl _)
 have b2:J₄.card<=(if F.j<=2 then 2 else 1)*(uh6 f).card:=
  (budget (utI f) (fun _ h=>Finset.mem_union_right _ (Finset.mem_filter.mp h).1)).trans
   (Nat.mul_le_mul_left _ uDit)
 have M:J60.Marks F J J₄:=by
  refine ⟨capD,d.primitiveFibre,?_,?_⟩
  ·intro i k b t
   refine Finset.mem_filter.mpr ⟨?_,t⟩
   rcases k with ⟨k,a⟩|⟨k,a⟩
   ·exact Finset.mem_union_right _ (uAzw d i k G.middle a (by clear*-b;omega))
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
    clear*-raw b1 b2 sm
    simp only[J60.Rate.paid,uBFx,J60.ulU,ite_eq_left sm] at raw b1 b2 ⊢
    omega
   by_cases hG:((f.WF:ℤ)-5242874)+4*count f.k 0+2*count f.k 1-2*count f.k 3<=266160
   ·have noPay:1000000*((f.WF:ℤ)-5242874)+2284487*count f.k 0+1142110*count f.k 1-
       1125920*count f.k 3-108072*den.natDegree<=284084999999:=by
      unfold J60.other at no
      rw[hwt,hn0_eq,hn1_eq,hn3_eq,stable] at no
      clear*-no
      omega
    have hszN:(uhD f).card<=45000:=by rw[u2x];exact min_le_left _ _
    have hsz:((uhD f).card:ℤ)<=45000:=by exact_mod_cast hszN
    have pay:uADfLow76.wc4 f den.natDegree false:=
     uADfLow76.xg7 q hq (by clear*-wfLo;omega) (by clear*-wfHi;omega)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega)
      (by rw[<-hthree_eq];exact_mod_cast ev38) htau_le
      (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz
      (by clear*-wfLo middle38;omega) noPay hG common
    have gap' (y:Fld) (hy:y∈S):G_val f.WF f.k (Az y)<30001:=by
      obtain ⟨e⟩:=native y hy
      have many:ueX.A6430<=(Az y).card:=(by decide:ueX.A6430<=ubx.A).trans (e.fitSet ▸ e.D.hAz_card)
      have cut:=J60.xuC e cap many
      clear*-cut hG
      omega
    exact uADfLow76.uzB hq f wfLo wfHi height den red cap ev38 (by clear*-h01;omega)
      S P Az native gap' (uADfLow76.uzX hq f wfLo height cap den red pay)
   have hsites:2*(exceptionalCount f:ℤ)<=(f.WF:ℤ)-5242874+den.natDegree:=by
    have site:=J60.wqh data G p0 m21
    rw[stable,exc] at site
    have lead:=d.D.uh3 2
    change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at lead
    rw[d.weight] at lead
    clear*-site lead wfLo
    omega
   have noPay:1000000*((f.WF:ℤ)-5242874)+2284487*count f.k 0+1142110*count f.k 1<=
       1125920*count f.k 3+108072*den.natDegree+284084999999:=by
    unfold J60.other at no
    rw[hwt,hn0_eq,hn1_eq,hn3_eq,stable] at no
    clear*-no
    omega
   have hmarks:((uhD f).card:ℤ)<=(count f.k 1:ℤ)+exceptionalCount f:=by
    have aux:=Int.ofNat_le.mpr (zYV d)
    simpa only[Nat.cast_add] using aux
   have fourth:((uh6 f).card:ℤ)<=count f.k 1:=Int.ofNat_le.mpr (ztT f)
   have hszN:(uhD f).card<=45000:=by rw[u2x];exact min_le_left _ _
   have hsz:((uhD f).card:ℤ)<=45000:=Int.ofNat_le.mpr hszN
   by_cases uncapped:(uhD f).card<45000
   ·have msub:J⊆umK f:=Finset.filter_subset _ _
    have msub₄:J₄⊆utI f:=Finset.filter_subset _ _
    obtain ⟨hJ,hJ₄⟩:=zjl f msub msub₄ uncapped
    by_cases four:F.j=2
    ·obtain ⟨exRate,tiltRate,denRate⟩:=extraFour four
     have invoice:3936928*(count f.k 3:ℤ)+383376*exceptionalCount f+1003588*den.natDegree+0xf423709680<=
       4000146*((f.WF:ℤ)-5242874)+6231389*count f.k 0+3014636*count f.k 1+
         56791*(uhD f).card+224671*(uh6 f).card:=by
      simp only[J60.wcE,J60.wjg] at exRate
      clear*-exRate hJ hJ₄
      omega
     have tilt:3936928*(count f.k 3:ℤ)+283376*exceptionalCount f+1003588*den.natDegree+0xf423709680<=
       4002646*((f.WF:ℤ)-5242874)+6253889*count f.k 0+2947136*count f.k 1+
         136791*(uhD f).card+304671*(uh6 f).card:=by
      simp only[J60.wcE,J60.wxI] at tiltRate
      clear*-tiltRate hJ hJ₄
      omega
     have denom:3936928*(count f.k 3:ℤ)+383376*exceptionalCount f+1013588*den.natDegree+0xf423709680<=
       4000146*((f.WF:ℤ)-5242874)+6241389*count f.k 0+3024636*count f.k 1+
         56791*(uhD f).card+224671*(uh6 f).card:=by
      simp only[J60.wcE,J60.wxB] at denRate
      clear*-denRate hJ hJ₄
      omega
     exact zO6 hq f wfLo wfHi height cap ev38 (by clear*-h01;omega) den red
       S P Az native gap noPay (by linarith only [geo.1]) hsites hmarks fourth invoice tilt denom (by clear*-hG;omega)
    have small:F.j<=1:=by clear*-sm four;omega
    have rawEarly:=extraEarly small
    have early:wpD ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
      (count f.k 3) den.natDegree (exceptionalCount f) (uhD f).card (uh6 f).card:=by
     rcases rawEarly with ⟨ord,paid,boosted⟩|⟨ord,paid,flat⟩|⟨ord,paid,trade,flat,denup⟩|⟨ord,paid,trade,tight,wide⟩
     ·apply wpD.one
      ·simp only[J60.wcE,J60.wpv] at paid ⊢
       clear*-paid hJ hJ₄;omega
      ·simp only[J60.wcE,J60.wgy] at boosted ⊢
       clear*-boosted hJ hJ₄;omega
     ·apply wpD.twoZero
      ·simp only[J60.wcE,J60.wi7] at paid ⊢
       clear*-paid hJ hJ₄;omega
      ·simp only[J60.wcE,J60.wgP] at flat ⊢
       clear*-flat hJ hJ₄;omega
     ·apply wpD.twoFirst
      ·simp only[J60.wcE,J60.whz] at paid ⊢
       clear*-paid hJ hJ₄;omega
      ·simp only[J60.wcE,J60.wgL] at trade ⊢
       clear*-trade hJ hJ₄;omega
      ·simp only[J60.wcE,J60.wgR] at flat ⊢
       clear*-flat hJ hJ₄;omega
      ·simp only[J60.wcE,J60.whs] at denup ⊢
       clear*-denup hJ hJ₄;omega
     ·apply wpD.twoDeep
      ·simp only[J60.wcE,J60.wgS] at paid ⊢
       clear*-paid hJ hJ₄;omega
      ·simp only[J60.wcE,J60.wgO] at trade ⊢
       clear*-trade hJ hJ₄;omega
      ·simp only[J60.wcE,J60.wfy] at tight ⊢
       clear*-tight hJ hJ₄;omega
      ·simp only[J60.wcE,J60.wfT] at wide ⊢
       clear*-wide hJ hJ₄;omega
    have legacy:J60.Rate.paid J60.ulU 3997610 ((f.WF:ℤ)-5242874)
      (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
      (uhD f).card (uh6 f).card:=by
     simp only[J60.Rate.paid,J60.ulU] at raw ⊢
     clear*-raw hJ hJ₄;omega
    exact qOX hq f wfLo wfHi height cap ev38 (by clear*-h01;omega)
     plane sh69 middle38 deriv den red S P Az native gap noPay
     (by linarith only[geo.1]) (by linarith only[geo.2]) hsites hmarks fourth htau_le
     (by exact_mod_cast uncapped) legacy early (by clear*-hG;omega)
   have hlegacy:3936928*(count f.k 3:ℤ)+283376*exceptionalCount f+1003588*den.natDegree+0xf3ff409680<=
     4000000*((f.WF:ℤ)-5242874)+6291243*count f.k 0+3002490*count f.k 1+
        113582*(uhD f).card+449342*(uh6 f).card:=by
    simp only[J60.Rate.paid,uBFx] at common
    clear*-common
    omega
   have pay:uADfOldcapcommon076.wc4 f den.natDegree false:=
    uADfOldcapcommon076.wiy q hq hsz noPay hsites hmarks (by linarith only [geo.1])
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-uncapped;omega) fourth hlegacy
   exact uADfOldcapcommon076.uzB hq f wfLo wfHi height den red cap ev38 (by clear*-h01;omega)
    S P Az native gap (uADfOldcapcommon076.uzX hq f wfLo height cap den red pay)
  ·have common:J60.Rate.paid uAW0 4316500 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (uhD f).card (uh6 f).card:=by
    have sub:J.card<=(umK f).card:=Finset.card_le_card (Finset.filter_subset _ _)
    have sel:=u2x (f:=f)
    simp only[ite_eq_left sm] at b1 b2
    have aux:=raw (uhD f).card (by clear*-b1 sel sub;omega) (by clear*-b1 sel sub;omega)
    simp only[J60.Rate.paid,uAW0,J60.un9] at aux ⊢
    clear*-b2 aux;omega
   have hpass:uADO.wc4 f den.natDegree false:=
    uADO.uxc q hq (by clear*-wfLo wfHi;omega) (by clear*-wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega)
     (by rw[<- hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by clear*-wfLo middle38 hthree_eq ev38;omega) (by clear*-wfLo middle38 hthree_eq ev38;omega)
     (by clear*-wfLo sh69;omega) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card) common
   exact uADO.uzB hq f wfLo wfHi height den red cap ev38 (by clear*-h01;omega) S P Az native gap
    (uADO.uzX hq f wfLo height cap den red hpass)
 ·have size72:(count f.k 3:ℤ)<=94168:=by
   clear*-ev38 hthree_eq
   omega
  rcases uDIU (Int.natCast_nonneg _) (Int.natCast_nonneg _) size72 (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) raw with ⟨short72,raw⟩|raw
  ·have common:J60.Rate.paid J60.tall 4086600 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (uhD f).card (uh6 f).card:=by
    clear*-raw b1 b2 sm
    simp only[J60.Rate.paid,J60.tall,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have hpass:uADd.wc4 f den.natDegree false:=
    uADd.uxc q hq (by clear*-wfLo wfHi;omega) (by clear*-wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega)
     (by rw[<- hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by clear*-wfLo middle38 hthree_eq ev38;omega) (by clear*-wfLo middle38 hthree_eq ev38;omega)
     (by clear*-wfLo sh69;omega) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card) short72 common
   exact uADd.uzB hq f wfLo wfHi height den red cap ev38 (by clear*-h01;omega) S P Az native gap
    (uADd.uzX hq f wfLo height cap den red hpass)
  ·have common:J60.Rate.paid J60.uka 4105250 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (uhD f).card (uh6 f).card:=by
    clear*-raw b1 b2 sm
    simp only[J60.Rate.paid,J60.uka,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have hpass:uARX.wc4 f den.natDegree false:=
    uARX.uxc q hq (by clear*-wfLo wfHi;omega) (by clear*-wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega)
     (by rw[<- hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by clear*-wfLo middle38 hthree_eq ev38;omega) (by clear*-wfLo middle38 hthree_eq ev38;omega)
     (by clear*-wfLo sh69;omega) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card) common
   exact uARX.uzB hq f wfLo wfHi height den red cap ev38 (by clear*-h01;omega) S P Az native gap
    (uARX.uzX hq f wfLo height cap den red hpass)
end ProximityPrize.SubmissionBinaryLower.ufn
end
end UnitBetaClose62
end ProofsBetaClose62
