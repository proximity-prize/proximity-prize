import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARX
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
private theorem uDcC:
 affineMoments 1048575 2274 5900 2275=
  ![2588950,3924848200,0,0xe9f0585975a94,0x616c130ae13bc7a3,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDcg:
 affineMoments 1048575 2274 5900 5901=
  ![10836287,37635839094,0,0x8c3449e054da92,0x8ba13834d0ce83f56,0,0,0]:=by
 apply udB 1048575 2274 5900 2275 1813 0 2274 0 2275 0 0 (by decide) _ _ uDcC
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDcl:
 affineMoments 1048575 2274 5900 8175=
  ![13421825,54851644625,1961131331,0xcc568a7a3effe4,0xf48fd7d82cc14ee08,0xc8d4915a7ed890da,0xc8d4a0f27a9,2230297576325]:=by
 apply udB 1048575 2274 5900 5901 1137 1 2273 2 2273 2 (-2) (by decide) _ _ uDcg
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
 affineMoments 1048575 2274 5900 8175=
  ![13421825,54851644625,1961131331,0xcc568a7a3effe4,0xf48fd7d82cc14ee08,0xc8d4915a7ed890da,0xc8d4a0f27a9,2230297576325]:=
 uDcl
private theorem uBex:
 affineMoments 1048575 2273 5896 2274=
  ![2586675,3919674850,0,0xe9a167fadc32d,0x61403fd85c48e6b5,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBfU:
 affineMoments 1048575 2273 5896 5896=
  ![10821292,37553968892,0,0x8be6360ed905c0,0x8b361e472127d1198,0,0,0]:=by
 apply udB 1048575 2273 5896 2274 1811 0 2273 0 2274 0 0 (by decide) _ _ uBex
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfV:
 affineMoments 1048575 2273 5896 5897=
  ![10823565,37567370500,0,0x8bf2fdee652148,0x8b4883fc6a55725d8,0,0,0]:=by
 rw[show (5897:ℕ)=5896+1 by decide,momentsNext,uBfU]
 decide +kernel
private theorem uBfe:
 affineMoments 1048575 2273 5896 8169=
  ![13406829,54756838564,1958543520,0xcbfc207e800a68,0xf3fca8621ff071cf0,0xc86fe2546de6ce18,0xc86ff1e4c00,2226372732672]:=by
 apply udB 1048575 2273 5896 5897 1136 1 2273 2 2271 2 (-2) (by decide) _ _ uBfV
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBff:
 affineMoments 1048575 2273 5896 8170=
  ![13406830,54756846733,1958545793,0xcbfc227d0fe19e,0xf3fcac5c61b018716,0xc86ff409a90ca48e,0xc8700399fc9,2226377899201]:=by
 rw[show (8170:ℕ)=8169+1 by decide,momentsNext,uBfe]
 decide +kernel
theorem ufa:
 affineMoments 1048575 2273 5896 8170=
  ![13406830,54756846733,1958545793,0xcbfc227d0fe19e,0xf3fcac5c61b018716,0xc86ff409a90ca48e,0xc8700399fc9,2226377899201]:=
 uBff
open ucT.Weighted udo
abbrev base:ℕ:=1911
abbrev wcg:ℕ:=2274
abbrev regularDepth:ℕ:=1067
abbrev wcd:ℕ:=650
abbrev wcb:ℕ:=306
abbrev wcK:ℕ:=5900
abbrev wdh:ℕ:=14996
abbrev wcC:ℕ:=16304392479
abbrev wcU:ℕ:=220829999
abbrev wcj (q:ℕ):=684579319*q
abbrev wcS (q:ℕ):=684674827*q
abbrev wcB (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,844,10647711494,98,142,428023,8674814811,(if q=1 then 19320429153 else 34304530575),0,0⟩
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
 (full:nFinite<=fitFinite+45000) (wf:1048574<=WF)
 (gap:G<85001) (rootGap:G=(WF:ℤ)-1048574-charge)
 (order:(2*base:ℤ)*fits+2*wcd*nThree+2*wcb*fitFinite+wcg*charge<=lineSum):
 (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<=wcU:=by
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
 (eq:resultantOrder (1911+r+t+b) k wcg<=l+2*r):
 (2*1911:ℤ)+2*t+2*b+wcg*(2*(k:ℤ)-1)<=l:=by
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
abbrev wcN (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:wcN n₁ n₂ n₄->ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def wdi {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
 (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2978 s 1067 J (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7)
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2978/\missed f i marks=1067:=by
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
 (i:I) (hit:i∈uhD f):missed f i marks=306:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,wcb]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J T:ℕ)
 (h: ∀ i,m i=2978):
 (∑ i,Fintype.card (ubo.Tests (m i) s 1067 J T))=
  Fintype.card R*Fintype.card (ubo.Tests 2978 s 1067 J T):=by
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
   (∑ j,Fintype.card (ubo.Tests (primary f (r j) marks) s 1067 J (T+s*H))) +
   Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306)) +
   Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
   (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
   Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7):=by
  rw[uzc _ s J _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1067:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
  (∃ j,r j=i/\1067=missed f i marks)\/(∃ j,e j=i/\306=missed f i marks):=by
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
  (fun _=>1067) (fun _=>306) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (ubo.Tests 2978 s 1067 J (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
 (f:Model u₀ u₁ q) (d:K[X][X]):
 wcy f d marks↔
  0 < uo2 f d.natDegree (seedDegree d) wcK (wcj q) marks:=by
 unfold wcy wdi uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def wca (q T H m k:ℕ):ℤ:=
 (rankKerD m 2274:ℤ)*(T+1)-q*localMoment m 2274 -
  ((rankKerD (m-k) 2273:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2273)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=wca q T H 1911 2
 let a:=wca q T H 1911 1
 2097152*c+(n₀:ℤ)*(wca q T H 1911 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2561 3-c)+nReg*(wca q T H 2978 2-c) +
  nFin*(wca q T H 2217 2-c)+nSh*(wca q T H 2217 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
 (cap: ∀ i,f.k i<=3):
 (∑ i,wca q T H (primary f i marks) (f.k i))=
  groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
   (regular f).card (uiB f).card (uno f).card:=by
 let c:=wca q T H 1911 2
 let a:=wca q T H 1911 1
 have term (i:I):
  wca q T H (primary f i marks) (f.k i)=
  c+(if f.k i=0 then wca q T H 1911 0-c else 0) +
   (if f.k i=1 then a-c else 0)+(if f.k i=3 then wca q T H 2561 3-c else 0) +
   (if i∈regular f then wca q T H 2978 2-c else 0) +
   (if i∈uiB f then wca q T H 2217 2-c else 0) +
   (if i∈uno f then wca q T H 2217 1-a else 0):=by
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
 (p:q*(2274+2*m)<=T+1) (c:q*(2273+2*(m-k))<=T-H+1):
 (Fintype.card (Seeds m 2274 q T):ℤ)-Fintype.card (Seeds (m-k) 2273 q (T-H))=
  wca q T H m k:=by
 have a:=udb m 2274 q T p
 have b:=udb (m-k) 2273 q (T-H) c
 unfold wca
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
 let T:=wcj q
 ((∑ i,Fintype.card (Seeds (primary f i marks) 2274 q T):ℕ):ℤ) -
  ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2273 q (T-H)):ℕ):ℤ)=
  groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
   (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
  H<=T/\q*(2274+2*m)<=T+1/\q*(2273+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2274 q T):ℤ) -
  Fintype.card (Seeds (primary f i marks-f.k i) 2273 q (T-H))=
  wca q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact wd3 q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1))=789480:=by
 decide +kernel
private theorem uf7:
 (∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*(i:ℤ)+8174+5*i+1))=7455367680:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) 2274 8174 T H (fun _=>306)):ℤ) -
  Fintype.card (ud7 (Fin n) 2274 8174 T H (fun _=>306) (fun _=>3))<=
  n*(2368440*((T:ℤ)+1)+7455367680*H):=by
 have single:
  (∑ i:Fin 306,(((ugH 2274 8174 T H i.val).card:ℤ)-(ugN 2274 8174 T H 3 i.val).card))<=
   2368440*((T:ℤ)+1)+7455367680*H:=by
  have hsum:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8174+5*(i:ℤ)+1)*H))=
   2368440*((T:ℤ)+1)+7455367680*H:=by
   have hsplit:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8174+5*(i:ℤ)+1)*H))=
    (3*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*(i:ℤ)+8174+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=8174+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2274:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2274 8174 T H (fun _=>306)):ℤ)=
  (n:ℤ)*(∑ i:Fin 306,((ugH 2274 8174 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2274 8174 T H (fun _=>306) (fun _=>3)):ℤ)=
  (n:ℤ)*(∑ i:Fin 306,((ugN 2274 8174 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
 (∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*(i:ℤ)+8174+5*i+1))=7205025510:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) 2274 8174 T H (fun _=>306)):ℤ) -
  Fintype.card (ud7 (Fin n) 2274 8174 T H (fun _=>306) (fun _=>1))<=
  n*(789480*((T:ℤ)+1)+7205025510*H):=by
 have single:
  (∑ i:Fin 306,(((ugH 2274 8174 T H i.val).card:ℤ)-(ugN 2274 8174 T H 1 i.val).card))<=
   789480*((T:ℤ)+1)+7205025510*H:=by
  have hsum:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8174+5*(i:ℤ)+1)*H))=
   789480*((T:ℤ)+1)+7205025510*H:=by
   have hsplit:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8174+5*(i:ℤ)+1)*H))=
    (1*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*(i:ℤ)+8174+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=8174+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2274:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2274 8174 T H (fun _=>306)):ℤ)=
  (n:ℤ)*(∑ i:Fin 306,((ugH 2274 8174 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2274 8174 T H (fun _=>306) (fun _=>1)):ℤ)=
  (n:ℤ)*(∑ i:Fin 306,((ugN 2274 8174 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (wcN n₁ n₂ n₄) 2274 8174 T H (fun _=>306)):ℤ) -
  Fintype.card (ud7 (wcN n₁ n₂ n₄) 2274 8174 T H (fun _=>306) ui7)<=
  n₁*(2368440*((T:ℤ)+1)+7455367680*H) +
  n₂*(789480*((T:ℤ)+1)+7205025510*H) +
  n₄*(789480*((T:ℤ)+1)+7205025510*H):=by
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
 10119422647-2134*(n₀+n₁+E)-834*n₃+612*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=684579319*q
 (W+1)*((T+1)*13421825-q*54851644625-h*1961131331) -
  (T+1)*0xcc568a7a3effe4+q*0xf48fd7d82cc14ee08+h*0xc8d4915a7ed890da -
  tau*((T+1)*1961131331-q*0xc8d4a0f27a9-h*2230297576325)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=684579319*q
 (W-WF+2)*((T-H+1)*13406830-q*54756846733-h*1958545793) -
  (T-H+1)*0xcbfc227d0fe19e+q*0xf3fcac5c61b018716+h*0xc86ff409a90ca48e -
  tau*((T-H+1)*1958545793-q*0xc8700399fc9-h*2226377899201)
def wcu (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=684579319*q
 let c:=wca q T H 1911 2
 let a:=wca q T H 1911 1
 2097152*c+n₀*(wca q T H 1911 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2561 3-c)+nReg*(wca q T H 2978 2-c) +
  f*(wca q T H 2217 1-a) +
  nReg*3505095*((T:ℤ)+2274*H+1)+f*(2368440*((T:ℤ)+1)+7455367680*H)-r₄*(1578960*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*wcu q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def wct (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(5900+2274)+2274*tau<=affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(5900+2274-5)+2273*tau<=affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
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
 1048575*(5900+2274)+2274*tau<=W/\1048575*(5896+2273)+2273*tau<=W-WF/\WF<=W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem wen (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
 q*(5900+2274)+h*2274<=wcj q+1/\q*(5900+2274-5)+h*2273<=wcj q-H+1/\H<=wcj q:=by
 rcases hq with rfl | rfl<;>simp only[wcj]<;>omega
private theorem upv (q h W tau:ℕ):
 rectangleDimension 1048575 W 2274 q (wcj q) 5900 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,wcj]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<=W) (hH:H<=wcj q):
 rectangleDimension 1048575 (W-WF) 2273 q (wcj q-H) 5896 tau h 2=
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
 rankKerD 1909 2273=5305206450/\localMoment 1909 2273=0xa9731131fdc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
 rankKerD 1910 2273=5311372885/\localMoment 1910 2273=0xa9b14f1e8b1:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcG:
 rankKerD 1911 2273=5317543504/\localMoment 1911 2273=0xa9ef9d0290a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcr:
 rankKerD 1911 2274=5319370420/\localMoment 1911 2274=0xaa07c177d62:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
 rankKerD 2976 2273=14408267120/\localMoment 2976 2273=41067601334552:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcP:
 rankKerD 2978 2274=14434859594/\localMoment 2978 2274=41167773261992:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
 rankKerD 2561 2274=10258998659/\localMoment 2561 2274=26589484083435:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
 rankKerD 2558 2273=10228508933/\localMoment 2558 2273=26486952586480:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
 rankKerD 2217 2274=7409560591/\localMoment 2217 2274=17641958879421:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
 rankKerD 2215 2273=7392110640/\localMoment 2215 2273=0xfff0a69c09e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
 rankKerD 2216 2273=7399604044/\localMoment 2216 2273=17610390702346:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
 let T:=wcj q
 wca q T H 2217 2-wca q T H 1911 2 +
  (789480*((T:ℤ)+1)+7205025510*H)<=
 wca q T H 2217 1-wca q T H 1911 1 +
  (2368440*((T:ℤ)+1)+7455367680*H):=by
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
 have src:=(ufl 1048575 wt 2274 q T 5900 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2273 q (T-H) 5896 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.Tests 2978 2274 1067 5900 (T+2274*H)):ℤ)
  =3505095*((T:ℤ)+2274*H+1):=by
  rw[ubo.card_tests 2978 2274 1067 5900 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[wcg,wcK,show wY=1048575 from rfl,
  show 2274-1=2273 by decide,show 5900-4=5896 by decide,
  show 5900+2274=8174 by decide,Nat.cast_add,Nat.cast_mul]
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
theorem passX32_34_zero0 (q:ℕ) (hq:q=1\/q=2) {t n m v E f r z:ℤ}
 (hn:0<=n) (hm:0<=m) (hf:0<=f) (hmark:f<=m+E) (hfhi:f<=45000) (hrm:r<=f) (hrn:r<=m)
 (hgeo:2097176+16*v+E<=8*t+12*n+7*m) (hsites:2*E<=t+z)
 (hno:1000000*t+2284487*n+1142110*m-1125920*v-108072*z<=284669999999)
 (hinvoice:187223541238<=677529*t+1320875*n+657809*m-695495*v-4898*E+19441*f+117776*r-115606*z):
 wct q t n m v E f r z:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;linarith only[hn,hm,hfhi,hrn,hgeo,hsites,hno,hinvoice]
 ·unfold affineWeight;linarith only[hn,hm,hfhi,hrn,hgeo,hsites,hno,hinvoice]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hn,hf,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hfhi,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hm,hmark,hfhi,hrn,hgeo,hno,hinvoice]
 ·linarith only[hn,hf,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hfhi,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hm,hmark,hfhi,hrn,hgeo,hno,hinvoice]
attribute [local irreducible] rankKerD localMoment in
theorem passX32_4_zero1 (q:ℕ) (hq:q=1\/q=2) {t n m v E f r z:ℤ}
 (hn:0<=n) (hm:0<=m) (hf:0<=f) (hfhi:f<=45000) (hrm:r<=f) (hrn:r<=m)
 (hgeo:2097176+16*v+E<=8*t+12*n+7*m) (hsites:2*E<=t+z)
 (hno:1000000*t+2284487*n+1142110*m-1125920*v-108072*z<=284669999999) (hev:E+3*v<=285962)
 (hinvoice:136757145540<=506434*t+930012*n+462400*m-502857*v-4898*E+19441*f+117773*r-97116*z):
 wct q t n m v E f r z:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;linarith only[hn,hfhi,hrn,hgeo,hsites,hno,hev,hinvoice]
 ·unfold affineWeight;linarith only[hn,hfhi,hrn,hgeo,hsites,hno,hev,hinvoice]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hn,hm,hf,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hfhi,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hm,hfhi,hrn,hgeo,hno,hev,hinvoice]
 ·linarith only[hn,hm,hf,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hfhi,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hm,hfhi,hrn,hgeo,hno,hev,hinvoice]
attribute [local irreducible] rankKerD localMoment in
theorem passX64_3_zero1 (q:ℕ) (hq:q=1\/q=2) {t n m v E f r z:ℤ}
 (hn:0<=n) (hv:0<=v) (hf:0<=f) (hfhi:f<=45000) (hrm:r<=f) (hrn:r<=m)
 (hgeo:2097176+16*v+E<=8*t+12*n+7*m) (hsites:2*E<=t+z)
 (hno:1000000*t+2284487*n+1142110*m-1125920*v-108072*z<=284669999999) (hev:E+3*v<=285962)
 (hinvoice:136922033878<=506359*t+929853*n+462321*m-502778*v-4898*E+19441*f+117773*r-97109*z):
 wct q t n m v E f r z:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;linarith only[hn,hfhi,hrn,hgeo,hsites,hno,hev,hinvoice]
 ·unfold affineWeight;linarith only[hn,hfhi,hrn,hgeo,hsites,hno,hev,hinvoice]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hn,hf,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hfhi,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hv,hfhi,hrm,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hf,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hfhi,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hv,hfhi,hrm,hgeo,hsites,hno,hinvoice]
attribute [local irreducible] rankKerD localMoment in
theorem passX32_3_node1 (q:ℕ) (hq:q=1\/q=2) {t n m v E f r z:ℤ}
 (hn:0<=n) (hm:0<=m) (hf:0<=f) (hfhi:f<=45000) (hrm:r<=f) (hrn:r<=m)
 (hgeo:2097176+16*v+E<=8*t+12*n+7*m) (hsites:2*E<=t+z)
 (hno:1000000*t+2284487*n+1142110*m-1125920*v-108072*z<=284669999999) (hev:E+3*v<=285962)
 (hinvoice:136657071144<=506434*t+930012*n+462400*m-502857*v-4898*E+19441*f+117776*r-97116*z):
 wct q t n m v E f r z:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;linarith only[hn,hfhi,hrn,hgeo,hsites,hno,hev,hinvoice]
 ·unfold affineWeight;linarith only[hn,hfhi,hrn,hgeo,hsites,hno,hev,hinvoice]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hn,hf,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hfhi,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hm,hfhi,hrn,hgeo,hno,hev,hinvoice]
 ·linarith only[hn,hf,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hfhi,hrm,hrn,hgeo,hsites,hno,hinvoice]
 ·linarith only[hn,hm,hfhi,hrn,hgeo,hno,hev,hinvoice]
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
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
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
end ProximityPrize.SubmissionBinaryLower.ufn.uARX
