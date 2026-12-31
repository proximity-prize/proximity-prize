import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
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
  affineMoments 1048575 2274 5898 2275 =
   ![2588950,3924848200,0,4115495738890900,7020006856613152675,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDcg:
  affineMoments 1048575 2274 5898 5899 =
   ![10831738,37609002268,0,39435848220754288,160816143062219023543,0,0,0]:=by
 apply udB 1048575 2274 5898 2275 1812 0 2274 0 2275 0 0 (by decide) _ _ uDcC
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDcl:
  affineMoments 1048575 2274 5898 8173 =
   ![13417276,54819636723,1961131331,57482485324729926,281722447235405982323,14467238533938645856,13797050166563,2230297576325]:=by
 apply udB 1048575 2274 5898 5899 1137 1 2273 2 2273 2 (-2) (by decide) _ _ uDcg
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2274 5898 8173 =
   ![13417276,54819636723,1961131331,57482485324729926,281722447235405982323,14467238533938645856,13797050166563,2230297576325]:=
 uDcl
private theorem uBex:
  affineMoments 1048575 2273 5894 2274 =
   ![2586675,3919674850,0,4110071096001325,7007671218682259125,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBfU:
  affineMoments 1048575 2273 5894 5894 =
   ![10816745,37527166600,0,39350037406340085,160334155914469090645,0,0,0]:=by
 apply udB 1048575 2273 5894 2274 1810 0 2273 0 2274 0 0 (by decide) _ _ uBex
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfV:
  affineMoments 1048575 2273 5894 5895 =
   ![10819018,37540563662,0,39364085228044607,160416953775595543313,0,0,0]:=by
 rw[show (5895:ℕ)=5894+1 by decide,momentsNext,uBfU]
 decide +kernel
private theorem uBfe:
  affineMoments 1048575 2273 5894 8167 =
   ![13402282,54724865198,1958543520,57383110296649759,281059991552660784041,14438904022706474840,13770028239552,2226372732672]:=by
 apply udB 1048575 2273 5894 5895 1136 1 2273 2 2271 2 (-2) (by decide) _ _ uBfV
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBff:
  affineMoments 1048575 2273 5894 8168 =
   ![13402283,54724873365,1958545793,57383118860359511,281060061492478328625,14438923488018741136,13770046803143,2226377899201]:=by
 rw[show (8168:ℕ)=8167+1 by decide,momentsNext,uBfe]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2273 5894 8168 =
   ![13402283,54724873365,1958545793,57383118860359511,281060061492478328625,14438923488018741136,13770046803143,2226377899201]:=
 uBff
open ucT.Weighted udo
abbrev base:ℕ:=1913
abbrev slopeCap:ℕ:=2274
abbrev regularDepth:ℕ:=1067
abbrev threeDepth:ℕ:=634
abbrev finiteDepth:ℕ:=306
abbrev ordinateCap:ℕ:=5898
abbrev priceDegree:ℕ:=14994
abbrev priceWeight:ℕ:=16323602137
abbrev priceGap:ℕ:=223103999
abbrev auxSeed (q:ℕ):=830980467*q
abbrev priceSeed (q:ℕ):=831075975*q
abbrev priceBudget (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,695,11233338313,93,169,427757,7146702886,(if q=1 then 18377944047 else 33183616361),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  auxSeed q+slopeCap*H<=priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5675552) (three:nFinite<=45000) (hv:nThree<=98755)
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
  (gap:G<86001) (rootGap:G=(WF:ℤ)-1048574-charge)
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
open ueS ucV uzs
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
  (R F B A M:Finset J) (all:B⊆A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<=A.card):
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
  ·have nb:i ∉ B:=fun h=>hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,threeDepth,finiteDepth]
 dsimp only[A6430] at many
 omega
theorem upI {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f⊆Az:=by
 intro i hi
 rw[<- d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<=Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1913+r+t+b) k slopeCap<=l+2*r):
  (2*1913:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f⊆Az) (cap: ∀ i,f.k i<=3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap <=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az∩uhD f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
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
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<- Finset.sum_filter,<- Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <- Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Site46 (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄→ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def SurplusAt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 2980 s 1067 J q (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7)
def NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i hi
 exact⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 /\
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2980/\missed f i marks=1067:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact(by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):missed f i marks=306:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact(ukj.mp ht).2.1
  ·exact(uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R→ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=2980):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 1067 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 2980 s 1067 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 3 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain⟨L,n,b,e⟩:=uABz f height i hi
 rw[k] at e
 exact⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<=s) (hH:H<=T) (room:4<=J+s)
  (height:mixed q f.F<=H) (wf:wY-1<=f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q wY+2*regularDepth*(regular f).card<=W f marks+s*(f.WF-(wY-1)) /\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0)) /\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0 ->
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain⟨r,rmem,ronto⟩:=enum (regular f)
 obtain⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:Site46 (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (ui7 i) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=>exact⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=>cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain⟨L,n,b,h⟩:=uACU f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact⟨1,by decide,L,n,b,h⟩
   | inl b=>exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 1067 J q (T+s*H))) +
    Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7):=by
  rw[uzc _ s J q _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1067:ℕ)=regularDepth:=by
  obtain⟨j,hj⟩:=ronto i hi
  exact⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\1067=missed f i marks)\/(∃ j,e j=i/\306=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uh6 f
    ·obtain⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uCPK (W:=W f marks)
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=>primary f i marks) (fun i=>missed f i marks)
  (fun _=>1067) (fun _=>306) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (1:K[X]) one_ne_zero (fun _=>by simp) 0 (W f marks) (by simp) (by intro u h₁ h₂;simp) (by
   intro i
   cases i with
   | inl a=>exact(uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact(uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact(ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) (by
    have empty:Fintype.card (uwS 0 J s (T+s*H) (1:K[X]).natDegree)=0:=
     Fintype.card_eq_zero_iff.mpr ⟨fun y=>Fin.elim0 y.1⟩
    simpa only[empty,add_zero] using budget)
 rw[Fintype.card_fin] at loss
 refine⟨Q,E,qn,qd,loss,seed,wt,ord,?_⟩
 intro z hz P fits hp hf hit load
 exact van z hz P fits hp hf hit isCoprime_one_left load
noncomputable def uo2 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 2980 s 1067 J q (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2274:ℤ)*(T+1)-q*localMoment m 2274 -
  ((rankKerD (m-k) 2273:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2273)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1913 2
 let a:=primaryCost q T H 1913 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1913 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2547 3-c)+nReg*(primaryCost q T H 2980 2-c) +
  nFin*(primaryCost q T H 2219 2-c)+nSh*(primaryCost q T H 2219 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=primaryCost q T H 1913 2
 let a:=primaryCost q T H 1913 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1913 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2547 3-c else 0) +
    (if i∈regular f then primaryCost q T H 2980 2-c else 0) +
    (if i∈uiB f then primaryCost q T H 2219 2-c else 0) +
    (if i∈uno f then primaryCost q T H 2219 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=>(by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈uno f
  ·obtain⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i<;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth]<;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H<=T)
  (p:q*(2274+2*m)<=T+1) (c:q*(2273+2*(m-k))<=T-H+1):
  (Fintype.card (Seeds m 2274 q T):ℤ)-Fintype.card (Seeds (m-k) 2273 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 2274 q T p
 have b:=udb (m-k) 2273 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2274 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2273 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<=T/\q*(2274+2*m)<=T+1/\q*(2273+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2274 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2273 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1))=789480:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*(i:ℤ)+8172+5*i+1))=7453788720:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2274 8172 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Fin n) 2274 8172 T H (fun _=>306) (fun _=>3)) <=
   n*(2368440*((T:ℤ)+1)+7453788720*H):=by
 have single:
   (∑ i:Fin 306,(((ugH 2274 8172 T H i.val).card:ℤ)-(ugN 2274 8172 T H 3 i.val).card)) <=
    2368440*((T:ℤ)+1)+7453788720*H:=by
  have hsum:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8172+5*(i:ℤ)+1)*H)) =
    2368440*((T:ℤ)+1)+7453788720*H:=by
   have hsplit:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8172+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*(i:ℤ)+8172+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=8172+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2274:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2274 8172 T H (fun _=>306)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((ugH 2274 8172 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2274 8172 T H (fun _=>306) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((ugN 2274 8172 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*(i:ℤ)+8172+5*i+1))=7203446550:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2274 8172 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Fin n) 2274 8172 T H (fun _=>306) (fun _=>1)) <=
   n*(789480*((T:ℤ)+1)+7203446550*H):=by
 have single:
   (∑ i:Fin 306,(((ugH 2274 8172 T H i.val).card:ℤ)-(ugN 2274 8172 T H 1 i.val).card)) <=
    789480*((T:ℤ)+1)+7203446550*H:=by
  have hsum:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8172+5*(i:ℤ)+1)*H)) =
    789480*((T:ℤ)+1)+7203446550*H:=by
   have hsplit:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8172+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*(i:ℤ)+8172+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=8172+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2274:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2274 8172 T H (fun _=>306)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((ugH 2274 8172 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2274 8172 T H (fun _=>306) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((ugN 2274 8172 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 2274 8172 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 2274 8172 T H (fun _=>306) ui7) <=
   n₁*(2368440*((T:ℤ)+1)+7453788720*H) +
   n₂*(789480*((T:ℤ)+1)+7203446550*H) +
   n₄*(789480*((T:ℤ)+1)+7203446550*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=>rhs;rw[Fintype.card_sigma]
 conv_lhs=>lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Site46,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 10124415193-2134*(n₀+n₁+E)-866*n₃+612*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=830980467*q
 (W+1)*((T+1)*13417276-q*54819636723-h*1961131331) -
  (T+1)*57482485324729926+q*281722447235405982323+h*14467238533938645856 -
  tau*((T+1)*1961131331-q*13797050166563-h*2230297576325)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=830980467*q
 (W-WF+2)*((T-H+1)*13402283-q*54724873365-h*1958545793) -
  (T-H+1)*57383118860359511+q*281060061492478328625+h*14438923488018741136 -
  tau*((T-H+1)*1958545793-q*13770046803143-h*2226377899201)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=830980467*q
 let c:=primaryCost q T H 1913 2
 let a:=primaryCost q T H 1913 1
 2097152*c+n₀*(primaryCost q T H 1913 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2547 3-c)+nReg*(primaryCost q T H 2980 2-c) +
  f*(primaryCost q T H 2219 1-a) +
  nReg*(3498693*((T:ℤ)+2274*H+1)-46522583899*q)+f*(2368440*((T:ℤ)+1)+7453788720*H)-r₄*(1578960*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(5898+2274)+2274*tau<=affineWeight n₀ n₁ n₃ E f) /\
 (1048575*(5898+2274-5)+2273*tau<=affineWeight n₀ n₁ n₃ E f-(t+5242874)) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<=H) (hi:H<=42*q) (seed:h+5*q<=H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:AffinePass q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain⟨_,_,p₀,p₁,p₂⟩:=positive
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
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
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
  1048575*(5898+2274)+2274*tau<=W/\1048575*(5894+2273)+2273*tau<=W-WF/\WF<=W:=by
 obtain⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
  q*(5898+2274)+h*2274<=auxSeed q+1/\q*(5898+2274-5)+h*2273<=auxSeed q-H+1/\H<=auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 2274 q (auxSeed q) 5898 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<=W) (hH:H<=auxSeed q):
  rectangleDimension 1048575 (W-WF) 2273 q (auxSeed q-H) 5894 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=>1)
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
  rankKerD 1911 2273=5317543504/\localMoment 1911 2273=11677912279306:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1912 2273=5323718308/\localMoment 1912 2273=11694653704462:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 1913 2273=5329897298/\localMoment 1913 2273=11711411892455:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 1913 2274=5331728039/\localMoment 1913 2274=11717908582017:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 2978 2273=14430175703/\localMoment 2978 2273=41148202342080:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 2980 2274=14456793735/\localMoment 2980 2274=41248518099560:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2547 2274=10132526222/\localMoment 2547 2274=26174028422633:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2544 2273=10102267160/\localMoment 2544 2273=26072654521880:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 2219 2274=7424574290/\localMoment 2219 2274=17686728836175:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 2217 2273=7407101938/\localMoment 2217 2273=17632735652467:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 2218 2273=7414604323/\localMoment 2218 2273=17655100641430:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=auxSeed q
  primaryCost q T H 2219 2-primaryCost q T H 1913 2 +
   (789480*((T:ℤ)+1)+7203446550*H) <=
  primaryCost q T H 2219 1-primaryCost q T H 1913 1 +
   (2368440*((T:ℤ)+1)+7453788720*H):=by
 rcases hq with rfl | rfl<;>
  norm_num[auxSeed,primaryCost,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,localBaseS.1,localBaseS.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF) (height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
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
 obtain⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H<=42*q:=height
 obtain⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(ufl 1048575 wt 2274 q T 5898 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2273 q (T-H) 5894 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 2980 2274 1067 5898 q (T+2274*H)):ℤ)
   = 3498693*((T:ℤ)+2274*H+1)-46522583899*q:=by
  have hc:q*(5898+4*2274)<=T+2274*H+1:=by
   dsimp only[T,auxSeed];clear*-hq;omega
  have ct:=ubo.uvV 2980 2274 1067 5898 q (T+2274*H) (by decide) (by decide) hc
  rw[show ubo.usd 2980 2274 1067 5898=279135503394 by decide] at ct
  omega
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply(uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2274-1=2273 by decide,show 5898-4=5894 by decide,
  show 5898+2274=8172 by decide,Nat.cast_add,Nat.cast_mul]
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
theorem ux3 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0<=n₀) (hn1:0<=n₁) (hn3:0<=n₃) (hE:0<=E) (htau:0<=tau)
  (hf:0<=f) (hr:0<=r₄) (hfail:uos q corner t n₀ n₁ n₃ E f r₄ tau<=0):
  -1081754911728+4000000*t+7335157*n₀+3646830*n₁-3960105*n₃-771695*tau+154510*f+942506*r₄-38998*E<=0:=by
 rcases hq with rfl | rfl<;>fin_cases corner<;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,
   usO.1,usO.2,usN.1,usN.2] at hfail<;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr]
private theorem paid42 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (hn0:0<=n₀) (hn1:0<=n₁) (hn3:0<=n₃) (hE:0<=E)
  (htau:0<=tau) (hf:0<=f) (hr:0<=r₄)
  (tauCap:tau<=432678) (fCap:f<=45000)
  (sumCap:n₀+n₁<=267786) (extCap:E+3*n₃<=296265)
  (hh:4126540*262144+10000000+771695*tau<=4000000*t+7335158*n₀+3646831*n₁-3960105*n₃+154509*f+942506*r₄-38998*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=ux3 q hq corner hn0 hn1 hn3 hE htau hf hr bad
 linarith only[hc,hh,htau,hf,hr,hE,hn0,hn1,hn3,tauCap,fCap,sumCap,extCap]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t) (hthi:t<=432678)
  (hn0:0<=n₀) (hn1:0<=n₁) (hn3:0<=n₃) (hE:0<=E) (htau0:0<=tau)
  (h01:t+2*(n₀+n₁)<=535572) (hEn3:E+n₃<=296265) (htau_le:tau<=t)
  (hf:0<=f) (hr:0<=r₄) (hr_le:r₄<=f)
  (mid47:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃) (ev47:E+3*n₃<=296265)
  (sh69:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃) (fCap:f<=45000)
  (hineq:4126540*262144+10000000+771695*tau<=4000000*t+7335158*n₀+3646831*n₁-3960105*n₃+154509*f+942506*r₄-38998*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine⟨?_,?_,?_⟩
 ·unfold affineWeight;omega
 ·unfold affineWeight;omega
 ·have sx:n₀+n₁<=267786:=by clear*-ht0 h01;omega
  exact⟨paid42 q hq 0 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap sx ev47 hineq,
   paid42 q hq 1 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap sx ev47 hineq,
   paid42 q hq 2 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap sx ev47 hineq⟩
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q <=
   5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only[priceBudget]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=296265)
  (smallOnes:count f.k 1<=262535)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have many: ∀ z∈S,A6430<=(Az z).card:=by
  intro z hz
  obtain⟨d⟩:=native z hz
  exact(by decide:A6430<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<=auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<=priceWeight:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=priceSeed q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain⟨d⟩:=native z hz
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
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<=priceGap:=by
  obtain⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f⊆Az z:=upI d
  have eq:(uhD f).card<=(Az z∩uhD f).card+45000:=by omega
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=>lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)<=(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
 refine⟨E',1,fun _=>S \ E',fun _=>priceBudget q,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact(Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
