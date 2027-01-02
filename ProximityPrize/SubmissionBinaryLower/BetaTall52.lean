import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ufn.dhn
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl
open ucZ
open LG
open BE (jS)
open KW (qJ)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem nVY:
  oN 1048575 2472 6032 2473 =
   ![3059101,5041398448,0,5286281856912376,9802088133179773198,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem nWe:
  oN 1048575 2472 6032 6033 =
   ![11861201,42472329588,0,44535409599842356,186456760760937829318,0,0,0]:=by
 apply Iq 1048575 2472 6032 2473 1780 0 2472 0 2473 0 0 (by decide) _ _ nVY
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nWh:
  oN 1048575 2472 6032 8505 =
   ![14916593,63421625660,2519171528,66502312693253328,338160491928490735032,19199371708097922610,18309969604776,3114326947880]:=by
 apply Iq 1048575 2472 6032 6033 1236 1 2471 2 2471 2 (-2) (by decide) _ _ nWe
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem Vi:
  oN 1048575 2472 6032 8505 =
   ![14916593,63421625660,2519171528,66502312693253328,338160491928490735032,19199371708097922610,18309969604776,3114326947880]:=
 nWh
private theorem nSc:
  oN 1048575 2471 6028 2472 =
   ![3056628,5035285192,0,5279871652558804,9786242108017743214,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem nTd:
  oN 1048575 2471 6028 6028 =
   ![11845282,42382671254,0,44441396136335156,185914147410425509544,0,0,0]:=by
 apply Iq 1048575 2471 6028 2472 1778 0 2471 0 2472 0 0 (by decide) _ _ nSc
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nTe:
  oN 1048575 2471 6028 6029 =
   ![11847753,42397566442,0,44457014855040571,186008297046781751164,0,0,0]:=by
 rw[show (6029:ℕ)=6028+1 by decide,Xp,nTd]
 decide+kernel
private theorem nTj:
  oN 1048575 2471 6028 8499 =
   ![14900673,63316681867,2516113665,66392271282633066,337398213896295529964,19164191103986218940,18276418726995,3109285554375]:=by
 apply Iq 1048575 2471 6028 6029 1235 1 2471 2 2469 2 (-2) (by decide) _ _ nTe
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nTk:
  oN 1048575 2471 6028 8500 =
   ![14900674,63316690366,2516116136,66392280194469520,337398289637993552510,19164213125134096774,18276439728024,3109291660216]:=by
 rw[show (8500:ℕ)=8499+1 by decide,Xp,nTj]
 decide+kernel
theorem VA:
  oN 1048575 2471 6028 8500 =
   ![14900674,63316690366,2516116136,66392280194469520,337398289637993552510,19164213125134096774,18276439728024,3109291660216]:=
 nTk
open Fe.Gl Og
abbrev base:ℕ:=1952
abbrev ai1:ℕ:=2472
abbrev ae2:ℕ:=1072
abbrev ajA:ℕ:=650
abbrev agw:ℕ:=306
abbrev aZk:ℕ:=6032
abbrev byH:ℕ:=15920
abbrev aQY:ℕ:=17364259135
abbrev aQ7:ℕ:=240131999
abbrev ad0(q:ℕ):=773976545*q
abbrev azc(q:ℕ):=774080369*q
abbrev axv(q:ℕ):=5939900000000000000*q
def usQ(q:ℕ):aax:=
 ⟨true,746,11225313239,99,159,427687,7672864026,(if q=1 then 18896080113 else 33956809908),0,0⟩
theorem uzE(q:ℕ)(hq:q=1\/q=2):
  uhe.ail base byH aQY aQ7 q (azc q)
   (axv q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uyx(q H:ℕ)(height:H<=42*q):
  ad0 q+ai1*H<=azc q:=by
 simp only[ad0,ai1,azc]
 omega
def acP(nReg nThree nFinite:ℕ):ℕ:=
 2*(base*GJ+(ae2*nReg+ajA*nThree)+agw*nFinite)-1
theorem ufw{W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5677590)(three:nFinite<=45000)(hv:nThree<=99880)
  (raw:W+2*ae2*nReg<=acP nReg nThree nFinite+ai1*(WF-1048574)):
  W<=aQY:=by
 have k2Q:=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left ai1 (Nat.sub_le_sub_right wf 1048574))
  (acP nReg nThree nFinite))
 have pos:1<=2*(base*GJ+(ae2*nReg+ajA*nThree)+agw*nFinite):=
  (by decide:1<=2*(base*GJ)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold acP at k2Q
 zify [pos] at k2Q three hv ⊢
 norm_num[base,GJ,ae2,ajA,agw,ai1,aQY] at k2Q ⊢
 lia
theorem ufv(W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*ae2*nReg<=acP nReg nThree nFinite+ai1*(WF-1048574))
  (full:nFinite<=fitFinite+45000)(wf:1048574<=WF)
  (gap:G<86001)(rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*ajA*nThree+2*agw*fitFinite+ai1*charge<=lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(GJ:ℤ))<=aQ7:=by
 have sp:1<=2*(base*GJ+(ae2*nReg+ajA*nThree)+agw*nFinite):=by
  simp only[base,GJ,ae2,ajA,agw]
  lia
 unfold acP at raw
 zify [sp,wf] at raw
 simp only[base,GJ,ajA,agw,ai1,aQ7] at raw order ⊢
 lia
open uld (avd co7)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open LA Sc
open ucb BE sY
open MX
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open Ef (tM)
open KW (TB)
open Sf Fa
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I)(marks:Bool:=true):=
 base+(if i∈regular f then ae2 else 0)+(if i∈three f then ajA else 0) +
  (if i∈uhD f then agw else 0)
noncomputable def abw {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I)(marks:Bool:=true):=
 (if i∈regular f then ae2 else 0)+(if i∈uhD f then agw else 0)
noncomputable def W {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(marks:Bool:=true):ℕ:=
 acP (regular f).card (three f).card (uhD f).card
private theorem uxb{J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J)(all:B⊆A)(full: ∀ i,i ∉ A->(i∈F↔i∈M))(many:GJ<=A.card):
  acP R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then ae2 else 0) +
     (if i∈B then ajA else 0)+(if i∈F then agw else 0))
    else 2*((if i∈R then ae2 else 0)+(if i∈M then agw else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then ae2 else 0) +
     (if i∈B then ajA else 0)+(if i∈F then agw else 0))
    else 2*((if i∈R then ae2 else 0)+(if i∈M then agw else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*ae2 else 0) +
    (if i∈B then 2*ajA else 0)+(if i∈F then 2*agw else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=>hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,acP,base,GJ,ae2,ajA,agw]
 dsimp only[GJ] at many
 lia
theorem upI{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az):
  three f⊆Az:=by
 intro i hi
 rw[<- d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem a5z{u₀ u₁:I->K}{q:ℕ}{marks:Bool}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)(many:GJ<=Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*abw f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem aHh(k r t b l:ℕ)(hk:k<=3)
  (eq:UL (1952+r+t+b) k ai1<=l+2*r):
  (2*1952:ℤ)+2*t+2*b+ai1*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[UL,ai1] at eq ⊢<;>lia
theorem bGd{u₀ u₁:I->K}{q:ℕ}{marks:Bool}{f:Model u₀ u₁ q}
  {Az:Finset I}(forced:three f⊆Az)(cap: ∀ i,f.k i<=3)
  (L:I→ℕ)(low: ∀ i,UL (primary f i marks) (f.k i) ai1 <=
   L i+(if i∈regular f then 2*ae2 else 0)):
  (2*base:ℤ)*Az.card+2*ajA*(three f).card +
   2*agw*(Az∩uhD f).card+ai1*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*ajA:ℤ) else 0) +
    (if i∈uhD f then (2*agw:ℤ) else 0)+ai1*(2*(f.k i:ℤ)-1)<=L i:=by
  have h:=aHh (f.k i) (if i∈regular f then ae2 else 0)
   (if i∈three f then ajA else 0) (if i∈uhD f then agw else 0)
   (L i) (cap i) (by simpa only [primary,base,ai1,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,ai1,ae2,ajA,agw,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<- Finset.sum_filter,<- Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <- Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev akX(n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7{n₁ n₂ n₄:ℕ}:akX n₁ n₂ n₄→ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def aQ2{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])
  (s J T H:ℕ)(marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (FC (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (DG.acV 3024 s 1072 J (T+s*H)) +
  Fintype.card (ud2 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306)) +
  Fintype.card (SU wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (TS d)) <
 Fintype.card (SU wY (W f marks) s q T J d.natDegree (TS d)) +
  (∑ i,Fintype.card (FC (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7)
def ajm{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 aQ2 f d ai1 aZk (ad0 q) (mixed q f.F) marks
private theorem enum{J:Type} [DecidableEq J](S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i hi
 exact⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)
  (i:I)(hit:i∈regular f):f.k i=2 /\
   GU (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=3024/\abw f i marks=1072:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact(by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact⟨h.1,h.2,by simp[primary,base,ae2,hit,hn,hs],
  by simp[abw,ae2,hit,hs]⟩
private theorem uyf{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)
  (i:I)(hit:i∈uhD f):abw f i marks=306:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact(ukj.mp ht).2.1
  ·exact(uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[abw,hr,hit,agw]
private theorem uzc{R:Type} [Fintype R](m:R→ℕ)(s J T:ℕ)
  (h: ∀ i,m i=3024):
  (∑ i,Fintype.card (DG.acV (m i) s 1072 J T)) =
   Fintype.card R*Fintype.card (DG.acV 3024 s 1072 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg{u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(hi:i∈aWN f):
  ∃ L:Nu K,L≠0/\Pl L 0 3 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Nu K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain⟨L,n,b,e⟩:=cMd f height i hi
 rw[k] at e
 exact⟨L,n,b,e⟩
theorem uy5{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ)(hs:1<=s)(hH:H<=T)(room:4<=J+s)
  (height:mixed q f.F<=H)(wf:wY-1<=f.WF)(fy8:aQ2 f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q wY+2*ae2*(regular f).card<=W f marks+s*(f.WF-(wY-1)) /\
   (∀ i,UL (primary f i marks) (f.k i) s<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*ae2 else 0)) /\
   ∀ z ∉ E,∀ (P:K[X])(fits:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0 ->
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*abw f i marks) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain⟨r,rmem,ronto⟩:=enum (regular f)
 obtain⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:akX (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:akX (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 (ui7 i) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Nu K)^r*L:=by
  cases i with
  | inl a=>exact⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=>cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain⟨L,n,b,h⟩:=cpe f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact⟨1,by decide,L,n,b,h⟩
   | inl b=>exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (FC (primary f i marks) s q T)) +
    (∑ j,Fintype.card (DG.acV (primary f (r j) marks) s 1072 J (T+s*H))) +
    Fintype.card (ud2 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306)) +
    Fintype.card (SU wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU wY (W f marks) s q T J d.natDegree (TS d)) +
    (∑ i,Fintype.card (FC (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7):=by
  rw[uzc _ s J _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact fy8
 have cover (i:I)(hi:i∈regular f): ∃ j,r j=i/\(1072:ℕ)=ae2:=by
  obtain⟨j,hj⟩:=ronto i hi
  exact⟨j,hj,rfl⟩
 have HO (i:I)(non:abw f i marks≠0):
   (∃ j,r j=i/\1072=abw f i marks)\/(∃ j,e j=i/\306=abw f i marks):=by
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
  ·simp[abw,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,qn,qd,Di,seed,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) ae2 f.k
  (fun i=>primary f i marks) (fun i=>abw f i marks)
  (fun _=>1072) (fun _=>306) er cover HO f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=>exact(uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact(uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact(ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at Di
 exact⟨Q,E,qn,qd,Di,seed,wt,ord,van⟩
noncomputable def uo2 {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(tau h J T:ℕ)(marks:Bool:=true):ℤ:=
 let s:=ai1
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (FC (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (DG.acV 3024 s 1072 J (T+s*H)) +
  Fintype.card (ud2 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306)) +
  a1X wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=a1X wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (FC (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7)
 (rhs:ℤ)-lhs
theorem uzW{u₀ u₁:I->K}{q:ℕ}{marks:Bool}
  (f:Model u₀ u₁ q)(d:K[X][X]):
  ajm f d marks ↔
   0 < uo2 f d.natDegree (TS d) aZk (ad0 q) marks:=by
 unfold ajm aQ2 uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def XK(q T H m k:ℕ):ℤ:=
 (rankKerD m 2472:ℤ)*(T+1)-q*tH m 2472 -
  ((rankKerD (m-k) 2471:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 2471)
def aZe(q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=XK q T H 1952 2
 let a:=XK q T H 1952 1
 2097152*c+(n₀:ℤ)*(XK q T H 1952 0-c)+n₁*(a-c) +
  n₃*(XK q T H 2602 3-c)+nReg*(XK q T H 3024 2-c) +
  nFin*(XK q T H 2258 2-c)+nSh*(XK q T H 2258 1-a)
theorem uzF{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)(T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,XK q T H (primary f i marks) (f.k i)) =
   aZe q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=XK q T H 1952 2
 let a:=XK q T H 1952 1
 have term (i:I):
   XK q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then XK q T H 1952 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then XK q T H 2602 3-c else 0) +
    (if i∈regular f then XK q T H 3024 2-c else 0) +
    (if i∈uiB f then XK q T H 2258 2-c else 0) +
    (if i∈uno f then XK q T H 2258 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=>(by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,agw]
  by_cases sh:i∈uno f
  ·obtain⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,agw]<;>ring
  interval_cases k:f.k i<;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,ae2,ajA]<;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  ahk.ahW,count,aZe]
 rfl
private theorem dxY(q T H m k:ℕ)(height:H<=T)
  (p:q*(2472+2*m)<=T+1)(c:q*(2471+2*(m-k))<=T-H+1):
  (Fintype.card (FC m 2472 q T):ℤ)-Fintype.card (FC (m-k) 2471 q (T-H)) =
   XK q T H m k:=by
 have a:=TB m 2472 q T p
 have b:=TB (m-k) 2471 q (T-H) c
 unfold XK
 zify [height] at a b
 omega
theorem uzG{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(H:ℕ)(height:H<=42*q)(cap: ∀ i,f.k i<=3):
  let T:=ad0 q
  ((∑ i,Fintype.card (FC (primary f i marks) 2472 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (FC (primary f i marks-f.k i) 2471 q (T-H)):ℕ):ℤ) =
   aZe q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have aIp:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ)(hm:m<=12000):
   H<=T/\q*(2472+2*m)<=T+1/\q*(2471+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (FC (primary f i marks) 2472 q T):ℤ) -
   Fintype.card (FC (primary f i marks-f.k i) 2471 q (T-H)) =
   XK q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact dxY q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1))=850068:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(3*(i:ℤ)+8504+5*i+1))=8305114380:=by
 decide+kernel
private theorem uzZ(n T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2472 8504 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Fin n) 2472 8504 T H (fun _=>306) (fun _=>3)) <=
   n*(2550204*((T:ℤ)+1)+8305114380*H):=by
 have single:
   (∑ i:Fin 306,(((ugH 2472 8504 T H i.val).card:ℤ)-(ugN 2472 8504 T H 3 i.val).card)) <=
    2550204*((T:ℤ)+1)+8305114380*H:=by
  have hsum:(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8504+5*(i:ℤ)+1)*H)) =
    2550204*((T:ℤ)+1)+8305114380*H:=by
   have hsplit:(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8504+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(3*(i:ℤ)+8504+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=8504+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2472:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2472 8504 T H (fun _=>306)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((ugH 2472 8504 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2472 8504 T H (fun _=>306) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((ugN 2472 8504 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(1*(i:ℤ)+8504+5*i+1))=8036292870:=by
 decide+kernel
private theorem usb(n T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2472 8504 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Fin n) 2472 8504 T H (fun _=>306) (fun _=>1)) <=
   n*(850068*((T:ℤ)+1)+8036292870*H):=by
 have single:
   (∑ i:Fin 306,(((ugH 2472 8504 T H i.val).card:ℤ)-(ugN 2472 8504 T H 1 i.val).card)) <=
    850068*((T:ℤ)+1)+8036292870*H:=by
  have hsum:(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8504+5*(i:ℤ)+1)*H)) =
    850068*((T:ℤ)+1)+8036292870*H:=by
   have hsplit:(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8504+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(1*(i:ℤ)+8504+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=8504+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2472:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2472 8504 T H (fun _=>306)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((ugH 2472 8504 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2472 8504 T H (fun _=>306) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 306,((ugN 2472 8504 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem aO0(n₁ n₂ n₄ T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 (akX n₁ n₂ n₄) 2472 8504 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (akX n₁ n₂ n₄) 2472 8504 T H (fun _=>306) ui7) <=
   n₁*(2550204*((T:ℤ)+1)+8305114380*H) +
   n₂*(850068*((T:ℤ)+1)+8036292870*H) +
   n₄*(850068*((T:ℤ)+1)+8036292870*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=>rhs;rw[Fintype.card_sigma]
 conv_lhs=>lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[akX,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def OO(n₀ n₁ n₃ E f:ℤ):ℤ:=
 10260241471-2144*(n₀+n₁+E)-844*n₃+612*f
def afL(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=773976545*q
 (W+1)*((T+1)*14916593-q*63421625660-h*2519171528) -
  (T+1)*66502312693253328+q*338160491928490735032+h*19199371708097922610 -
  tau*((T+1)*2519171528-q*18309969604776-h*3114326947880)
def afK(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=773976545*q
 (W-WF+2)*((T-H+1)*14900674-q*63316690366-h*2516116136) -
  (T-H+1)*66392280194469520+q*337398289637993552510+h*19164213125134096774 -
  tau*((T-H+1)*2516116136-q*18276439728024-h*3109291660216)
def aQZ(q H:ℕ)(n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=773976545*q
 let c:=XK q T H 1952 2
 let a:=XK q T H 1952 1
 2097152*c+n₀*(XK q T H 1952 0-c)+n₁*(a-c) +
  n₃*(XK q T H 2602 3-c)+nReg*(XK q T H 3024 2-c) +
  f*(XK q T H 2258 1-a) +
  nReg*3782016*((T:ℤ)+2472*H+1)+f*(2550204*((T:ℤ)+1)+8305114380*H)-r₄*(1700136*((T:ℤ)+1))
def KX(q H h:ℕ)(t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=OO n₀ n₁ n₃ E f
 afL q h W tau-afK q H h W (t+5242874) tau -
  2*aQZ q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def ai0(q:ℕ)(t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(6032+2472)+2472*tau<=OO n₀ n₁ n₃ E f) /\
 (1048575*(6032+2472-5)+2471*tau<=OO n₀ n₁ n₃ E f-(t+5242874)) /\
 0 < KX q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < KX q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ(q H h:ℕ)(hq:q=1\/q=2)
  (_lo:5*q<=H)(hi:H<=42*q)(seed:h+5*q<=H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ)(positive:ai0 q t n₀ n₁ n₃ E f r₄ tau):
  0 < KX q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*KX q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*KX q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*KX q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*KX q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold KX afL afK aQZ XK
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! jR
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) jR
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def an8{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(tau:ℕ)(marks:Bool:=true):Prop:=
 ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (tM f) (uhD f).card (uh6 f).card tau
private theorem uf1(r n₀ n₁ n₃ E f:ℕ)(part:n₀+n₁+n₃+r+E=2097152):
  (acP r n₃ f:ℤ)=OO n₀ n₁ n₃ E f:=by
 have nz:1<=2*(base*GJ+(ae2*r+ajA*n₃)+agw*f):=
  (by decide:1<=2*(base*GJ)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold acP OO
 push_cast [Nat.cast_sub nz]
 norm_num[base,GJ,ae2,ajA,agw]
 lia
private theorem uzg(q W WF tau:ℕ)(n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=OO n₀ n₁ n₃ E f)
  (pass:ai0 q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(6032+2472)+2472*tau<=W/\1048575*(6028+2471)+2471*tau<=W-WF/\WF<=W:=by
 obtain⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact⟨by omega,by omega,by omega⟩
private theorem dyU(q H h:ℕ)(hq:q=1\/q=2)(height:H<=42*q)(bound:h+5*q<=H):
  q*(6032+2472)+h*2472<=ad0 q+1/\q*(6032+2472-5)+h*2471<=ad0 q-H+1/\H<=ad0 q:=by
 rcases hq with rfl | rfl<;>simp only[ad0]<;>omega
private theorem upv(q h W tau:ℕ):
  ag4 1048575 W 2472 q (ad0 q) 6032 tau h 1=afL q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[Vi]
 norm_num[afL,ad0]
private theorem upn(q H h W WF tau:ℕ)(hWF:WF<=W)(hH:H<=ad0 q):
  ag4 1048575 (W-WF) 2471 q (ad0 q-H) 6028 tau h 2 =
   afK q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[VA]
 norm_num[afK,ad0,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+tM f=2097152:=by
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.aUN (Finset.univ:Finset I) f.k cap (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,ahk.ahW,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold tM
 omega
private theorem uzd(W WF:ℤ)(q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ)(part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=OO n₀ n₁ n₃ E f)(tw:WF=t+5242874):
  afL q h W tau-afK q H h W WF tau-2*aQZ q H n₀ n₁ n₃ nReg f r₄ =
   KX q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold KX
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1950 2471=5938112375/\tH 1950 2471=13726304690150:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem umn:
  rankKerD 1951 2471=5944837472/\tH 1951 2471=13745377287656:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem cqh:
  rankKerD 1952 2471=5951566992/\tH 1952 2471=13764468293688:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem bxV:
  rankKerD 1952 2472=5953473120/\tH 1952 2472=13771659479256:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usM:
  rankKerD 3022 2471=15863332087/\tH 3022 2471=47034263175128:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem cqi:
  rankKerD 3024 2472=15891840524/\tH 3024 2472=47145570308102:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usO:
  rankKerD 2602 2472=11310553875/\tH 2602 2472=30600607867976:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usN:
  rankKerD 2599 2471=11277751096/\tH 2599 2471=30486050687234:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem umq:
  rankKerD 2258 2472=8225925612/\tH 2258 2472=20534300062659:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usL:
  rankKerD 2256 2471=8207120072/\tH 2256 2471=20473688712956:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem umr:
  rankKerD 2257 2471=8215245272/\tH 2257 2471=20498912394248:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
attribute [local irreducible] rankKerD tH in
private theorem uzh(q H:ℕ)(hq:q=1\/q=2)(height:H<=42*q):
  let T:=ad0 q
  XK q T H 2258 2-XK q T H 1952 2 +
   (850068*((T:ℤ)+1)+8036292870*H) <=
  XK q T H 2258 1-XK q T H 1952 1 +
   (2550204*((T:ℤ)+1)+8305114380*H):=by
 rcases hq with rfl | rfl<;>
  norm_num[ad0,XK,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,bxV.1,bxV.2,
   umr.1,umr.2]<;>omega
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=by
 let H:=mixed q f.F
 let h:=TS d
 let T:=ad0 q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=tM f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=OO n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H<=42*q:=height
 obtain⟨sT,cT,hT⟩:=dyU q H h hq Hhi seed
 have src:=(ufl 1048575 wt 2472 q T 6032 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2471 q (T-H) 6028 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=aO0 (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (DG.acV 3024 2472 1072 6032 (T+2472*H)):ℤ)
   = 3782016*((T:ℤ)+2472*H+1):=by
  rw[DG.aUG 3024 2472 1072 6032 _ (by decide) (by decide)]
  norm_num[uf4.cbS,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply(uzW f d).mpr
 unfold uo2
 simp only[ai1,aZk,show wY=1048575 from rfl,
  show 2472-1=2471 by decide,show 6032-4=6028 by decide,
  show 6032+2472=8504 by decide,Nat.cast_add,Nat.cast_mul]
 unfold aQZ at positive
 unfold aZe at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,ad0] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,ad0] at deepBound
 rw[drS,Nat.cast_add] at positive
 rw[rr]
 rw[dr5,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def uos(q:ℕ)(corner:Fin 3)(t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 KX q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD tH in
theorem ux3(q:ℕ)(hq:q=1\/q=2)(corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0<=n₀)(hn1:0<=n₁)(hn3:0<=n₃)(hE:0<=E)(htau:0<=tau)
  (hf:0<=f)(hr:0<=r₄)(hfail:uos q corner t n₀ n₁ n₃ E f r₄ tau<=0):
  -1077839556736+4000000*t+7150958*n₀+3537950*n₁-3881743*n₃-820233*tau+148138*f+912788*r₄-72684*E<=0:=by
 rcases hq with rfl | rfl<;>fin_cases corner<;>
  norm_num[KX,afL,afK,OO,aQZ,XK,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,cqh.1,cqh.2,
   bxV.1,bxV.2,usM.1,usM.2,cqi.1,cqi.2,
   usO.1,usO.2,usN.1,usN.2] at hfail<;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr]
private theorem bQC(q:ℕ)(hq:q=1\/q=2)(corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}(hn0:0<=n₀)(hn1:0<=n₁)(hn3:0<=n₃)(hE:0<=E)
  (htau:0<=tau)(hf:0<=f)(hr:0<=r₄)
  (rf78:r₄<=f)(tauCap:tau<=434716)(fCap:f<=45000)
  (sumCap:n₀+n₁<=268840)(extCap:E+3*n₃<=299640)
  (hh:4111615*262144+10000000+820237*tau<=4000000*t+7150967*n₀+3537957*n₁-3881737*n₃+148104*f+912789*r₄-72677*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! jR
 have hc:=ux3 q hq corner hn0 hn1 hn3 hE htau hf hr jR
 linarith only[hc,hh,htau,hf,hr,hE,hn0,hn1,hn3,tauCap,fCap,sumCap,extCap,rf78]
theorem uxc(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t)(hthi:t<=434716)
  (hn0:0<=n₀)(hn1:0<=n₁)(hn3:0<=n₃)(hE:0<=E)(htau0:0<=tau)
  (h1:t+2*(n₀+n₁)<=537680)(hEn3:E+n₃<=299640)(htau_le:tau<=t)
  (hf:0<=f)(hr:0<=r₄)(hr_le:r₄<=f)
  (nzc:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(ev47:E+3*n₃<=299640)
  (sh69:1000*t+1278*(2*n₀+n₁)<=319555000+1210*n₃)(fCap:f<=45000)
  (short72:tau<=266792)
  (hineq:4111615*262144+10000000+820237*tau<=4000000*t+7150967*n₀+3537957*n₁-3881737*n₃+148104*f+912789*r₄-72677*E):
  ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold ai0
 refine⟨?_,?_,?_⟩
 ·unfold OO;lia
 ·unfold OO;lia
 ·have sx:n₀+n₁<=268840:=by clear*-ht0 h1;omega
  exact⟨bQC q hq 0 hn0 hn1 hn3 hE htau0 hf hr hr_le (htau_le.trans hthi) fCap sx ev47 hineq,
   bQC q hq 1 hn0 hn1 hn3 hE htau0 hf hr hr_le (htau_le.trans hthi) fCap sx ev47 hineq,
   bQC q hq 2 hn0 hn1 hn3 hE htau0 hf hr hr_le (htau_le.trans hthi) fCap sx ev47 hineq⟩
private theorem uzL{u₀ u₁:I->K}{q:ℕ}(_f:Model u₀ u₁ q):
  2097152*(42*q)+axv q <=
   5940000000000000000*q-500000000*q-acI q-acH q:=by
 unfold acI acH
 simp only[axv]
 omega
private theorem uxt{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5677590)
  (height:mixed q f.F<=42*q)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:tM f+3*(three f).card<=299640)
  (smallOnes:count f.k 1<=262535)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-acI q-acH q):=by
 have many: ∀ z∈S,GJ<=(Az z).card:=by
  intro z hz
  obtain⟨d⟩:=native z hz
  exact(by decide:GJ<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<=ad0 q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  ai1 aZk (ad0 q) H (by decide) hT (by decide) le_rfl wf fy8
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':tG Q' wY<=aQY:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=azc q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K)(hz:z∈S)(he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain⟨d⟩:=native z hz
  have pd:(P z).natDegree<=wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- d.message,<- d.aed]
   unfold lY.kA.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (a5z (marks:=marks) d (many z hz))
 have deficit' (z:K)(hz:z∈S):
   (tG Q' wY:ℤ) -
    (∑ i∈Az z,(Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<=aQ7:=by
  obtain⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f⊆Az z:=upI d
  have eq:(uhD f).card<=(Az z∩uhD f).card+45000:=by omega
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (bGd (marks:=marks) forced cap
    (fun i=>Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(GJ:ℤ)<=(ubx.A:ℤ):=by decide
  have dLU:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,dLU]
 have ticket:adN u₀ u₁ q (S \ E') P Az (axv q):=
  adN.lineOrder Q' base byH (azc q) aQY aQ7 (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
 refine⟨E',1,fun _=>S \ E',fun _=>axv q,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact(Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.dhn
end
section UnitBetaBase60
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ubl lY lY.kA u1R
open ubQ Fl Hv VE
open ujA sY
open BetaKernel.aBJ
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
private theorem nTs(k:ℕ)(a H ρ τ yₙ θ γ m p:ℤ)
  (an:0<=a)(Hn: -1<=H)(Hhigh:2<=k->0<=H)(τn:0<=τ)
  (yn:yₙ=(if 0<τ then 1 else 0))(det:γ=a+2*ρ)
  (p_lower:m+ufX k<=2*p)
  (w_lower:5*m+uhx k<=2*θ)
  (tri:min (θ-m) p<=1+γ)
  (unique:a+3+yₙ+4*ρ-8*τ<a-4*m ->
   a+3+yₙ+4*ρ-8*τ<1+H-2*m ->
   ufX k<=a+3+yₙ+4*ρ-8*τ):
  (1<=k->0<=γ)/\-1<=γ/\(0<=m->m<=2*γ+2-ufX k):=by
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
 refine⟨?_, ?_,nonneg_m⟩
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
private theorem nUa{m c p θ γ:ℤ}(hp:m+c<=2*p)(ht:min (θ-m) p<=1+γ):
  min ((m+c+1)/2) (θ-m)<=1+γ:=by
 omega
theorem cpD{D:kA}{S:pX D}
  {p q r:Fld[X]}(B:alJ S p q r)(i:I)(small:D.k i<=4)
  (bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  ∃ liftY:Fld[X],liftY.derivative=0/\(X-C x)^8∣liftY-C (D.y i) /\
   Ec S+ji liftY≠0 /\
   aOI (D.k i) ((D.gj 2).rootMultiplicity x)
    (ord x (ji (D.gj 1)/ji jF))
    (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x)
    (q.rootMultiplicity x) (ord x B.rootK) (-ord x (Ec S+ji liftY)) /\
   (D.k i=3->2<=ord x (ji (D.gj 1)/ji jF)) /\
   (D.k i=3->((D.gj 2).rootMultiplicity x:ℤ)=1 ->
    0 <=-ord x (Ec S+ji liftY) ->
    -ord x (Ec S+ji liftY)<=2*ord x B.rootK-5) /\
   20*(-ord x B.R)<=7*((D.gj 2).rootMultiplicity x:ℤ)+16*(B.d.rootMultiplicity x:ℤ)+20 /\
   (12*(-ord x B.R)<=4*((D.gj 2).rootMultiplicity x:ℤ)+9 \/
    20*(-ord x B.R)+3*ord x (ji (D.gj 1)/ji jF)<=
     7*((D.gj 2).rootMultiplicity x:ℤ)+16*(B.d.rootMultiplicity x:ℤ)+10):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let M:=jF
 let k:=D.k i
 let δ:=S.p.comp (X^2)
 have nz (P:Fld[X])(hn:P≠0):ji P≠0:=
  fun y=>hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
 have an:=D.GV
 have md:=ue4.1
 have lc:=ue4.2.1
 have mder:M.derivative≠0:=by rw[md];exact C_ne_zero.mpr lc
 have mn:M≠0:=fun y=>mder (by rw[y,derivative_zero])
 have mOrder:M.rootMultiplicity x=1:=by
  have h:=(rootMultiplicity_pos mn).mpr (ujw i)
  have u:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x mder
  rw[md,rootMultiplicity_C] at u
  change 0<M.rootMultiplicity x at h
  clear*-u h;omega
 have ordM:ord x (ji M)=1:=by rw[ord_algebraMap,mOrder,Nat.cast_one]
 let v:=Ec S
 obtain⟨liftY,flat,jets,Ve,he,pne,rne⟩:=eeH x (D.y i)
  (ji a) (ji b) (ji c) (ji p) (ji q) (ji r) v
  (nz _ an) (nz _ qn)
 let V:=v+ji liftY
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
  he (by simpa only [hf,map_add,map_mul,map_pow,map_zero] using congrArg ji y)
 have pn:P≠0:=fun y=>
  pne (by simpa only [P,map_add,map_mul,map_zero] using congrArg ji y)
 have rn:rr≠0:=fun y=>
  rne (by simpa only [rr,map_add,map_mul,map_pow,map_zero] using congrArg ji y)
 have dn:δ≠0:=fun y=>S.hp ((uhb _).mp y)
 have Vq:V=ji U/ji δ:=by
  have:=nz _ dn
  unfold V U v Ec
  simp only[map_add,map_mul]
  change ji S.R/ji δ+ji liftY=_
  field_simp
 have un:U≠0:=fun y=>Ve (by rw[Vq,y,map_zero,zero_div])
 obtain⟨cp,cr⟩:=fuc S i small p q r liftY flat jets un p2 q2 r2 pn rn
 let m:= -ord x V
 let aa:=(a.rootMultiplicity x:ℤ)
 let H:=ord x (ji b/ji M)
 let ρ:=ord x B.R
 let τ:=(B.d.rootMultiplicity x:ℤ)
 let yₙ:=(B.source.rootMultiplicity x:ℤ)
 let θ:=(q.rootMultiplicity x:ℤ)
 let γ:=ord x B.rootK
 have Hform:H=(b.rootMultiplicity x:ℤ)-1:=by
  unfold H
  rw[uo4 x bn mn,mOrder,Nat.cast_one]
 have hC:=(le_rootMultiplicity_iff hn).mpr (djb i small liftY jets)
 have hB:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 change 2*k-1<=h.rootMultiplicity x at hC
 change 2*k-3<=b.rootMultiplicity x at hB
 have Hhigh:2<=k->0<=H:=by rw[Hform];clear*-hB;omega
 have Hthree:k=3->2<=H:=by rw[Hform];clear*-hB;omega
 have c0:ufX k<=(h.rootMultiplicity x:ℤ):=by
  unfold ufX
  clear*-hC;split_ifs<;>omega
 have rform:ji rr=ji q*V^2:=by
  simp only[rr,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[B.centre]
  dsimp only[v]
  ring
 have ordR:=congrArg (ord x) rform
 rw[ord_algebraMap,sC _ (nz _ qn) (pow_ne_zero 2 Ve),tI _ Ve,ord_algebraMap] at ordR
 have ordR':(rr.rootMultiplicity x:ℤ)=θ-2*m:=by
  rw[ordR]
  dsimp only[θ,m]
  ring
 have cp':min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4)) <=
   2*(P.rootMultiplicity x:ℤ)-m:=by
  change min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4)) <=
   2*(P.rootMultiplicity x:ℤ)+ord x V at cp
  dsimp only[m];clear*-cp;omega
 have cr':min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2))<=2*θ-5*m:=by
  change min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2)) <=
   2*(rr.rootMultiplicity x:ℤ)+ord x V at cr
  rw[ordR'] at cr
  dsimp only[m] at cr ⊢
  clear*-cr;omega
 have pContact:m+ufX k<=2*(P.rootMultiplicity x:ℤ):=by
  unfold ufX
  clear*-cp' hC;split_ifs<;>omega
 have rContact:5*m+uhx k<=2*θ:=by
  unfold uhx
  clear*-cr' hC hB;split_ifs<;>omega
 have shiftDet:(ji P)^2+ji q*ji rr=(ji M)^2*B.rootK^2:=by
  simp only[P,rr,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination B.determinant +
   CharTwo.two_eq_zero (R:=E)*(ji q)^2*(ji liftY)^2
 have knLine:ji q*V+ji P=ji M*B.rootK:=by
  rw[rform] at shiftDet
  have eq:(ji q*V+ji P)^2=(ji M*B.rootK)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   linear_combination shiftDet
  exact(sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z=>z.trans (CharTwo.neg_eq _))
 have tri:=(u44 x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
  (mul_ne_zero (nz _ mn) B.rootK_ne) knLine).1
 rw[sC _ (nz _ qn) Ve,sC _ (nz _ mn) B.rootK_ne,ordM,
  ord_algebraMap,ord_algebraMap] at tri
 have tri':min (θ-m) (P.rootMultiplicity x:ℤ)<=1+γ:=by
  dsimp only[θ,m,γ]
  clear*-tri;omega
 have k3Pole:k=3->aa=1->0<=m->m<=2*γ-5:=by
  intro hk ha hm
  have hC5:(5:ℤ)<=(h.rootMultiplicity x:ℤ):=by clear*-hk hC;omega
  have hB3:(3:ℤ)<=(b.rootMultiplicity x:ℤ):=by clear*-hk hB;omega
  have hp7:m+7<=2*(P.rootMultiplicity x:ℤ):=by clear*-cp' hC5 ha hk;omega
  have hr9:5*m+9<=2*θ:=by clear*-cr' hB3 hC5 hk;omega
  clear*-tri' hp7 hr9 hm;omega
 obtain⟨gc,gc4,rootForm⟩:=B.rootK_form
 have gcne:gc≠0:=fun z=>lc (by rw[<- gc4,z,zero_pow (by decide)])
 have gammaEq:γ=aa+2*ρ:=by
  unfold γ
  rw[rootForm,
   sC _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.am0)),
   tI _ (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.am0),
   sC _ (nz _ (C_ne_zero.mpr gcne)) B.am0,
   ord_algebraMap,ord_algebraMap,rootMultiplicity_C]
  simp only[aa,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
 have srcEq:yₙ=(if 0<τ then 1 else 0):=by
  have cl:=dhA M B.d B.e B.source (jF.coeff 1) lc B.coprime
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
   rw[y₀,ite_eq_right (by clear*-t0;omega)]
 have srcNe:B.source≠0:=by
  intro z
  have d:=B.source_derivative
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.e_ne) d.symm
 let f₁:=Hj (St D)/(ji B.e)^4
 have f₁n:f₁≠0:=div_ne_zero B.odd_ne (pow_ne_zero 4 (nz _ B.e_ne))
 have f₁ord:=congrArg (ord x) B.wronskian_form
 change ord x (ji q)=ord x (f₁*(ji B.d)^4) at f₁ord
 rw[sC _ f₁n (pow_ne_zero 4 (nz _ B.d_ne)),tI _ (nz _ B.d_ne),
  ord_algebraMap,ord_algebraMap] at f₁ord
 have fb:St D=ji a*(ji b/ji M):=by
  unfold St a b M
  rw[map_mul,mul_div_assoc]
 have ff:=congrArg (ord x) B.coefficient_form
 change ord x (ji (C (jF.coeff 1))*St D) =
  ord x (f₁^2*ji B.source) at ff
 rw[fb,sC _ (nz _ (C_ne_zero.mpr lc)) (mul_ne_zero (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn))),
  sC _ (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn)),sC _ (pow_ne_zero 2 f₁n) (nz _ srcNe),
  tI _ f₁n,ord_algebraMap,rootMultiplicity_C,ord_algebraMap,ord_algebraMap] at ff
 have orderSum:2*θ=aa+H-yₙ+8*τ:=by
  norm_num only [Nat.cast_ofNat] at f₁ord ff
  change θ=ord x f₁+4*τ at f₁ord
  change 0+(aa+H)=2*ord x f₁+yₙ at ff
  clear*-ff f₁ord;omega
 let A₁:=ji a*V^4
 let A₂:=ji b*V^2
 let A₃:=ji a*(ji M)^3*ji B.source*B.R^4/(ji B.d)^8
 have A₁n:A₁≠0:=mul_ne_zero (nz _ an) (pow_ne_zero 4 Ve)
 have A₂n:A₂≠0:=mul_ne_zero (nz _ bn) (pow_ne_zero 2 Ve)
 have A₃n:A₃≠0:=div_ne_zero
  (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
   (pow_ne_zero 4 B.am0))
  (pow_ne_zero 8 (nz _ B.d_ne))
 have sum:ji h=A₁+A₂+A₃:=by
  simp only[hf,map_add,map_mul,map_pow]
  rw[B.quartic_value]
  unfold A₁ A₂ A₃
  rw[show V^4=v^4+(ji liftY)^4 from add_pow_char_pow v (ji liftY) 2 2,
   show V^2=v^2+(ji liftY)^2 from add_pow_char v (ji liftY) 2]
  dsimp only[a,b,M,v]
  ring
 have aone:ord x A₁=aa-4*m:=by
  unfold A₁
  rw[sC _ (nz _ an) (pow_ne_zero 4 Ve),tI _ Ve,ord_algebraMap]
  dsimp only[aa,m]
  ring
 have atwo:ord x A₂=1+H-2*m:=by
  unfold A₂
  rw[sC _ (nz _ bn) (pow_ne_zero 2 Ve),tI _ Ve,ord_algebraMap,Hform]
  dsimp only[m]
  ring
 have athree:ord x A₃=aa+3+yₙ+4*ρ-8*τ:=by
  unfold A₃
  rw[Xq _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn)))
    (nz _ srcNe)) (pow_ne_zero 4 B.am0)) (pow_ne_zero 8 (nz _ B.d_ne)),
   sC _ (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
    (pow_ne_zero 4 B.am0),
   sC _ (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe),
   sC _ (nz _ an) (pow_ne_zero 3 (nz _ mn)),
   tI _ (nz _ mn),tI _ B.am0,tI _ (nz _ B.d_ne),
   ordM,ord_algebraMap,ord_algebraMap,ord_algebraMap]
  dsimp only[aa,yₙ,ρ,τ]
  ring
 have low (u:ℤ)(low:u91 u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)):
   ord x (ji h)=u:=by
  rw[<- aone,<- atwo,<- athree] at low
  rcases low with ⟨rfl,e₁,e₂⟩ | ⟨rfl,e₁,e₂⟩ | ⟨rfl,e₁,e₂⟩
  ·rw[sum,u2Z x A₁n A₂n A₃n e₁ e₂]
  ·rw[sum,add_comm A₁ A₂,u2Z x A₂n A₁n A₃n e₁ e₂]
  ·rw[sum,show A₁+A₂+A₃=A₃+A₁+A₂ by ring,u2Z x A₃n A₁n A₂n e₁ e₂]
 have deriv (P:Fld[X])(Pn:P≠0)(n:ℕ)(divides:(X-C x)^n*δ∣(P*U).derivative)
   (odd:(ord x (ji P*V)) % 2=1):(n:ℤ)<=ord x (ji P*V)-1:=by
  have der:=uq2 x (mul_ne_zero (nz _ Pn) Ve) odd
  have f:ji P*V=ji (P*U)/ji δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[f] at der ⊢
  have cb:=u8Q x (P*U) δ dn (uif _) n divides
  exact cb.elim (fun z=>(der.1 z).elim) (fun le=>by rw[der.2] at le;exact le)
 obtain⟨dc,db,da⟩:=u0q S i small liftY flat jets
 have unique (u:ℤ)(least:u91 u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)):
   ufX k<=u/\((u-m) % 2=1->(uz6 k:ℤ)<=u-m-1):=by
  have mu:=low u least
  refine⟨by rw[ord_algebraMap] at mu;clear*-mu c0;omega, ?_⟩
  intro odd
  have prod:=sC x (nz _ hn) Ve
  rw[mu] at prod
  have prod':ord x (ji h*V)=u-m:=by
   rw[prod];dsimp only[m];ring
  have nle:uz6 k<=2*k:=by unfold uz6;clear*-k;split_ifs<;>omega
  have cb:=deriv h hn (uz6 k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
   (by rw[prod'];exact odd)
  rw[prod'] at cb
  exact cb
 have aVOrder:ord x (ji a*V)=aa-m:=by
  rw[sC x (nz _ an) Ve,ord_algebraMap];dsimp only[aa,m];ring
 have bVOrder:ord x (ji b*V)=1+H-m:=by
  rw[sC x (nz _ bn) Ve,ord_algebraMap,Hform];dsimp only[m];ring
 have ap:aa-m<0->(aa-m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(aa-m) % 2=1:=by clear*-contra;omega
  have hh:=deriv a an (2*k-4) da (by rw[aVOrder];exact odd)
  rw[aVOrder] at hh;clear*-lt hh;omega
 have bp:1+H-m<0->(1+H-m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(1+H-m) % 2=1:=by clear*-contra;omega
  have hh:=deriv b bn (2*k-2) db (by rw[bVOrder];exact odd)
  rw[bVOrder] at hh;clear*-lt hh;omega
 have bh:2<=k->(1+H-m) % 2=1->2<=H-m:=by
  intro hi odd
  have hh:=deriv b bn (2*k-2) db (by rw[bVOrder];exact odd)
  rw[bVOrder] at hh;clear*-hi hh;omega
 have aaNon:0<=aa:=Int.natCast_nonneg _
 have τNon:0<=τ:=Int.natCast_nonneg _
 have θNon:0<=θ:=Int.natCast_nonneg _
 have hlo: -1<=H:=by rw[Hform];clear*-Hform;omega
 have aoM:=nTs k aa H ρ τ yₙ θ γ m (P.rootMultiplicity x)
  aaNon hlo Hhigh τNon srcEq gammaEq pContact rContact tri'
  (fun h₁ h₂=>(unique _ (Or.inr (Or.inr ⟨rfl,h₁,h₂⟩))).1)
 have signed:min ((m+ufX k+1)/2) (θ-m)<=1+γ:=
  nUa pContact tri'
 have source:ji B.source=ji M*(ji B.e)^8+(ji B.d)^8:=by
  simpa only [M,map_add,map_mul,map_pow] using congrArg ji B.source_form
 have full:ji h=ji a*V^4+ji b*V^2 +
   ji a*(ji M)^3*(ji M*(ji B.e)^8+(ji B.d)^8) *
    B.R^4/(ji B.d)^8:=by
  simpa only [A₁,A₂,A₃,source] using sum
 have co:ufX k<=ord x (ji h):=by rw[ord_algebraMap];exact c0
 have whole72:12*(-ρ)<=4*aa+9\/20*(-ρ)+3*H<=7*aa+16*τ+10:=by
  have yo:0<=yₙ:=Int.natCast_nonneg _
  have wr:5*(-ord x V)+(uhx k-8*τ)<=ord x (ji a)+ord x (ji b)-1:=by
   rw[ord_algebraMap,ord_algebraMap]
   change 5*m+(uhx k-8*τ)<=aa+(b.rootMultiplicity x:ℤ)-1
   clear*-Hform rContact yo orderSum;omega
  have both:=fmu x (ji a) (ji b) (ji h) V
   (ji M) (ji B.d) (ji B.e) B.R (ufX k) (uhx k-8*τ)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.am0 ordM co full wr
  rw[ord_algebraMap,ord_algebraMap] at both
  change 4*(-ρ)+ufX k-3<=aa \/
   20*(-ρ)<=7*aa-3*((b.rootMultiplicity x:ℤ)-1)+10-2*(uhx k-8*τ) at both
  rw[<- Hform] at both
  unfold ufX uhx at both
  clear*-both aaNon
  split_ifs at both<;>omega
 have poleBound (OY:ρ<0):20*(-ρ)<=7*aa+uqe k+16*τ:=by
  have yo:0<=yₙ:=Int.natCast_nonneg _
  have wr:5*(-ord x V)+(uhx k-8*τ)<=ord x (ji a)+ord x (ji b)-1:=by
   rw[ord_algebraMap,ord_algebraMap]
   change 5*m+(uhx k-8*τ)<=aa+(b.rootMultiplicity x:ℤ)-1
   clear*-Hform rContact yo orderSum;omega
  have both:=fmu x (ji a) (ji b) (ji h) V
   (ji M) (ji B.d) (ji B.e) B.R (ufX k) (uhx k-8*τ)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.am0 ordM co full wr
  rw[ord_algebraMap,ord_algebraMap] at both
  change 4*(-ρ)+ufX k-3<=aa \/
   20*(-ρ)<=7*aa-3*((b.rootMultiplicity x:ℤ)-1)+10-2*(uhx k-8*τ) at both
  rw[<- Hform] at both
  unfold ufX uhx at both
  unfold uqe
  split_ifs at both ⊢ with high one
  ·have:=Hhigh high;clear*-this aaNon OY both τNon;omega
  ·clear*-hlo aaNon OY both τNon;omega
  ·clear*-hlo aaNon OY both τNon;omega
 have offRoot (order0:τ=0)(OY:ρ<0):20*(-ρ)<=7*aa+uqe k:=by
  simpa only[order0,mul_zero,add_zero] using poleBound OY
 have allRoot:20*(-ρ)<=7*aa+16*τ+20:=by
  by_cases p:ρ<0
  ·have b:=poleBound p
   have h:uqe k<=20:=by unfold uqe;split_ifs<;>decide
   clear*-h b;omega
  clear*-p aaNon τNon;omega
 exact⟨liftY,flat,jets,Ve,
  ⟨aaNon,hlo,Hhigh,τNon,srcEq,θNon,orderSum,gammaEq,
   aoM.1,aoM.2.1,aoM.2.2,signed,rContact,ap,bp,bh,unique,offRoot⟩,
  Hthree,k3Pole,allRoot,whole72⟩
theorem l1c{k:ℕ}{a H ρ τ yₙ θ γ m:ℤ}
  (B:aOI k a H ρ τ yₙ θ γ m)(hk:k<=3)
  (hk3_pos:k=3->a=1/\0<ρ)
  (hk3_H:k=3->2<=H)
  (hk3_pole:k=3->a=1->0<=m->m<=2*γ-5):
  0<=bmj k a ρ τ /\
  (k=0->1<=bmj k a ρ τ) /\
  (k=3->6<=bmj k a ρ τ) /\
  (τ=0->a % 2=1->1<=bmj k a ρ τ):=by
 have ha:=B.leading_nonnegative
 have hH:=B.middle_lower
 have hτ:=B.numerator_order
 have hy:=B.source_order
 have hθ:=B.wronskian_order
 have hγ:=B.determinant_order
 have hw:=B.middle_wronskian_contact
 unfold bmj arb u6J
 by_cases hτ0:τ=0
 ·subst hτ0
  have hy0:yₙ=0:=by simpa using hy
  interval_cases k
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[uqe] at hp
    by_cases ha5:5<=a
    ·lia
    ·interval_cases a<;>lia
   ·lia
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[uqe] at hp
    by_cases ha5:5<=a
    ·lia
    ·interval_cases a<;>lia
   ·lia
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[uqe] at hp
    by_cases ha5:5<=a
    ·lia
    ·interval_cases a<;>lia
   ·lia
  ·obtain⟨ha1,hρp⟩:=hk3_pos rfl
   lia
 ·have hτp:0<τ:=by lia
  have hy1:yₙ=1:=by rw[hy,ite_eq_left hτp]
  have halt:=B.caK
  rw[hy1] at halt hθ
  interval_cases k
  ·norm_num[ufX,uhx] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0<=m
    ·have hp:=B.plane_pole hm
     norm_num[ufX] at hp
     lia
    ·lia
   ·lia
   ·lia
  ·norm_num[ufX,uhx] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0<=m
    ·have hp:=B.plane_pole hm
     norm_num[ufX] at hp
     lia
    ·lia
   ·lia
   ·lia
  ·have hH0:0<=H:=B.middle_high (by omega)
   norm_num[ufX,uhx] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0<=m
    ·have hp:=B.plane_pole hm
     norm_num[ufX] at hp
     lia
    ·lia
   ·lia
   ·lia
  ·obtain⟨ha1,hρp⟩:=hk3_pos rfl
   have hH2:2<=H:=hk3_H rfl
   norm_num[ufX,uhx] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0<=m
    ·have hp:=hk3_pole rfl ha1 hm
     lia
    ·lia
   ·lia
   ·lia
theorem l1a{a H ρ τ yₙ θ γ m:ℤ}
  (B:bg4 a H ρ τ yₙ θ γ m)
  (hpole:τ=0→ρ<0->bNJ a H ρ yₙ):
  0<=arb a ρ τ /\
  (τ=0->a % 2=1->1<=arb a ρ τ) /\
  (0<τ->arb a ρ τ=0->a % 2=1→ρ <=-2/\7<=a/\(4∣τ->19<=a)):=by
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
 have halt:=B.minimum_alternative
 unfold arb
 by_cases hτ0:τ=0
 ·subst hτ0
  refine⟨?_, ?_,fun h=>by lia⟩
  ·by_cases hρ:ρ<0
   ·rcases hpole rfl hρ with h1 | ⟨_,h2⟩ | ⟨_,h3⟩<;>lia
   ·lia
  ·intro _ hodd
   by_cases hρ:ρ<0
   ·rcases hpole rfl hρ with h1 | ⟨_,h2⟩ | ⟨_,h3⟩<;>lia
   ·lia
 ·have hτp:0<τ:=by lia
  have hy0:yₙ=0:=B.source_unit_at_denominator_root hτp
  rw[hy0] at hθ halt
  have hD0:0<=8*a+20*ρ-8*τ:=by
   rcases halt with h1 | h2 | h3<;>lia
  refine⟨hD0,fun h=>by lia, ?_⟩
  intro _ heq hodd
  have hcase1:2*τ-ρ<=m:=by
   rcases halt with h1 | h2 | h3
   ·exact h1
   ·lia
   ·lia
  have hm_eq:m=2*a+4*ρ:=by lia
  have ha_ge:m+1<=a:=by
   by_contra! hlt
   have hne:a≠m:=by lia
   have hpar:=B.leading_parity (by omega)
   lia
  have hρ_le:ρ <=-2:=by lia
  have ha7:7<=a:=by lia
  refine⟨hρ_le,ha7, ?_⟩
  rintro⟨q,hq⟩
  by_cases hρ6:ρ <=-6
  ·lia
  ·interval_cases ρ<;>lia
abbrev aEP(D:kA):ℤ:=(D.W_F:ℤ)-5242874
private theorem nVo{D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r)(G:aJM D p q r)
  (p0:S.P0=0)(m21:S.M21≠0):
  let kd:=cLH S p0 m21
  1048576+(u90 data:ℚ)+4*data.e.natDegree =
   5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree /\
  ((D.gj 2).natDegree:ℚ)+2*(jO data.R:ℚ) =
   S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree-2097152:=by
 have w:=l5k data p0 m21 G.qNonzero G.pSquare G.qSquare G.rSquare
 dsimp only at w ⊢
 rw[ujX,show 2*S.p.natDegree/2=S.p.natDegree by omega,<- S.lfw] at w
 have qI:(q.natDegree:ℤ)=1048576+u90 data+4*data.e.natDegree:=data.degree_wronskian
 have qQ:=congrArg (fun x:ℤ=>(x:ℚ)) qI
 have qL:(q.natDegree:ℚ)+2*S.D1.natDegree =
   5*(S.p.natDegree:ℚ)+(cLH S p0 m21).K1.natDegree +
    (cLH S p0 m21).Lam1.natDegree:=by exact_mod_cast w.1
 have rL:=congrArg (fun x:ℤ=>(x:ℚ)) w.2
 have rQ:=congrArg (fun x:ℤ=>(x:ℚ)) data.iof
 push_cast at qQ rL rQ
 exact⟨by linarith only[qQ,qL],by linarith only[rQ,rL]⟩
theorem dr9{D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r)(G:aJM D p q r)
  (p0:S.P0=0)(m21:S.M21≠0):
  8*((D.gj 2).natDegree:ℤ)+20*jO data.R +
   (data.source.natDegree:ℤ)-8*(data.e.natDegree:ℤ)<=8*aEP D-24 /\
  ((D.gj 2).natDegree:ℤ)<=aEP D:=by
 let kd:=cLH S p0 m21
 obtain⟨hlink1,hlink2⟩:=nVo data G p0 m21
 have hcsInt:=data.ek3 G.middle
 have hcsQ:((D.gj 2).natDegree:ℚ)+(D.gj 1).natDegree-2097152 =
   2*(u90 data:ℚ)+data.source.natDegree:=by
  have:=congrArg (fun x:ℤ=>(x:ℚ)) hcsInt
  push_cast at this
  exact this
 have hg1Q:((D.gj 1).natDegree:ℚ)=2*(kd.K1.natDegree:ℚ)+kd.g2t.natDegree:=by
  exact_mod_cast kd.l4O
 have hResY_eqQ:(D.ResY.natDegree:ℚ) =
   4*(S.D1.natDegree:ℚ)+8*(kd.Lam1.natDegree:ℚ) +
    10*(kd.M0s.natDegree:ℚ)+kd.g2t.natDegree:=by
  exact_mod_cast kd.l4K
 have h5:5*wY<=D.W_F+1:=by
  have h:=D.hWF_lo
  change 5242875<=D.W_F+1 at h
  norm_num[wY]
  omega
 have tV:20*wY<=8*D.W_F:=by
  norm_num[wY] at h5 ⊢
  omega
 have hResY_hiZ:(D.ResY.natDegree:ℤ)<=8*(D.W_F:ℤ)-20*(wY:ℤ)+4+((D.gj 2).natDegree:ℤ):=by
  have h:=(Nat.cast_le (α:=ℤ)).mpr D.di5
  simp only[Nat.cast_add,Nat.cast_sub tV,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h
 have hResY_hiQ:(D.ResY.natDegree:ℚ)<=8*(D.W_F:ℚ)-20971500+4+((D.gj 2).natDegree:ℚ):=by
  have:=(Int.cast_le (R:=ℚ)).mpr hResY_hiZ
  push_cast [show wY=1048575 by rfl] at this
  exact this
 have hUQ:8*((D.gj 2).natDegree:ℚ)+20*(jO data.R:ℚ) +
   (data.source.natDegree:ℚ)-8*(data.e.natDegree:ℚ) <=
   8*((D.W_F:ℚ)-5242874)-24:=by
  change 1048576+(u90 data:ℚ)+4*data.e.natDegree =
   5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree at hlink1
  change ((D.gj 2).natDegree:ℚ)+2*(jO data.R:ℚ) =
   S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree-2097152 at hlink2
  linarith only[hlink1,hlink2,hcsQ,hg1Q,hResY_eqQ,hResY_hiQ]
 have hU:8*((D.gj 2).natDegree:ℤ)+20*jO data.R +
   (data.source.natDegree:ℤ)-8*(data.e.natDegree:ℤ)<=8*aEP D-24:=by
  unfold aEP
  exact_mod_cast hUQ
 have hα:((D.gj 2).natDegree:ℤ)<=aEP D:=by
  have h:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5*1048575 at h
  unfold aEP
  have hlo:5242875<=D.W_F+1:=D.hWF_lo
  omega
 exact⟨hU,hα⟩
noncomputable def uoo {D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r):Finset L:=
 (Finset.univ:Finset I).map uh4 ∪
 a5p data ∪
 ((D.gj 2).map jK).roots.toFinset ∪
 ((data.source.map jK).roots.toFinset∪(q.map jK).roots.toFinset) ∪
 (ratModel (extend jK data.R)).num.roots.toFinset ∪
 (ratModel (extend jK data.R)).denom.roots.toFinset
theorem b90{D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r):
  let s:=uoo data
  (∑ x∈s,ajn D x)=((D.gj 2).natDegree:ℤ) /\
  (∑ x∈s,axB data x)=jO data.R /\
  (∑ x∈s,agn data x)=262144+(data.e.natDegree:ℤ) /\
  (∑ x∈s,amX data x)=(data.source.natDegree:ℤ) /\
  (∑ x∈s,ajn D x % 2)=((denominator (D.gj 2)).natDegree:ℤ):=by
 intro s
 have hlead_sub:((D.gj 2).map jK).roots.toFinset⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
 have hbeta_sub:a5p data⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have hnum_sub:(ratModel (extend jK data.R)).num.roots.toFinset⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inr hx)
 have hden_sub:(ratModel (extend jK data.R)).denom.roots.toFinset⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inr hx
 have hsum_a:(∑ x∈s,ajn D x)=((D.gj 2).natDegree:ℤ):=by
  have h:=ujo ((D.gj 2).map jK) s hlead_sub
  rw[natDegree_map_eq_of_injective (jK).injective] at h
  simp only[ajn,<- Nat.cast_sum]
  exact_mod_cast h
 have hsum_r:(∑ x∈s,axB data x)=jO data.R:=by
  have h:=ujp (extend jK data.R) s hnum_sub hden_sub
  change (∑ x∈s,axB data x)=jO (extend jK data.R) at h
  rw[uec jK _ data.am0] at h
  exact h
 have hsum_τ:(∑ x∈s,agn data x)=262144+(data.e.natDegree:ℤ):=by
  have a3M: ∑ x∈a5p data,agn data x = ∑ x∈s,agn data x:=by
   apply Finset.sum_subset hbeta_sub
   intro x _ hnb
   have h0: ¬ 0<agn data x:=fun hp=>hnb ((egQ data x).mpr hp)
   have hnn:0<=agn data x:=by unfold agn;exact Int.natCast_nonneg _
   omega
  rw[<- a3M,hSP data]
  exact_mod_cast data.degree_d
 have hsum_y:(∑ x∈s,amX data x)=(data.source.natDegree:ℤ):=by
  have inside:(data.source.map jK).roots.toFinset⊆s:=by
   intro x hx
   simp only[s,uoo,Finset.mem_union]
   exact Or.inl (Or.inl (Or.inr (Or.inl hx)))
  have h:=ujo (data.source.map jK) s inside
  rw[natDegree_map_eq_of_injective (jK).injective] at h
  simp only[amX,<- Nat.cast_sum]
  exact_mod_cast h
 have hsum_o:(∑ x∈s,ajn D x % 2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.GV s hlead_sub
  have hcast: ∀ x:L,ajn D x % 2=(((((D.gj 2).map jK).rootMultiplicity x % 2:ℕ):ℤ)):=by
   intro x
   unfold ajn
   exact(Int.natCast_emod _ 2).symm
  simp_rw[hcast]
  rw[<- Nat.cast_sum,<- h]
 exact⟨hsum_a,hsum_r,hsum_τ,hsum_y,hsum_o⟩
theorem flf{D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r)(i:I):
  amX data (uh4 i)=(data.source.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold amX
 rw[show uh4 i=jK (BinaryIRSProfile.domain i) from rfl,
  <- eq_rootMultiplicity_map (jK).injective]
theorem hIv{D:kA}{S:pX D}{p q r:Fld[X]}
  {data:alJ S p q r}(F:aqF data):
  8*(∑ x∈uoo data,max 0 (agn data x-(F.order:ℤ))) <=
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have hbeta_sub:a5p data⊆uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have hsum_eq:(∑ x∈uoo data,max 0 (agn data x-(F.order:ℤ))) =
   ∑ x∈a5p data,(agn data x-(F.order:ℤ)):=by
  rw[<- Finset.sum_subset hbeta_sub]
  ·apply Finset.sum_congr rfl
   intro x hx
   have hpos:0<agn data x:=(egQ data x).mp hx
   rcases F.u45 x with ⟨q,hq⟩
   have hHpos:(0:ℤ)<F.order:=by exact_mod_cast F.bZK
   have hq1:1<=q:=by nlinarith
   have hge:(F.order:ℤ)<=agn data x:=by nlinarith
   exact max_eq_right (by omega)
  ·intro x _ hnb
   have h0: ¬ 0<agn data x:=fun hp=>hnb ((egQ data x).mpr hp)
   have hnn:0<=agn data x:=by unfold agn;exact Int.natCast_nonneg _
   have hHpos:(0:ℤ)<F.order:=by exact_mod_cast F.bZK
   exact max_eq_left (by omega)
 rw[hsum_eq]
 have hbud:=F.lvg
 have hHpos:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.bZK
 have hHne:(F.order:ℚ)≠0:=ne_of_gt hHpos
 have h8H:(0:ℚ)<8*(F.order:ℚ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left hbud h8H.le
 have hlhs:8*(F.order:ℚ)*(∑ x∈a5p data,((agn data x:ℚ)/(F.order:ℚ)-1)) =
   8*(∑ x∈a5p data,((agn data x:ℚ)-(F.order:ℚ))):=by
  rw[mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  field_simp[hHne]
 have hrhs:8*(F.order:ℚ) *
   ((data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ))) =
   8*(data.e.natDegree:ℚ)+(data.source.natDegree:ℚ):=by
  field_simp[hHne]
 rw[hlhs,hrhs] at hmul
 have hcast:(8*(∑ x∈a5p data,(agn data x-(F.order:ℤ))):ℚ) <=
   (8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):ℚ):=by
  push_cast
  exact hmul
 exact_mod_cast hcast
theorem uAiR{D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r)(G:aJM D p q r)
  (cap: ∀ i,D.k i<=3):
  (∑ x∈uoo data,aOT D x)<=aEP D-2:=by
 let s:=uoo data
 have eq (x:L):2*(((q.map jK).rootMultiplicity x):ℤ) =
   ajn D x+aOT D x-amX data x+8*agn data x:=by
  rcases hWa data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    (fun i=>(cap i).trans (by decide)) x with
   ⟨i,hi,m,hm,row,shape⟩ | ⟨out,m,row,poles⟩
  ·exact row.wronskian_order
  ·exact row.wronskian_order
 have sum:=Finset.sum_congr (rfl:s=s) (fun x _=>eq x)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
  <- Finset.mul_sum,<- Finset.mul_sum] at sum
 have deg:=uj9 (q.map jK) s
 rw[natDegree_map_eq_of_injective (jK).injective] at deg
 have bound:(∑ x∈s,(((q.map jK).rootMultiplicity x):ℤ))<=q.natDegree:=by exact_mod_cast deg
 have wr:(q.natDegree:ℤ)=1048576+u90 data+4*data.e.natDegree:=data.degree_wronskian
 unfold u90 at wr
 have cs:=data.ek3 G.middle
 obtain⟨hsa,_,hsτ,hsy,_⟩:=b90 data
 have e:=D.uh3 1
 change (D.gj 1).natDegree<=D.W_F+1-3145725 at e
 have w0:5242874<=D.W_F:=by have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;omega
 unfold s at sum bound
 unfold aEP
 have hi:((D.gj 1).natDegree:ℤ)+2<=(D.W_F:ℤ)-5242874+2097152:=by omega
 linarith only[sum,bound,wr,cs,hsa,hsτ,hsy,hi]
theorem lXn{D:kA}{S:pX D}{p q r:Fld[X]}
  {data:alJ S p q r}(F:aqF data)(h: ¬ F.j<=2):
  (8:ℤ)∣(F.order:ℤ):=by
 have hh:8∣F.order:=by
  unfold aqF.order
  exact pow_dvd_pow 2 (show 3<=F.j by omega)
 exact_mod_cast hh
theorem dsn(i:I):
  jF≠0/\jF.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain⟨line,mu,_⟩:=ue4
 have dn:jF.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:jF≠0:=fun z=>dn (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero jF
  (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (ujw i)
 exact⟨nn,by omega⟩
theorem dr2{D:kA}(i:I)(bn:D.gj 1≠0)
  (hi:1<=ord (BinaryIRSProfile.domain i) (ji (D.gj 1)/ji jF)):
  2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
 obtain⟨mn,ms⟩:=dsn i
 have nz (P:Fld[X])(hn:P≠0):ji P≠0:=
  fun y=>hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
 rw[Xq _ (nz _ bn) (nz _ mn),ord_algebraMap,ord_algebraMap,ms,Nat.cast_one] at hi
 omega
end ProximityPrize.SubmissionBinaryLower.ufn
end
end UnitBetaBase60
