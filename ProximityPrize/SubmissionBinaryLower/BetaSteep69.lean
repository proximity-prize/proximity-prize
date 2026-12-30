import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARX
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ
open udR
open ucF (MG)
open udH (AOD)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem K7:
  PU 1048575 2274 5900 2275=
   ![2588950,3924848200,0,4115495738890900,7020006856613152675,0,0,0]:=
 AGC (by decide+kernel)
private theorem K8:
  PU 1048575 2274 5900 5901=
   ![10836287,37635839094,0,39463988640406162,160982157472240779094,0,0,0]:=AGB K7 (by decide+kernel)
private theorem K9:
  PU 1048575 2274 5900 8175=
   ![13421825,54851644625,1961131331,57516048005398500,281960659046205025800,14471351320509452506,13800972429225,2230297576325]:=AI6 K8 (by decide+kernel)
theorem ufc:
  PU 1048575 2274 5900 8175=
   ![13421825,54851644625,1961131331,57516048005398500,281960659046205025800,14471351320509452506,13800972429225,2230297576325]:=
 K9
private theorem K2:
  PU 1048575 2273 5896 2274=
   ![2586675,3919674850,0,4110071096001325,7007671218682259125,0,0,0]:=
 AGC (by decide+kernel)
private theorem K3:
  PU 1048575 2273 5896 5896=
   ![10821292,37553968892,0,39378141614507456,160499816173794038168,0,0,0]:=AGB K2 (by decide+kernel)
private theorem K4:
  PU 1048575 2273 5896 5897=
   ![10823565,37567370500,0,39392194203033928,160582670235746117080,0,0,0]:=AG9 K3 (by decide+kernel)
private theorem K5:
  PU 1048575 2273 5896 8169=
   ![13406829,54756838564,1958543520,57416636763736680,281297794955898985712,14443011382249442840,13773945326592,2226372732672]:=AI6 K4 (by decide+kernel)
private theorem K6:
  PU 1048575 2273 5896 8170=
   ![13406830,54756846733,1958545793,57416645329543582,281297864929975568150,14443030852328531086,13773963894729,2226377899201]:=AG9 K5 (by decide+kernel)
theorem ufa:
  PU 1048575 2273 5896 8170=
   ![13406830,54756846733,1958545793,57416645329543582,281297864929975568150,14443030852328531086,13773963894729,2226377899201]:=
 K6
open ucT.Weighted udo
abbrev base:ℕ:=1911
abbrev Asi:ℕ:=2274
abbrev AJv:ℕ:=1067
abbrev Au4:ℕ:=650
abbrev AiA:ℕ:=306
abbrev CiJ:ℕ:=5900
abbrev DzT:ℕ:=14996
abbrev CLl:ℕ:=16309394243
abbrev CL3:ℕ:=216268355
abbrev AZz (q:ℕ):=731690835*q
abbrev Bci (q:ℕ):=731786343*q
abbrev BYl (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):AQc:=
 ⟨true,790,11345592320,92,150,427935,8116344360,(if q=1 then 19459839528 else 34862586559),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e base DzT CLl CL3 q (Bci q)
   (BYl q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  AZz q+Asi*H<=Bci q:=by
 simp only[AZz,Asi,Bci]
 omega
def AWV (nReg ADw nFinite:ℕ):ℕ:=
 2*(base*ACO+(AJv*nReg+Au4*ADw)+AiA*nFinite)-1
theorem ufw {W WF nReg ADw nFinite:ℕ}
  (wf:WF<=5671550) (three:nFinite<=45000) (hv:ADw<=96471)
  (raw:W+2*AJv*nReg<=AWV nReg ADw nFinite+Asi*(WF-1048574)):
  W<=CLl:=by
 have CPN:=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left Asi (Nat.sub_le_sub_right wf 1048574))
  (AWV nReg ADw nFinite))
 have pos:1<=2*(base*ACO+(AJv*nReg+Au4*ADw)+AiA*nFinite):=
  (by decide:1<=2*(base*ACO)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold AWV at CPN
 zify [pos] at CPN three hv ⊢
 norm_num[base,ACO,AJv,Au4,AiA,Asi,CLl] at CPN ⊢
 omega
theorem ufv (W WF nReg ADw nFinite AGy fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*AJv*nReg<=AWV nReg ADw nFinite+Asi*(WF-1048574))
  (full:nFinite<=fitFinite+45000) (wf:1048574<=WF)
  (O1:G<82995) (Ii6:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*AGy+2*Au4*ADw+2*AiA*fitFinite+Asi*charge<=lineSum):
  (W:ℤ)-lineSum+2*base*(AGy-(ACO:ℤ))<=CL3:=by
 have sp:1<=2*(base*ACO+(AJv*nReg+Au4*ADw)+AiA*nFinite):=by
  simp only[base,ACO,AJv,Au4,AiA]
  omega
 unfold AWV at raw
 zify [sp,wf] at raw
 simp only[base,ACO,Au4,AiA,Asi,CL3] at raw order ⊢
 omega
open uld (BW8 FWl)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open udC ueF
open ucb ucF uby
open uda
open udj (regular three)
open ueK (yY)
open ubx (Tg)
open udD (VJ)
open ucg (count)
open ucu (VF)
open udH (udb)
open ueS ucV
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def ABd {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then AJv else 0)+(if i∈three f then Au4 else 0)+
  (if i∈uhD f then AiA else 0)
noncomputable def ATl {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then AJv else 0)+(if i∈uhD f then AiA else 0)
noncomputable def W {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (marks:Bool:=true):ℕ:=
 AWV (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full:∀ i,i ∉ A->(i∈F↔i∈M)) (many:ACO<=A.card):
  AWV R.card B.card F.card<
   ∑ i,if i∈A then 2*(base+(if i∈R then AJv else 0)+
     (if i∈B then Au4 else 0)+(if i∈F then AiA else 0))
    else 2*((if i∈R then AJv else 0)+(if i∈M then AiA else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then AJv else 0)+
     (if i∈B then Au4 else 0)+(if i∈F then AiA else 0))
    else 2*((if i∈R then AJv else 0)+(if i∈M then AiA else 0)))=
   ((if i∈A then 2*base else 0)+(if i∈R then 2*AJv else 0)+
    (if i∈B then 2*Au4 else 0)+(if i∈F then 2*AiA else 0)):=by
  by_cases hi:i∈A
  .simp only[ite_eq_left hi];split_ifs<;>rfl
  .have nb:i ∉ B:=fun h=>hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,AWV,base,ACO,AJv,Au4,AiA]
 dsimp only[ACO] at many
 omega
theorem upI {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[<-d.ARs]
 exact d.BO1 i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem CxD {Kc Kl:I->K} {q:ℕ} {marks:Bool} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (many:ACO<=Az.card):
  W f marks<∑ i,if i∈Az then 2*ABd f i marks else 2*ATl f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem BfO (k r t b l:ℕ) (hk:k<=3)
  (eq:ALw (1911+r+t+b) k Asi<=l+2*r):
  (2*1911:ℤ)+2*t+2*b+Asi*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[ALw,Asi] at eq ⊢<;>omega
theorem Dzr {Kc Kl:I->K} {q:ℕ} {marks:Bool} {f:Model Kc Kl q}
  {Az:Finset I} (ACC:three f ⊆ Az) (Kw:∀ i,f.k i<=3)
  (L:I->ℕ) (low:∀ i,ALw (ABd f i marks) (f.k i) Asi<=
   L i+(if i∈regular f then 2*AJv else 0)):
  (2*base:ℤ)*Az.card+2*Au4*(three f).card+
   2*AiA*(Az ∩ uhD f).card+Asi*(∑ i∈Az,(2*(f.k i:ℤ)-1))<=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*Au4:ℤ) else 0)+
    (if i∈uhD f then (2*AiA:ℤ) else 0)+Asi*(2*(f.k i:ℤ)-1)<=L i:=by
  have h:=BfO (f.k i) (if i∈regular f then AJv else 0)
   (if i∈three f then Au4 else 0) (if i∈uhD f then AiA else 0)
   (L i) (Kw i) (by simpa only [ABd,base,Asi,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,Asi,AJv,Au4,AiA,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<-Finset.sum_filter,<-Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr ACC,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <-Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Ayx (LG AyX Ata:ℕ):=Fin LG ⊕ Fin AyX ⊕ Fin Ata
def ui7 {LG AyX Ata:ℕ}:Ayx LG AyX Ata->ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def CLv {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (sS (ABd f i marks) s q T))+
  (regular f).card*Fintype.card (ubo.ATL 2978 s 1067 J (T+s*H))+
  Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306))+
  Fintype.card (AJh wY (W f marks-f.WF) (s-1) q (T-UT q f.F) (J-4) d.natDegree (AND d))<
 Fintype.card (AJh wY (W f marks) s q T J d.natDegree (AND d))+
  (∑ i,Fintype.card (sS (ABd f i marks-f.k i) (s-1) q (T-H)))+
  Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7)
def AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 CLv f d Asi CiJ (AZz q) (UT q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {Kc Kl:I->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q)
  (i:I) (UZ:i∈regular f):f.k i=2/\
   yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\ABd f i marks=2978/\ATl f i marks=1067:=by
 have h:=(Finset.mem_filter.mp UZ).2
 have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | ACX
  .exact h.2 (ukj.mp ht).2.1
  .exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp ACX).1)
 exact ⟨h.1,h.2,by simp[ABd,base,AJv,UZ,hn,hs],
  by simp[ATl,AJv,UZ,hs]⟩
private theorem uyf {Kc Kl:I->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q)
  (i:I) (UZ:i∈uhD f):ATl f i marks=306:=by
 have ex:yY f i:=by
  rcases Finset.mem_union.mp (u2y UZ) with ht | ACX
  .exact (ukj.mp ht).2.1
  .exact (uir.mp ACX).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[ATl,hr,UZ,AiA]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J T:ℕ)
  (h:∀ i,m i=2978):
  (∑ i,Fintype.card (ubo.ATL (m i) s 1067 J T))=
   Fintype.card R*Fintype.card (ubo.ATL 2978 s 1067 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (i:I) (hi:i∈Ccd f):
  ∃ L:AEG K,L≠0/\Bounds L 0 3 H/\
   (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=
    (X:AEG K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=GAf f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {Kc Kl:I->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<=s) (hH:H<=T) (vK:4<=J+s)
  (height:UT q f.F<=H) (wf:wY-1<=f.WF) (AN3:CLv f d s J T H marks):
  ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q wY+2*AJv*(regular f).card<=W f marks+s*(f.WF-(wY-1))/\
   (∀ i,ALw (ABd f i marks) (f.k i) s<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+
    (if i∈regular f then 2*AJv else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=wY->ABm (ZG f.F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
    W f marks<(∑ i,if i∈AGy then 2*ABd f i marks else 2*ATl f i marks) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨AdM,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨Af5,mem₂,onto₂⟩:=enum (uiB f)
 let e:Ayx (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim AdM (Sum.elim Af5 e₄)
 have tails (i:Ayx (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 (ui7 i) H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
     (X:AEG K)^r*L:=by
  cases i with
  | inl a=>exact ⟨1,by decide,uyg f height (AdM a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=>cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=FWq f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=>exact uxN f height (Af5 b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (sS (ABd f i marks) s q T))+
    (∑ j,Fintype.card (ubo.ATL (ABd f (r j) marks) s 1067 J (T+s*H)))+
    Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306))+
    Fintype.card (AJh wY (W f marks-AAE wY f.F) (s-1) q (T-UT q f.F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh wY (W f marks) s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (ABd f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7):=by
  rw[uzc _ s J _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact AN3
 have cover (i:I) (hi:i∈regular f):∃ j,r j=i/\(1067:ℕ)=AJv:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:ATl f i marks≠0):
   (∃ j,r j=i/\1067=ATl f i marks)\/(∃ j,e j=i/\306=ATl f i marks):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  .have Bfi:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with AM1 | ACX
   .obtain ⟨j,hj⟩:=onto₂ i AM1
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,Bfi⟩
   .by_cases t:i∈uh6 f
    .obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,Bfi⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨ACX,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,Bfi⟩
  .simp[ATl,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 obtain ⟨Q,E,qn,qd,XC,AAq,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) AJv f.k
  (fun i=>ABd f i marks) (fun i=>ATl f i marks)
  (fun _=>1067) (fun _=>306) er cover Ya f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=>exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at XC
 exact ⟨Q,E,qn,qd,XC,AAq,wt,ord,van⟩
noncomputable def uo2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=Asi
 let H:=UT q f.F
 let lhs:=
  (∑ i,Fintype.card (sS (ABd f i marks) s q T))+
  (regular f).card*Fintype.card (ubo.ATL 2978 s 1067 J (T+s*H))+
  Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306))+
  DZJ wY (W f marks-f.WF) (s-1) q (T-H) (J-4) MW h
 let rhs:=DZJ wY (W f marks) s q T J MW h+
  (∑ i,Fintype.card (sS (ABd f i marks-f.k i) (s-1) q (T-H)))+
  Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7)
 (rhs:ℤ)-lhs
theorem uzW {Kc Kl:I->K} {q:ℕ} {marks:Bool}
  (f:Model Kc Kl q) (d:K[X][X]):
  AYk f d marks↔
   0<uo2 f d.natDegree (AND d) CiJ (AZz q) marks:=by
 unfold AYk CLv uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def AMd (q T H m k:ℕ):ℤ:=
 (Qc m 2274:ℤ)*(T+1)-q*Sv m 2274 -
  ((Qc (m-k) 2273:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 2273)
def CiE (q T H n₀ LG Lc nReg nFin nSh:ℕ):ℤ:=
 let c:=AMd q T H 1911 2
 let a:=AMd q T H 1911 1
 2097152*c+(n₀:ℤ)*(AMd q T H 1911 0-c)+LG*(a-c)+
  Lc*(AMd q T H 2561 3-c)+nReg*(AMd q T H 2978 2-c)+
  nFin*(AMd q T H 2217 2-c)+nSh*(AMd q T H 2217 1-a)
theorem uzF {Kc Kl:I->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q) (T H:ℕ)
  (Kw:∀ i,f.k i<=3):
  (∑ i,AMd q T H (ABd f i marks) (f.k i))=
   CiE q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=AMd q T H 1911 2
 let a:=AMd q T H 1911 1
 have term (i:I):
   AMd q T H (ABd f i marks) (f.k i)=
   c+(if f.k i=0 then AMd q T H 1911 0-c else 0)+
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then AMd q T H 2561 3-c else 0)+
    (if i∈regular f then AMd q T H 2978 2-c else 0)+
    (if i∈uiB f then AMd q T H 2217 2-c else 0)+
    (if i∈uno f then AMd q T H 2217 1-a else 0):=by
  have hi:=Kw i
  by_cases deep:i∈uiB f
  .obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=>(by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[ABd,ur5,three,kd,nr,deep,ns,c,base,AiA]
  by_cases sh:i∈uno f
  .obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[ABd,ur5,three,regular,kd,deep,sh,c,a,base,AiA]<;>ring
  interval_cases k:f.k i<;>
   simp[ABd,ur5,regular,three,deep,sh,k,c,a,base,AJv,Au4]<;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.AsL,count,CiE]
 rfl
private theorem FEO (q T H m k:ℕ) (height:H<=T)
  (p:q*(2274+2*m)<=T+1) (c:q*(2273+2*(m-k))<=T-H+1):
  (Fintype.card (sS m 2274 q T):ℤ)-Fintype.card (sS (m-k) 2273 q (T-H))=
   AMd q T H m k:=by
 have a:=udb m 2274 q T p
 have b:=udb (m-k) 2273 q (T-H) c
 unfold AMd
 zify [height] at a b
 omega
theorem uzG {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (H:ℕ) (height:H<=42*q) (Kw:∀ i,f.k i<=3):
  let T:=AZz q
  ((∑ i,Fintype.card (sS (ABd f i marks) 2274 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (sS (ABd f i marks-f.k i) 2273 q (T-H)):ℕ):ℤ)=
   CiE q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have Yw:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have vK (m k:ℕ) (hm:m<=12000):
   H<=T/\q*(2274+2*m)<=T+1/\q*(2273+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (sS (ABd f i marks) 2274 q T):ℤ) -
   Fintype.card (sS (ABd f i marks-f.k i) 2273 q (T-H))=
   AMd q T H (ABd f i marks) (f.k i):=by
  have upper:ABd f i marks<=12000:=by unfold ABd;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=vK (ABd f i marks) (f.k i) upper
  exact FEO q T H _ _ h p c
 rw[<-uzF (marks:=marks) f T H Kw]
 simp only[Nat.cast_sum,<-Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1))=789480:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*(i:ℤ)+8174+5*i+1))=7455367680:=by
 decide+kernel
private theorem uzZ (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2274 8174 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Fin n) 2274 8174 T H (fun _=>306) (fun _=>3))<=
   n*(2368440*((T:ℤ)+1)+7455367680*H):=by
 have single:
   (∑ i:Fin 306,(((ugH 2274 8174 T H i.val).card:ℤ)-(ugN 2274 8174 T H 3 i.val).card))<=
    2368440*((T:ℤ)+1)+7455367680*H:=by
  have ACa:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8174+5*(i:ℤ)+1)*H))=
    2368440*((T:ℤ)+1)+7455367680*H:=by
   have A4x:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8174+5*(i:ℤ)+1)*H))=
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(3*(i:ℤ)+8174+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uf7];ring
  rw[<-ACa,<-Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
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
 rw[hr,hc,<-mul_sub,<-Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*(i:ℤ)+8174+5*i+1))=7205025510:=by
 decide+kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2274 8174 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Fin n) 2274 8174 T H (fun _=>306) (fun _=>1))<=
   n*(789480*((T:ℤ)+1)+7205025510*H):=by
 have single:
   (∑ i:Fin 306,(((ugH 2274 8174 T H i.val).card:ℤ)-(ugN 2274 8174 T H 1 i.val).card))<=
    789480*((T:ℤ)+1)+7205025510*H:=by
  have ACa:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8174+5*(i:ℤ)+1)*H))=
    789480*((T:ℤ)+1)+7205025510*H:=by
   have A4x:(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8174+5*(i:ℤ)+1)*H))=
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 306,((2274:ℤ)+2*i+1)*(1*(i:ℤ)+8174+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uza];ring
  rw[<-ACa,<-Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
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
 rw[hr,hc,<-mul_sub,<-Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem Bcj (LG AyX Ata T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Ayx LG AyX Ata) 2274 8174 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Ayx LG AyX Ata) 2274 8174 T H (fun _=>306) ui7)<=
   LG*(2368440*((T:ℤ)+1)+7455367680*H)+
   AyX*(789480*((T:ℤ)+1)+7205025510*H)+
   Ata*(789480*((T:ℤ)+1)+7205025510*H):=by
 have a:=uzZ LG T H ht
 have b:=usb AyX T H ht
 have c:=usb Ata T H ht
 conv_lhs=>rhs;rw[Fintype.card_sigma]
 conv_lhs=>lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Ayx,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def AA7 (n₀ LG Lc E f:ℤ):ℤ:=
 10119116887-2134*(n₀+LG+E)-834*Lc+612*f
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=731690835*q
 (W+1)*((T+1)*13421825-q*54851644625-h*1961131331) -
  (T+1)*57516048005398500+q*281960659046205025800+h*14471351320509452506 -
  MW*((T+1)*1961131331-q*13800972429225-h*2230297576325)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=731690835*q
 (W-WF+2)*((T-H+1)*13406830-q*54756846733-h*1958545793) -
  (T-H+1)*57416645329543582+q*281297864929975568150+h*14443030852328531086 -
  MW*((T-H+1)*1958545793-q*13773963894729-h*2226377899201)
def CLm (q H:ℕ) (n₀ LG Lc nReg f Ts:ℤ):ℤ:=
 let T:ℕ:=731690835*q
 let c:=AMd q T H 1911 2
 let a:=AMd q T H 1911 1
 2097152*c+n₀*(AMd q T H 1911 0-c)+LG*(a-c)+
  Lc*(AMd q T H 2561 3-c)+nReg*(AMd q T H 2978 2-c)+
  f*(AMd q T H 2217 1-a)+
  nReg*3505095*((T:ℤ)+2274*H+1)+f*(2368440*((T:ℤ)+1)+7455367680*H)-Ts*(1578960*((T:ℤ)+1))
def ACW (q H h:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E f
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*CLm q H n₀ LG Lc (2097152-n₀-LG-Lc-E) f Ts
def AVA (q:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):Prop:=
 (1048575*(5900+2274)+2274*MW<=AA7 n₀ LG Lc E f)/\
 (1048575*(5900+2274-5)+2273*MW<=AA7 n₀ LG Lc E f-(t+5242874))/\
 0<ACW q (5*q) 0 t n₀ LG Lc E f Ts MW/\
 0<ACW q (42*q) 0 t n₀ LG Lc E f Ts MW/\
 0<ACW q (42*q) (37*q) t n₀ LG Lc E f Ts MW
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<=H) (hi:H<=42*q) (AAq:h+5*q<=H)
  (t n₀ LG Lc E f Ts MW:ℤ) (positive:AVA q t n₀ LG Lc E f Ts MW):
  0<ACW q H h t n₀ LG Lc E f Ts MW:=by
 obtain ⟨_,_,p₀,AlY,A9Z⟩:=positive
 have eq:37*(q:ℤ)*ACW q H h t n₀ LG Lc E f Ts MW=
   (42*(q:ℤ)-H)*ACW q (5*q) 0 t n₀ LG Lc E f Ts MW+
   ((H:ℤ)-5*q-h)*ACW q (42*q) 0 t n₀ LG Lc E f Ts MW+
   h*ACW q (42*q) (37*q) t n₀ LG Lc E f Ts MW:=by
  unfold ACW AgX AgV CLm AMd
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p₀;have bp:=mul_nonneg b AlY.le;have cp:=mul_nonneg c A9Z.le;omega
 .have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e AlY;have cp:=mul_nonneg c A9Z.le;omega
 .have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b AlY.le;have cp:=mul_pos e A9Z;omega
def Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 AVA q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (VF f) (uhD f).card (uh6 f).card MW
private theorem uf1 (r n₀ LG Lc E f:ℕ) (part:n₀+LG+Lc+r+E=2097152):
  (AWV r Lc f:ℤ)=AA7 n₀ LG Lc E f:=by
 have nz:1<=2*(base*ACO+(AJv*r+Au4*Lc)+AiA*f):=
  (by decide:1<=2*(base*ACO)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold AWV AA7
 push_cast [Nat.cast_sub nz]
 norm_num[base,ACO,AJv,Au4,AiA]
 omega
private theorem uzg (q W WF MW:ℕ) (n₀ LG Lc E f Ts:ℤ)
  (w:(W:ℤ)=AA7 n₀ LG Lc E f)
  (pass:AVA q ((WF:ℤ)-5242874) n₀ LG Lc E f Ts MW):
  1048575*(5900+2274)+2274*MW<=W/\1048575*(5896+2273)+2273*MW<=W-WF/\WF<=W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<-w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem FEv (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
  q*(5900+2274)+h*2274<=AZz q+1/\q*(5900+2274-5)+h*2273<=AZz q-H+1/\H<=AZz q:=by
 rcases hq with rfl | rfl<;>simp only[AZz]<;>omega
private theorem upv (q h W MW:ℕ):
  AhM 1048575 W 2274 q (AZz q) 5900 MW h 1=AgX q h W MW:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[AgX,AZz]
private theorem upn (q H h W WF MW:ℕ) (hWF:WF<=W) (hH:H<=AZz q):
  AhM 1048575 (W-WF) 2273 q (AZz q-H) 5896 MW h 2=
   AgV q H h W WF MW:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[AgV,AZz,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  (Kw:∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+VF f=2097152:=by
 have Ctr:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,RI⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,RI.1⟩
 have part:=ucg.Cib (Finset.univ:Finset I) f.k Kw (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.AsL,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold VF
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
  (t n₀ LG Lc nReg E f Ts MW:ℤ) (part:n₀+LG+Lc+nReg+E=2097152)
  (ww:W=AA7 n₀ LG Lc E f) (tw:WF=t+5242874):
  AgX q h W MW-AgV q H h W WF MW-2*CLm q H n₀ LG Lc nReg f Ts=
   ACW q H h t n₀ LG Lc E f Ts MW:=by
 unfold ACW
 have rr:nReg=2097152-n₀-LG-Lc-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  Qc 1909 2273=5305206450/\Sv 1909 2273=11644479676380:=
 ubt.O3 (by decide+kernel)
private theorem umn:
  Qc 1910 2273=5311372885/\Sv 1910 2273=11661187606705:=
 ubt.O3 (by decide+kernel)
private theorem Dza:
  Qc 1911 2273=5317543504/\Sv 1911 2273=11677912279306:=
 ubt.O3 (by decide+kernel)
private theorem CiK:
  Qc 1911 2274=5319370420/\Sv 1911 2274=11684392959330:=
 ubt.O3 (by decide+kernel)
private theorem usM:
  Qc 2976 2273=14408267120/\Sv 2976 2273=41067601334552:=
 ubt.O3 (by decide+kernel)
private theorem Dzq:
  Qc 2978 2274=14434859594/\Sv 2978 2274=41167773261992:=
 ubt.O3 (by decide+kernel)
private theorem usO:
  Qc 2561 2274=10258998659/\Sv 2561 2274=26589484083435:=
 ubt.O3 (by decide+kernel)
private theorem usN:
  Qc 2558 2273=10228508933/\Sv 2558 2273=26486952586480:=
 ubt.O3 (by decide+kernel)
private theorem umq:
  Qc 2217 2274=7409560591/\Sv 2217 2274=17641958879421:=
 ubt.O3 (by decide+kernel)
private theorem usL:
  Qc 2215 2273=7392110640/\Sv 2215 2273=17588065779870:=
 ubt.O3 (by decide+kernel)
private theorem umr:
  Qc 2216 2273=7399604044/\Sv 2216 2273=17610390702346:=
 ubt.O3 (by decide+kernel)
attribute [local irreducible] Qc Sv in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=AZz q
  AMd q T H 2217 2-AMd q T H 1911 2+
   (789480*((T:ℤ)+1)+7205025510*H)<=
  AMd q T H 2217 1-AMd q T H 1911 1+
   (2368440*((T:ℤ)+1)+7455367680*H):=by
 rcases hq with rfl | rfl<;>
  norm_num[AZz,AMd,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,CiK.1,CiK.2,
   umr.1,umr.2]<;>omega
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q)
  (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=by
 let H:=UT q f.F
 let h:=AND d
 let T:=AZz q
 let MW:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let LG:=count f.k 1
 let Lc:=count f.k 3
 let nR:=(regular f).card
 let Ata:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=VF f
 let wt:=W f marks
 have part:n₀+LG+Lc+nR+nE=2097152:=uzH Kw
 have EXg:(n₀:ℤ)+LG+Lc+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=AA7 n₀ LG Lc nE nF:=
  uf1 nR n₀ LG Lc nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF MW n₀ LG Lc nE nF Ata weight pass
 have AAq:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have Hhi:H<=42*q:=height
 obtain ⟨sT,cT,hT⟩:=FEv q H h hq Hhi AAq
 have src:=(ufl 1048575 wt 2274 q T 5900 MW h (by decide) (by simpa only [Nat.mul_comm MW] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2273 q (T-H) 5896 MW h (by decide) (by simpa only [Nat.mul_comm MW] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi Kw
 have ex:=Bcj (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.ATL 2978 2274 1067 5900 (T+2274*H)):ℤ)
   =3505095*((T:ℤ)+2274*H+1):=by
  rw[ubo.CRD 2978 2274 1067 5900 _ (by decide) (by decide)]
  norm_num[uf4.Epj,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi AAq t n₀ LG Lc nE nF Ata MW pass
 rw[<-uzd (wt:ℤ) f.WF q H h t n₀ LG Lc nR nE nF Ata MW EXg weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[Asi,CiJ,show wY=1048575 from rfl,
  show 2274-1=2273 by decide,show 5900-4=5896 by decide,
  show 5900+2274=8174 by decide,Nat.cast_add,Nat.cast_mul]
 unfold CLm at positive
 unfold CiE at p
 dsimp only[T,H,h,MW,n₀,LG,Lc,nR,nF,Ata,nE,wt,AZz] at src cof p ex rr positive ⊢
 have CiM:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,AZz] at CiM
 rw[HCo,Nat.cast_add] at positive
 rw[rr]
 rw[HC0,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (UT q f.F))
 linarith only[src,cof,p,ex,positive,CiM,hn]
def uos (q:ℕ) (A0z:Fin 3) (t n₀ LG Lc E f Ts MW:ℤ):ℤ:=
 ACW q (![5*q,42*q,42*q] A0z) (![0,0,37*q] A0z) t n₀ LG Lc E f Ts MW
attribute [local irreducible] Qc Sv in
theorem ux3 (q:ℕ) (hq:q=1\/q=2) (A0z:Fin 3)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Clj:0<=MW)
  (hf:0<=f) (hr:0<=Ts) (A01:uos q A0z t n₀ LG Lc E f Ts MW<=0):
  -1078896684993+4000000*t+7322289*n₀+3640207*LG-3965148*Lc-39378*E+155527*f+942187*Ts-771437*MW<=0:=by
 rcases hq with rfl | rfl<;>fin_cases A0z<;>
  norm_num[ACW,AgX,AgV,AA7,CLm,AMd,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,Dza.1,Dza.2,
   CiK.1,CiK.2,usM.1,usM.2,Dzq.1,Dzq.2,
   usO.1,usO.2,usN.1,usN.2] at A01<;>
  linarith only[A01,Sf,TI,hn3,hE,Clj,hf,hr]
private theorem DFC (q:ℕ) (hq:q=1\/q=2) (A0z:Fin 3)
  {t n₀ LG Lc E f Ts MW:ℤ} (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E)
  (Clj:0<=MW) (hf:0<=f) (hr:0<=Ts)
  (EIB:MW<=428676) (Clc:f<=45000)
  (EsK:n₀+LG<=265701) (GX6:E+3*Lc<=289413)
  (hh:4115628*262144+10000000+771437*MW<=4000000*t+7322290*n₀+3640208*LG-3965147*Lc+155522*f+942187*Ts-39378*E):0<uos q A0z t n₀ LG Lc E f Ts MW:=by
 by_contra! KG
 have hc:=ux3 q hq A0z Sf TI hn3 hE Clj hf hr KG
 linarith only[hc,hh,Clj,hf,hr,hE,Sf,TI,hn3,EIB,Clc,EsK,GX6]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (ht0:0<=t) (CI7:t<=428676)
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Bmi:0<=MW)
  (h01:t+2*(n₀+LG)<=531402) (FRc:E+Lc<=289413) (Bjp:MW<=t)
  (hf:0<=f) (hr:0<=Ts) (BDv:Ts<=f)
  (Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (BzH:E+3*Lc<=289413)
  (DAY:1000*t+1278*(2*n₀+LG)<=317876000+1210*Lc) (Clc:f<=45000)
  (CRw:4115628*262144+10000000+771437*MW<=4000000*t+7322290*n₀+3640208*LG-3965147*Lc+155522*f+942187*Ts-39378*E):
  AVA q t n₀ LG Lc E f Ts MW:=by
 unfold AVA
 refine ⟨?_,?_,?_⟩
 .unfold AA7;omega
 .unfold AA7;omega
 .have sx:n₀+LG<=265701:=by clear * - ht0 h01;omega
  exact ⟨DFC q hq 0 Sf TI hn3 hE Bmi hf hr (Bjp.trans CI7) Clc sx BzH CRw,
   DFC q hq 1 Sf TI hn3 hE Bmi hf hr (Bjp.trans CI7) Clc sx BzH CRw,
   DFC q hq 2 Sf TI hn3 hE Bmi hf hr (Bjp.trans CI7) Clc sx BzH CRw⟩
private theorem uzL {Kc Kl:I->K} {q:ℕ} (_f:Model Kc Kl q):
  2097152*(42*q)+BYl q<=
   5940000000000000000*q-500000000*q-ASq q-ASp q:=by
 unfold ASq ASp
 simp only[BYl]
 omega
private theorem uxt {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.AsL)
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az
   (5940000000000000000*q-500000000*q-ASq q-ASp q):=by
 have many:∀ z∈S,ACO<=(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:ACO<=ubx.A).trans (d.ARs ▸ d.D.A5a)
 let H:=UT q f.F
 have hT:H<=AZz q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans ACs
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  Asi CiJ (AZz q) H (by decide) hT (by decide) le_rfl wf AN3
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':Vi Q' wY<=CLl:=ufw ALl comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=Bci q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<=wY:=d.message ▸ d.D.Azg
  have onF:ABm (ZG f.F z) (P z)=0:=by
   rw[<-d.message,<-d.AV0]
   unfold ubY.Mt.F
   exact d.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-d.ARs,d.BR9,d.message,d.Atw]
  exact root' z he (P z) (Az z) pd onF SP (CxD (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (Vi Q' wY:ℤ) -
    (∑ i∈Az z,(YJ Q' (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<=CL3:=by
  obtain ⟨d⟩:=native z hz
  have ch:VJ f.WF f.k (Az z)=(f.WF:ℤ)-1048574 -∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d Kw
  have ACC:three f ⊆ Az z:=upI d
  have eq:(uhD f).card<=(Az z ∩ uhD f).card+45000:=by omega
  have D7J:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (O1 z hz) ch
   (Dzr (marks:=marks) ACC Kw
    (fun i=>YJ Q' (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) order')
  have hA:(ACO:ℤ)<=(ubx.A:ℤ):=by decide
  have ATm:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[D7J,hA,ATm]
 have AOE:AaN Kc Kl q (S \ E') P Az (BYl q):=
  AaN.lineOrder Q' base DzT (Bci q) CLl CL3 (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=>S \ E',fun _=>BYl q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E'
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
