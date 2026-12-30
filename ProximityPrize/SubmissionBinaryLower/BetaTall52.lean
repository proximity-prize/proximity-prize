import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADd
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
private theorem Mc:
  PU 1048575 2472 6032 2473=
   ![3059101,5041398448,0,5286281856912376,9802088133179773198,0,0,0]:=
 AGC (by decide+kernel)
private theorem Md:
  PU 1048575 2472 6032 6033=
   ![11861201,42472329588,0,44535409599842356,186456760760937829318,0,0,0]:=AGB Mc (by decide+kernel)
private theorem Mo:
  PU 1048575 2472 6032 8505=
   ![14916593,63421625660,2519171528,66502312693253328,338160491928490735032,19199371708097922610,18309969604776,3114326947880]:=AI6 Md (by decide+kernel)
theorem ufc:
  PU 1048575 2472 6032 8505=
   ![14916593,63421625660,2519171528,66502312693253328,338160491928490735032,19199371708097922610,18309969604776,3114326947880]:=
 Mo
private theorem M5:
  PU 1048575 2471 6028 2472=
   ![3056628,5035285192,0,5279871652558804,9786242108017743214,0,0,0]:=
 AGC (by decide+kernel)
private theorem M8:
  PU 1048575 2471 6028 6028=
   ![11845282,42382671254,0,44441396136335156,185914147410425509544,0,0,0]:=AGB M5 (by decide+kernel)
private theorem M9:
  PU 1048575 2471 6028 6029=
   ![11847753,42397566442,0,44457014855040571,186008297046781751164,0,0,0]:=AG9 M8 (by decide+kernel)
private theorem MM:
  PU 1048575 2471 6028 8499=
   ![14900673,63316681867,2516113665,66392271282633066,337398213896295529964,19164191103986218940,18276418726995,3109285554375]:=AI6 M9 (by decide+kernel)
private theorem MN:
  PU 1048575 2471 6028 8500=
   ![14900674,63316690366,2516116136,66392280194469520,337398289637993552510,19164213125134096774,18276439728024,3109291660216]:=AG9 MM (by decide+kernel)
theorem ufa:
  PU 1048575 2471 6028 8500=
   ![14900674,63316690366,2516116136,66392280194469520,337398289637993552510,19164213125134096774,18276439728024,3109291660216]:=
 MN
open ucT.Weighted udo
abbrev base:ℕ:=1952
abbrev Asi:ℕ:=2472
abbrev AJv:ℕ:=1072
abbrev Au4:ℕ:=650
abbrev AiA:ℕ:=306
abbrev CiJ:ℕ:=6032
abbrev DzT:ℕ:=15920
abbrev CLl:ℕ:=17345829611
abbrev CL3:ℕ:=232701167
abbrev AZz (q:ℕ):=680122069*q
abbrev Bci (q:ℕ):=680225893*q
abbrev BYl (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):AQc:=
 ⟨true,850,11327873526,98,141,427944,8731490369,(if q=1 then 20057266743 else 35749869962),0,0⟩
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
 lia
theorem ufv (W WF nReg ADw nFinite AGy fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*AJv*nReg<=AWV nReg ADw nFinite+Asi*(WF-1048574))
  (full:nFinite<=fitFinite+45000) (wf:1048574<=WF)
  (O1:G<82995) (Ii6:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*AGy+2*Au4*ADw+2*AiA*fitFinite+Asi*charge<=lineSum):
  (W:ℤ)-lineSum+2*base*(AGy-(ACO:ℤ))<=CL3:=by
 have sp:1<=2*(base*ACO+(AJv*nReg+Au4*ADw)+AiA*nFinite):=by
  simp only[base,ACO,AJv,Au4,AiA]
  lia
 unfold AWV at raw
 zify [sp,wf] at raw
 simp only[base,ACO,Au4,AiA,Asi,CL3] at raw order ⊢
 lia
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
 lia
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
  (eq:ALw (1952+r+t+b) k Asi<=l+2*r):
  (2*1952:ℤ)+2*t+2*b+Asi*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[ALw,Asi] at eq ⊢<;>lia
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
  (regular f).card*Fintype.card (ubo.ATL 3024 s 1072 J (T+s*H))+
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
   yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\ABd f i marks=3024/\ATl f i marks=1072:=by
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
  (h:∀ i,m i=3024):
  (∑ i,Fintype.card (ubo.ATL (m i) s 1072 J T))=
   Fintype.card R*Fintype.card (ubo.ATL 3024 s 1072 J T):=by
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
    (∑ j,Fintype.card (ubo.ATL (ABd f (r j) marks) s 1072 J (T+s*H)))+
    Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306))+
    Fintype.card (AJh wY (W f marks-AAE wY f.F) (s-1) q (T-UT q f.F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh wY (W f marks) s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (ABd f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>306) ui7):=by
  rw[uzc _ s J _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact AN3
 have cover (i:I) (hi:i∈regular f):∃ j,r j=i/\(1072:ℕ)=AJv:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:ATl f i marks≠0):
   (∃ j,r j=i/\1072=ATl f i marks)\/(∃ j,e j=i/\306=ATl f i marks):=by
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
  (fun _=>1072) (fun _=>306) er cover Ya f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (ubo.ATL 3024 s 1072 J (T+s*H))+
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
 (Qc m 2472:ℤ)*(T+1)-q*Sv m 2472 -
  ((Qc (m-k) 2471:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 2471)
def CiE (q T H n₀ LG Lc nReg nFin nSh:ℕ):ℤ:=
 let c:=AMd q T H 1952 2
 let a:=AMd q T H 1952 1
 2097152*c+(n₀:ℤ)*(AMd q T H 1952 0-c)+LG*(a-c)+
  Lc*(AMd q T H 2602 3-c)+nReg*(AMd q T H 3024 2-c)+
  nFin*(AMd q T H 2258 2-c)+nSh*(AMd q T H 2258 1-a)
theorem uzF {Kc Kl:I->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q) (T H:ℕ)
  (Kw:∀ i,f.k i<=3):
  (∑ i,AMd q T H (ABd f i marks) (f.k i))=
   CiE q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=AMd q T H 1952 2
 let a:=AMd q T H 1952 1
 have term (i:I):
   AMd q T H (ABd f i marks) (f.k i)=
   c+(if f.k i=0 then AMd q T H 1952 0-c else 0)+
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then AMd q T H 2602 3-c else 0)+
    (if i∈regular f then AMd q T H 3024 2-c else 0)+
    (if i∈uiB f then AMd q T H 2258 2-c else 0)+
    (if i∈uno f then AMd q T H 2258 1-a else 0):=by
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
  (p:q*(2472+2*m)<=T+1) (c:q*(2471+2*(m-k))<=T-H+1):
  (Fintype.card (sS m 2472 q T):ℤ)-Fintype.card (sS (m-k) 2471 q (T-H))=
   AMd q T H m k:=by
 have a:=udb m 2472 q T p
 have b:=udb (m-k) 2471 q (T-H) c
 unfold AMd
 zify [height] at a b
 omega
theorem uzG {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (H:ℕ) (height:H<=42*q) (Kw:∀ i,f.k i<=3):
  let T:=AZz q
  ((∑ i,Fintype.card (sS (ABd f i marks) 2472 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (sS (ABd f i marks-f.k i) 2471 q (T-H)):ℕ):ℤ)=
   CiE q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have Yw:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have vK (m k:ℕ) (hm:m<=12000):
   H<=T/\q*(2472+2*m)<=T+1/\q*(2471+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (sS (ABd f i marks) 2472 q T):ℤ) -
   Fintype.card (sS (ABd f i marks-f.k i) 2471 q (T-H))=
   AMd q T H (ABd f i marks) (f.k i):=by
  have upper:ABd f i marks<=12000:=by unfold ABd;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=vK (ABd f i marks) (f.k i) upper
  exact FEO q T H _ _ h p c
 rw[<-uzF (marks:=marks) f T H Kw]
 simp only[Nat.cast_sum,<-Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1))=850068:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(3*(i:ℤ)+8504+5*i+1))=8305114380:=by
 decide+kernel
private theorem uzZ (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2472 8504 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Fin n) 2472 8504 T H (fun _=>306) (fun _=>3))<=
   n*(2550204*((T:ℤ)+1)+8305114380*H):=by
 have single:
   (∑ i:Fin 306,(((ugH 2472 8504 T H i.val).card:ℤ)-(ugN 2472 8504 T H 3 i.val).card))<=
    2550204*((T:ℤ)+1)+8305114380*H:=by
  have ACa:(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8504+5*(i:ℤ)+1)*H))=
    2550204*((T:ℤ)+1)+8305114380*H:=by
   have A4x:(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(8504+5*(i:ℤ)+1)*H))=
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(3*(i:ℤ)+8504+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uf7];ring
  rw[<-ACa,<-Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=8504+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2472:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2472 8504 T H (fun _=>306)):ℤ)=
   (n:ℤ)*(∑ i:Fin 306,((ugH 2472 8504 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2472 8504 T H (fun _=>306) (fun _=>3)):ℤ)=
   (n:ℤ)*(∑ i:Fin 306,((ugN 2472 8504 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<-mul_sub,<-Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(1*(i:ℤ)+8504+5*i+1))=8036292870:=by
 decide+kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2472 8504 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Fin n) 2472 8504 T H (fun _=>306) (fun _=>1))<=
   n*(850068*((T:ℤ)+1)+8036292870*H):=by
 have single:
   (∑ i:Fin 306,(((ugH 2472 8504 T H i.val).card:ℤ)-(ugN 2472 8504 T H 1 i.val).card))<=
    850068*((T:ℤ)+1)+8036292870*H:=by
  have ACa:(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8504+5*(i:ℤ)+1)*H))=
    850068*((T:ℤ)+1)+8036292870*H:=by
   have A4x:(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(8504+5*(i:ℤ)+1)*H))=
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 306,((2472:ℤ)+2*i+1)*(1*(i:ℤ)+8504+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uza];ring
  rw[<-ACa,<-Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=8504+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2472:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2472 8504 T H (fun _=>306)):ℤ)=
   (n:ℤ)*(∑ i:Fin 306,((ugH 2472 8504 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2472 8504 T H (fun _=>306) (fun _=>1)):ℤ)=
   (n:ℤ)*(∑ i:Fin 306,((ugN 2472 8504 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<-mul_sub,<-Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem Bcj (LG AyX Ata T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Ayx LG AyX Ata) 2472 8504 T H (fun _=>306)):ℤ) -
   Fintype.card (ud7 (Ayx LG AyX Ata) 2472 8504 T H (fun _=>306) ui7)<=
   LG*(2550204*((T:ℤ)+1)+8305114380*H)+
   AyX*(850068*((T:ℤ)+1)+8036292870*H)+
   Ata*(850068*((T:ℤ)+1)+8036292870*H):=by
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
 10261174527-2144*(n₀+LG+E)-844*Lc+612*f
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=680122069*q
 (W+1)*((T+1)*14916593-q*63421625660-h*2519171528) -
  (T+1)*66502312693253328+q*338160491928490735032+h*19199371708097922610 -
  MW*((T+1)*2519171528-q*18309969604776-h*3114326947880)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=680122069*q
 (W-WF+2)*((T-H+1)*14900674-q*63316690366-h*2516116136) -
  (T-H+1)*66392280194469520+q*337398289637993552510+h*19164213125134096774 -
  MW*((T-H+1)*2516116136-q*18276439728024-h*3109291660216)
def CLm (q H:ℕ) (n₀ LG Lc nReg f Ts:ℤ):ℤ:=
 let T:ℕ:=680122069*q
 let c:=AMd q T H 1952 2
 let a:=AMd q T H 1952 1
 2097152*c+n₀*(AMd q T H 1952 0-c)+LG*(a-c)+
  Lc*(AMd q T H 2602 3-c)+nReg*(AMd q T H 3024 2-c)+
  f*(AMd q T H 2258 1-a)+
  nReg*3782016*((T:ℤ)+2472*H+1)+f*(2550204*((T:ℤ)+1)+8305114380*H)-Ts*(1700136*((T:ℤ)+1))
def ACW (q H h:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E f
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*CLm q H n₀ LG Lc (2097152-n₀-LG-Lc-E) f Ts
def AVA (q:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):Prop:=
 (1048575*(6032+2472)+2472*MW<=AA7 n₀ LG Lc E f)/\
 (1048575*(6032+2472-5)+2471*MW<=AA7 n₀ LG Lc E f-(t+5242874))/\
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
 lia
private theorem uzg (q W WF MW:ℕ) (n₀ LG Lc E f Ts:ℤ)
  (w:(W:ℤ)=AA7 n₀ LG Lc E f)
  (pass:AVA q ((WF:ℤ)-5242874) n₀ LG Lc E f Ts MW):
  1048575*(6032+2472)+2472*MW<=W/\1048575*(6028+2471)+2471*MW<=W-WF/\WF<=W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<-w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem FEv (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
  q*(6032+2472)+h*2472<=AZz q+1/\q*(6032+2472-5)+h*2471<=AZz q-H+1/\H<=AZz q:=by
 rcases hq with rfl | rfl<;>simp only[AZz]<;>omega
private theorem upv (q h W MW:ℕ):
  AhM 1048575 W 2472 q (AZz q) 6032 MW h 1=AgX q h W MW:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[AgX,AZz]
private theorem upn (q H h W WF MW:ℕ) (hWF:WF<=W) (hH:H<=AZz q):
  AhM 1048575 (W-WF) 2471 q (AZz q-H) 6028 MW h 2=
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
  Qc 1950 2471=5938112375/\Sv 1950 2471=13726304690150:=
 ubt.O3 (by decide+kernel)
private theorem umn:
  Qc 1951 2471=5944837472/\Sv 1951 2471=13745377287656:=
 ubt.O3 (by decide+kernel)
private theorem Dza:
  Qc 1952 2471=5951566992/\Sv 1952 2471=13764468293688:=
 ubt.O3 (by decide+kernel)
private theorem CiK:
  Qc 1952 2472=5953473120/\Sv 1952 2472=13771659479256:=
 ubt.O3 (by decide+kernel)
private theorem usM:
  Qc 3022 2471=15863332087/\Sv 3022 2471=47034263175128:=
 ubt.O3 (by decide+kernel)
private theorem Dzq:
  Qc 3024 2472=15891840524/\Sv 3024 2472=47145570308102:=
 ubt.O3 (by decide+kernel)
private theorem usO:
  Qc 2602 2472=11310553875/\Sv 2602 2472=30600607867976:=
 ubt.O3 (by decide+kernel)
private theorem usN:
  Qc 2599 2471=11277751096/\Sv 2599 2471=30486050687234:=
 ubt.O3 (by decide+kernel)
private theorem umq:
  Qc 2258 2472=8225925612/\Sv 2258 2472=20534300062659:=
 ubt.O3 (by decide+kernel)
private theorem usL:
  Qc 2256 2471=8207120072/\Sv 2256 2471=20473688712956:=
 ubt.O3 (by decide+kernel)
private theorem umr:
  Qc 2257 2471=8215245272/\Sv 2257 2471=20498912394248:=
 ubt.O3 (by decide+kernel)
attribute [local irreducible] Qc Sv in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=AZz q
  AMd q T H 2258 2-AMd q T H 1952 2+
   (850068*((T:ℤ)+1)+8036292870*H)<=
  AMd q T H 2258 1-AMd q T H 1952 1+
   (2550204*((T:ℤ)+1)+8305114380*H):=by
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
 have src:=(ufl 1048575 wt 2472 q T 6032 MW h (by decide) (by simpa only [Nat.mul_comm MW] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2471 q (T-H) 6028 MW h (by decide) (by simpa only [Nat.mul_comm MW] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi Kw
 have ex:=Bcj (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.ATL 3024 2472 1072 6032 (T+2472*H)):ℤ)
   =3782016*((T:ℤ)+2472*H+1):=by
  rw[ubo.CRD 3024 2472 1072 6032 _ (by decide) (by decide)]
  norm_num[uf4.Epj,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi AAq t n₀ LG Lc nE nF Ata MW pass
 rw[<-uzd (wt:ℤ) f.WF q H h t n₀ LG Lc nR nE nF Ata MW EXg weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[Asi,CiJ,show wY=1048575 from rfl,
  show 2472-1=2471 by decide,show 6032-4=6028 by decide,
  show 6032+2472=8504 by decide,Nat.cast_add,Nat.cast_mul]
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
  -1073918159710+4000000*t+7150966*n₀+3537956*LG-3881738*Lc-72678*E+148109*f+912789*Ts-820237*MW<=0:=by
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
  (hh:4096637*262144+10000000+820237*MW<=4000000*t+7150967*n₀+3537957*LG-3881737*Lc+148104*f+912789*Ts-72677*E):0<uos q A0z t n₀ LG Lc E f Ts MW:=by
 by_contra! KG
 have hc:=ux3 q hq A0z Sf TI hn3 hE Clj hf hr KG
 linarith only[hc,hh,Clj,hf,hr,hE,Sf,TI,hn3,EIB,Clc,EsK,GX6]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (ht0:0<=t) (CI7:t<=428676)
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Bmi:0<=MW)
  (h1:t+2*(n₀+LG)<=531402) (FRc:E+Lc<=289413) (Bjp:MW<=t)
  (hf:0<=f) (hr:0<=Ts) (BDv:Ts<=f)
  (Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (BzH:E+3*Lc<=289413)
  (DAY:1000*t+1278*(2*n₀+LG)<=317876000+1210*Lc) (Clc:f<=45000)
  (HXd:MW<=265000∨(n₀+LG<=1000∧95000<=Lc∧MW<=267000))
  (CRw:4096637*262144+10000000+820237*MW<=4000000*t+7150967*n₀+3537957*LG-3881737*Lc+148104*f+912789*Ts-72677*E):
  AVA q t n₀ LG Lc E f Ts MW:=by
 unfold AVA
 refine ⟨?_,?_,?_⟩
 .unfold AA7;rcases HXd with h|⟨h,i,j⟩
  . lia
  . linarith only [h,i,j,BzH,hf]
 .unfold AA7;rcases HXd with h|⟨h,i,j⟩
  . lia
  . linarith only [h,i,j,BzH,hf,CI7]
 .have sx:n₀+LG<=265701:=OC ht0 h1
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADd
end
section UnitBetaBase60
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ubl ubY ubY.Mt u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L
private theorem MP (k:ℕ) (a H ρ τ ApF θ γ m p:ℤ)
  (an:0<=a) (Hn: -1<=H) (D2Y:2<=k->0<=H) (τn:0<=τ)
  (yn:ApF=(if 0<τ then 1 else 0)) (det:γ=a+2*ρ)
  (OtV:m+ufX k<=2*p)
  (OwT:5*m+uhx k<=2*θ)
  (tri:min (θ-m) p<=1+γ)
  (unique:a+3+ApF+4*ρ-8*τ<a-4*m ->
   a+3+ApF+4*ρ-8*τ<1+H-2*m ->
   ufX k<=a+3+ApF+4*ρ-8*τ):
  (1<=k->0<=γ)/\ -1<=γ/\(0<=m→m<=2*γ+2-ufX k):=by
 have e:ufX k<=uhx k:=by
  simp only[ufX,uhx]
  split_ifs<;>omega
 have nonneg_m (hm:0<=m):m<=2*γ+2-ufX k:=by omega
 have neg_m (hm:m<0):ufX k<=a+3+ApF+4*ρ-8*τ:=by
  have cA:ufX k<=a-4*m:=by
   unfold ufX
   split_ifs<;>omega
  have cB:ufX k<=1+H-2*m:=by
   unfold ufX
   split_ifs with hi pos
   .have:=D2Y hi;omega
   .omega
   .omega
  by_contra! low
  have:=unique (by omega) (by omega)
  omega
 refine ⟨?_,?_,nonneg_m⟩
 .intro hk
  by_cases hm:0<=m
  .have h:=nonneg_m hm
   unfold ufX at h
   split_ifs at h<;>omega
  .have h:=neg_m (by omega)
   unfold ufX at h
   split_ifs at h<;>split_ifs at yn<;>omega
 .by_cases hm:0<=m
  .have h:=nonneg_m hm
   unfold ufX at h
   split_ifs at h<;>omega
  .have h:=neg_m (by omega)
   unfold ufX at h
   split_ifs at h<;>split_ifs at yn<;>omega
private theorem MT {m c p θ γ:ℤ} (hp:m+c<=2*p) (ht:min (θ-m) p<=1+γ):
  min ((m+c+1)/2) (θ-m)<=1+γ:=by
 omega
theorem GBZ {D:Mt} {S:Ra D}
  {p q r:Fld[X]} (B:A0x S p q r) (i:I) (small:D.k i<=4)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  ∃ AKn:Fld[X],AKn.derivative=0/\(X-C x)^8∣AKn-C (D.y i)/\
   iV S+KT AKn≠0/\
   CGy (D.k i) ((D.gj 2).rootMultiplicity x)
    (ord x (KT (D.gj 1)/KT LY))
    (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x)
    (q.rootMultiplicity x) (ord x B.AUp) (-ord x (iV S+KT AKn))/\
   (D.k i=3->2<=ord x (KT (D.gj 1)/KT LY))/\
   (D.k i=3->((D.gj 2).rootMultiplicity x:ℤ)=1 ->
    0<= -ord x (iV S+KT AKn) ->
    -ord x (iV S+KT AKn)<=2*ord x B.AUp-5)/\
   20*(-ord x B.R)<=7*((D.gj 2).rootMultiplicity x:ℤ)+16*(B.d.rootMultiplicity x:ℤ)+20/\
   (12*(-ord x B.R)<=4*((D.gj 2).rootMultiplicity x:ℤ)+9 \/
    20*(-ord x B.R)+3*ord x (KT (D.gj 1)/KT LY)<=
     7*((D.gj 2).rootMultiplicity x:ℤ)+16*(B.d.rootMultiplicity x:ℤ)+10):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let M:=LY
 let k:=D.k i
 let δ:=S.p.comp (X^2)
 have nz (P:Fld[X]) (hn:P≠0):KT P≠0:=
  fun y=>hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
 have an:=D.ucc
 have md:=ue4.1
 have lc:=ue4.2.1
 have Gzj:M.derivative≠0:=by rw[md];exact C_ne_zero.mpr lc
 have mn:M≠0:=fun y=>Gzj (by rw[y,derivative_zero])
 have GYv:M.rootMultiplicity x=1:=by
  have h:=(rootMultiplicity_pos mn).mpr (ujw i)
  have u:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x Gzj
  rw[md,rootMultiplicity_C] at u
  change 0<M.rootMultiplicity x at h
  exact OC u h
 have Efw:ord x (KT M)=1:=by rw[AKm,GYv,Nat.cast_one]
 let v:=iV S
 obtain ⟨AKn,flat,Bkz,Ve,he,pne,rne⟩:=IBU x (D.y i)
  (KT a) (KT b) (KT c) (KT p) (KT q) (KT r) v
  (nz _ an) (nz _ qn)
 let V:=v+KT AKn
 change V≠0 at Ve
 let U:=S.R+δ*AKn
 let h:=D.f1.eval AKn
 let P:=p+q*AKn
 let rr:=r+q*AKn^2
 have hf:h=a*AKn^4+b*AKn^2+c:=by
  unfold h
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
  ring
 have hn:h≠0:=fun y=>
  he (by simpa only [hf,map_add,map_mul,map_pow,map_zero] using congrArg KT y)
 have pn:P≠0:=fun y=>
  pne (by simpa only [P,map_add,map_mul,map_zero] using congrArg KT y)
 have rn:rr≠0:=fun y=>
  rne (by simpa only [rr,map_add,map_mul,map_pow,map_zero] using congrArg KT y)
 have dn:δ≠0:=fun y=>S.hp ((uhb _).mp y)
 have Vq:V=KT U/KT δ:=by
  have:=nz _ dn
  unfold V U v iV
  simp only[map_add,map_mul]
  change KT S.R/KT δ+KT AKn=_
  field_simp
 have un:U≠0:=fun y=>Ve (by rw[Vq,y,map_zero,zero_div])
 obtain ⟨cp,cr⟩:=Jpn S i small p q r AKn flat Bkz un p2 q2 r2 pn rn
 let m:= -ord x V
 let aa:=(a.rootMultiplicity x:ℤ)
 let H:=ord x (KT b/KT M)
 let ρ:=ord x B.R
 let τ:=(B.d.rootMultiplicity x:ℤ)
 let ApF:=(B.source.rootMultiplicity x:ℤ)
 let θ:=(q.rootMultiplicity x:ℤ)
 let γ:=ord x B.AUp
 have A3S:H=(b.rootMultiplicity x:ℤ)-1:=by
  unfold H
  rw[uo4 x bn mn,GYv,Nat.cast_one]
 have hC:=(le_rootMultiplicity_iff hn).mpr (G3M i small AKn Bkz)
 have hB:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 change 2*k-1<=h.rootMultiplicity x at hC
 change 2*k-3<=b.rootMultiplicity x at hB
 have D2Y:2<= k->0<= H:=by rw[A3S];clear * - hB;omega
 have LI:k=3->2<= H:=by rw[A3S];clear * - hB;omega
 have c0:ufX k<=(h.rootMultiplicity x:ℤ):=by
  unfold ufX
  clear * - hC;split_ifs<;>omega
 have GeX:KT rr=KT q*V^2:=by
  simp only[rr,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[B.BIi]
  dsimp only[v]
  ring
 have BSt:=congrArg (ord x) GeX
 rw[AKm,Tp _ (nz _ qn) (pow_ne_zero 2 Ve),Vj _ Ve,AKm] at BSt
 have IyI:(rr.rootMultiplicity x:ℤ)=θ-2*m:=by
  rw[BSt]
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
  rw[IyI] at cr
  dsimp only[m] at cr ⊢
  exact OB cr
 have EXE:m+ufX k<=2*(P.rootMultiplicity x:ℤ):=by
  unfold ufX
  clear * - cp' hC;split_ifs<;>omega
 have Dm8:5*m+uhx k<=2*θ:=by
  unfold uhx
  clear * - cr' hC hB;split_ifs<;>omega
 have GVO:(KT P)^2+KT q*KT rr=(KT M)^2*B.AUp^2:=by
  simp only[P,rr,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination B.oA+
   CharTwo.two_eq_zero (R:=E)*(KT q)^2*(KT AKn)^2
 have Il9:KT q*V+KT P=KT M*B.AUp:=by
  rw[GeX] at GVO
  have eq:(KT q*V+KT P)^2=(KT M*B.AUp)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   linear_combination GVO
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z=>z.trans (CharTwo.neg_eq _))
 have tri:=(u44 x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
  (mul_ne_zero (nz _ mn) B.B40) Il9).1
 rw[Tp _ (nz _ qn) Ve,Tp _ (nz _ mn) B.B40,Efw,
  AKm,AKm] at tri
 have E1s:min (θ-m) (P.rootMultiplicity x:ℤ)<=1+γ:=by
  dsimp only[θ,m,γ]
  exact OB tri
 have Lq:k=3->aa=1->0<=m→m<=2*γ-5:=by
  intro hk ha hm
  have K7:(5:ℤ)<=(h.rootMultiplicity x:ℤ):=OC hk hC
  have hB3:(3:ℤ)<=(b.rootMultiplicity x:ℤ):=OC hk hB
  have N0:m+7<=2*(P.rootMultiplicity x:ℤ):=by clear * - cp' K7 ha hk;omega
  have N1:5*m+9<=2*θ:=by clear * - cr' hB3 K7 hk;omega
  clear * - E1s N0 N1 hm;omega
 obtain ⟨gc,gc4,rootForm⟩:=B.FEN
 have FRW:gc≠0:=fun z=>lc (by rw[<-gc4,z,zero_pow (by decide)])
 have GWP:γ=aa+2*ρ:=by
  unfold γ
  rw[rootForm,
   Tp _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr FRW)) B.A3X)),
   Vj _ (mul_ne_zero (nz _ (C_ne_zero.mpr FRW)) B.A3X),
   Tp _ (nz _ (C_ne_zero.mpr FRW)) B.A3X,
   AKm,AKm,rootMultiplicity_C]
  simp only[aa,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
 have Eac:ApF=(if 0<τ then 1 else 0):=by
  have cl:=G1d M B.d B.e B.source (LY.coeff 1) lc B.coprime
   B.DD1 B.EpV x
  by_cases hd:B.d.eval x=0
  .have pos:=(rootMultiplicity_pos B.By2).mpr hd
   have vv:=((cl.1 hd).2.2 (ujw i))
   have JgX:0<τ:=by
    change (0:ℤ)<(B.d.rootMultiplicity x:ℤ)
    exact_mod_cast pos
   have AQK:ApF=1:=by change ((B.source.rootMultiplicity x):ℤ)=1;rw[vv,Nat.cast_one]
   rw[AQK,ite_eq_left JgX]
  .have ev:B.source.eval x≠0:=by
    rw[B.DD1,eval_add,eval_mul,eval_pow,eval_pow,ujw i,zero_mul,zero_add]
    exact pow_ne_zero 8 hd
   have t0:τ=0:=by
    change ((B.d.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero hd,Nat.cast_zero]
   have y₀:ApF=0:=by
    change ((B.source.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero ev,Nat.cast_zero]
   rw[y₀,ite_eq_right (OB t0)]
 have D3Y:B.source≠0:=by
  intro z
  have d:=B.EpV
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.Csv) d.symm
 let f₁:=ABB (udN D)/(KT B.e)^4
 have DQN:f₁≠0:=div_ne_zero B.FpF (pow_ne_zero 4 (nz _ B.Csv))
 have D1H:=congrArg (ord x) B.FkG
 change ord x (KT q)=ord x (f₁*(KT B.d)^4) at D1H
 rw[Tp _ DQN (pow_ne_zero 4 (nz _ B.By2)),Vj _ (nz _ B.By2),
  AKm,AKm] at D1H
 have fb:udN D=KT a*(KT b/KT M):=by
  unfold udN a b M
  rw[map_mul,mul_div_assoc]
 have ff:=congrArg (ord x) B.GRR
 change ord x (KT (C (LY.coeff 1))*udN D)=
  ord x (f₁^2*KT B.source) at ff
 rw[fb,Tp _ (nz _ (C_ne_zero.mpr lc)) (mul_ne_zero (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn))),
  Tp _ (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn)),Tp _ (pow_ne_zero 2 DQN) (nz _ D3Y),
  Vj _ DQN,AKm,rootMultiplicity_C,AKm,AKm] at ff
 have Fl6:2*θ=aa+H-ApF+8*τ:=by
  norm_num only [Nat.cast_ofNat] at D1H ff
  change θ=ord x f₁+4*τ at D1H
  change 0+(aa+H)=2*ord x f₁+ApF at ff
  exact OC ff D1H
 let BXT:=KT a*V^4
 let A8U:=KT b*V^2
 let CMy:=KT a*(KT M)^3*KT B.source*B.R^4/(KT B.d)^8
 have FIm:BXT≠0:=mul_ne_zero (nz _ an) (pow_ne_zero 4 Ve)
 have FIn:A8U≠0:=mul_ne_zero (nz _ bn) (pow_ne_zero 2 Ve)
 have FIo:CMy≠0:=div_ne_zero
  (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ D3Y))
   (pow_ne_zero 4 B.A3X))
  (pow_ne_zero 8 (nz _ B.By2))
 have sum:KT h=BXT+A8U+CMy:=by
  simp only[hf,map_add,map_mul,map_pow]
  rw[B.FkS]
  unfold BXT A8U CMy
  rw[show V^4=v^4+(KT AKn)^4 from add_pow_char_pow v (KT AKn) 2 2,
   show V^2=v^2+(KT AKn)^2 from add_pow_char v (KT AKn) 2]
  dsimp only[a,b,M,v]
  ring
 have I6E:ord x BXT=aa-4*m:=by
  unfold BXT
  rw[Tp _ (nz _ an) (pow_ne_zero 4 Ve),Vj _ Ve,AKm]
  dsimp only[aa,m]
  ring
 have I6F:ord x A8U=1+H-2*m:=by
  unfold A8U
  rw[Tp _ (nz _ bn) (pow_ne_zero 2 Ve),Vj _ Ve,AKm,A3S]
  dsimp only[m]
  ring
 have Ikk:ord x CMy=aa+3+ApF+4*ρ-8*τ:=by
  unfold CMy
  rw[AOi _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn)))
    (nz _ D3Y)) (pow_ne_zero 4 B.A3X)) (pow_ne_zero 8 (nz _ B.By2)),
   Tp _ (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ D3Y))
    (pow_ne_zero 4 B.A3X),
   Tp _ (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ D3Y),
   Tp _ (nz _ an) (pow_ne_zero 3 (nz _ mn)),
   Vj _ (nz _ mn),Vj _ B.A3X,Vj _ (nz _ B.By2),
   Efw,AKm,AKm,AKm]
  dsimp only[aa,ApF,ρ,τ]
  ring
 have low (u:ℤ) (low:u91 u (aa-4*m) (1+H-2*m) (aa+3+ApF+4*ρ-8*τ)):
   ord x (KT h)=u:=by
  rw[<-I6E,<-I6F,<-Ikk] at low
  rcases low with ⟨rfl,AdM,Af5⟩ | ⟨rfl,AdM,Af5⟩ | ⟨rfl,AdM,Af5⟩
  .rw[sum,u2Z x FIm FIn FIo AdM Af5]
  .rw[sum,add_comm BXT A8U,u2Z x FIn FIm FIo AdM Af5]
  .rw[sum,show BXT+A8U+CMy=CMy+BXT+A8U by ring,u2Z x FIo FIm FIn AdM Af5]
 have deriv (P:Fld[X]) (Pn:P≠0) (n:ℕ) (divides:(X-C x)^n*δ∣(P*U).derivative)
   (odd:(ord x (KT P*V)) % 2=1):(n:ℤ)<=ord x (KT P*V)-1:=by
  have der:=uq2 x (mul_ne_zero (nz _ Pn) Ve) odd
  have f:KT P*V=KT (P*U)/KT δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[f] at der ⊢
  have cb:=u8Q x (P*U) δ dn (uif _) n divides
  exact cb.elim (fun z=>(der.1 z).elim) (fun le=>by rw[der.2] at le;exact le)
 obtain ⟨dc,db,da⟩:=u0q S i small AKn flat Bkz
 have unique (u:ℤ) (least:u91 u (aa-4*m) (1+H-2*m) (aa+3+ApF+4*ρ-8*τ)):
   ufX k<=u/\((u-m) % 2=1->(uz6 k:ℤ)<=u-m-1):=by
  have mu:=low u least
  refine ⟨by rw[AKm] at mu;clear * - mu c0;omega, ?_⟩
  intro odd
  have prod:=Tp x (nz _ hn) Ve
  rw[mu] at prod
  have prod':ord x (KT h*V)=u-m:=by
   rw[prod];dsimp only[m];ring
  have nle:uz6 k<=2*k:=by unfold uz6;clear * - k;split_ifs<;>omega
  have cb:=deriv h hn (uz6 k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
   (by rw[prod'];exact odd)
  rw[prod'] at cb
  exact cb
 have GWC:ord x (KT a*V)=aa-m:=by
  rw[Tp x (nz _ an) Ve,AKm];dsimp only[aa,m];ring
 have EXY:ord x (KT b*V)=1+H-m:=by
  rw[Tp x (nz _ bn) Ve,AKm,A3S];dsimp only[m];ring
 have ap:aa-m<0->(aa-m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(aa-m) % 2=1:=OB contra
  have hh:=deriv a an (2*k-4) da (by rw[GWC];exact odd)
  rw[GWC] at hh;clear * - lt hh;omega
 have bp:1+H-m<0->(1+H-m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(1+H-m) % 2=1:=OB contra
  have hh:=deriv b bn (2*k-2) db (by rw[EXY];exact odd)
  rw[EXY] at hh;clear * - lt hh;omega
 have bh:2<=k->(1+H-m) % 2=1->2<=H-m:=by
  intro hi odd
  have hh:=deriv b bn (2*k-2) db (by rw[EXY];exact odd)
  rw[EXY] at hh;clear * - hi hh;omega
 have Dbd:0<=aa:=Int.natCast_nonneg _
 have Ea2:0<=τ:=Int.natCast_nonneg _
 have Izd:0<=θ:=Int.natCast_nonneg _
 have hlo: -1<= H:=by rw[A3S];clear * - A3S;omega
 have AoU:=MP k aa H ρ τ ApF θ γ m (P.rootMultiplicity x)
  Dbd hlo D2Y Ea2 Eac GWP EXE Dm8 E1s
  (fun ACX AM1=>(unique _ (Or.inr (Or.inr ⟨rfl,ACX,AM1⟩))).1)
 have Imt:min ((m+ufX k+1)/2) (θ-m)<=1+γ:=
  MT EXE E1s
 have source:KT B.source=KT M*(KT B.e)^8+(KT B.d)^8:=by
  simpa only [M,map_add,map_mul,map_pow] using congrArg KT B.DD1
 have full:KT h=KT a*V^4+KT b*V^2+
   KT a*(KT M)^3*(KT M*(KT B.e)^8+(KT B.d)^8)*
    B.R^4/(KT B.d)^8:=by
  simpa only [BXT,A8U,CMy,source] using sum
 have co:ufX k<=ord x (KT h):=by rw[AKm];exact c0
 have LC:12*(-ρ)<=4*aa+9 \/20*(-ρ)+3*H<=7*aa+16*τ+10:=by
  have yo:0<=ApF:=Int.natCast_nonneg _
  have wr:5*(-ord x V)+(uhx k-8*τ)<=ord x (KT a)+ord x (KT b)-1:=by
   rw[AKm,AKm]
   change 5*m+(uhx k-8*τ)<=aa+(b.rootMultiplicity x:ℤ)-1
   clear * - A3S Dm8 yo Fl6;omega
  have both:=JiW x (KT a) (KT b) (KT h) V
   (KT M) (KT B.d) (KT B.e) B.R (ufX k) (uhx k-8*τ)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.By2) B.A3X Efw co full wr
  rw[AKm,AKm] at both
  change 4*(-ρ)+ufX k-3<=aa \/
   20*(-ρ)<=7*aa-3*((b.rootMultiplicity x:ℤ)-1)+10-2*(uhx k-8*τ) at both
  rw[<-A3S] at both
  unfold ufX uhx at both
  clear * - both Dbd
  split_ifs at both<;>omega
 have poleBound (Qw:ρ<0):20*(-ρ)<=7*aa+uqe k+16*τ:=by
  have yo:0<=ApF:=Int.natCast_nonneg _
  have wr:5*(-ord x V)+(uhx k-8*τ)<=ord x (KT a)+ord x (KT b)-1:=by
   rw[AKm,AKm]
   change 5*m+(uhx k-8*τ)<=aa+(b.rootMultiplicity x:ℤ)-1
   clear * - A3S Dm8 yo Fl6;omega
  have both:=JiW x (KT a) (KT b) (KT h) V
   (KT M) (KT B.d) (KT B.e) B.R (ufX k) (uhx k-8*τ)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.By2) B.A3X Efw co full wr
  rw[AKm,AKm] at both
  change 4*(-ρ)+ufX k-3<=aa \/
   20*(-ρ)<=7*aa-3*((b.rootMultiplicity x:ℤ)-1)+10-2*(uhx k-8*τ) at both
  rw[<-A3S] at both
  unfold ufX uhx at both
  unfold uqe
  split_ifs at both ⊢ with high one
  .have:=D2Y high;clear * - this Dbd Qw both Ea2;omega
  .clear * - hlo Dbd Qw both Ea2;omega
  .clear * - hlo Dbd Qw both Ea2;omega
 have offRoot (HaY:τ=0) (Qw:ρ<0):20*(-ρ)<=7*aa+uqe k:=by
  simpa only[HaY,mul_zero,add_zero] using poleBound Qw
 have L8:20*(-ρ)<=7*aa+16*τ+20:=by
  by_cases p:ρ<0
  .have b:=poleBound p
   have h:uqe k<=20:=by unfold uqe;split_ifs<;>decide
   exact OC h b
  clear * - p Dbd Ea2;omega
 exact ⟨AKn,flat,Bkz,Ve,
  ⟨Dbd,hlo,D2Y,Ea2,Eac,Izd,Fl6,GWP,
   AoU.1,AoU.2.1,AoU.2.2,Imt,Dm8,ap,bp,bh,unique,offRoot⟩,
  LI,Lq,L8,LC⟩
theorem SOu {k:ℕ} {a H ρ τ ApF θ γ m:ℤ}
  (B:CGy k a H ρ τ ApF θ γ m) (hk:k<=3)
  (K5:k=3→a=1/\0<ρ)
  (Ls:k=3->2<=H)
  (L6:k=3→a=1->0<=m→m<=2*γ-5):
  0<=DZa k a ρ τ/\
  (k=0->1<=DZa k a ρ τ)/\
  (k=3->6<=DZa k a ρ τ)/\
  (τ=0→a % 2=1->1<=DZa k a ρ τ):=by
 have ha:=B.CcT
 have hH:=B.Avg
 have hτ:=B.FC5
 have hy:=B.CWO
 have hθ:=B.Bow
 have hγ:=B.DY5
 have hw:=B.CWK
 unfold DZa BIk u6J
 by_cases hτ0:τ=0
 .subst hτ0
  have hy0:ApF=0:=by simpa using hy
  interval_cases k
  .by_cases hρ:ρ<0
   .have hp:=B.EpU rfl hρ
    norm_num[uqe] at hp
    by_cases ha5:5<=a
    .lia
    .interval_cases a<;>lia
   .lia
  .by_cases hρ:ρ<0
   .have hp:=B.EpU rfl hρ
    norm_num[uqe] at hp
    by_cases ha5:5<=a
    .lia
    .interval_cases a<;>lia
   .lia
  .by_cases hρ:ρ<0
   .have hp:=B.EpU rfl hρ
    norm_num[uqe] at hp
    by_cases ha5:5<=a
    .lia
    .interval_cases a<;>lia
   .lia
  .obtain ⟨ha1,hρp⟩:=K5 rfl
   lia
 .have K3:0<τ:=by lia
  have hy1:ApF=1:=by rw[hy,ite_eq_left K3]
  have Csy:=B.third_term_alternative
  rw[hy1] at Csy hθ
  interval_cases k
  .norm_num[ufX,uhx] at Csy hw
   rcases Csy with h1 | h2 | h3
   .by_cases hm:0<=m
    .have hp:=B.DPJ hm
     norm_num[ufX] at hp
     lia
    .lia
   .lia
   .lia
  .norm_num[ufX,uhx] at Csy hw
   rcases Csy with h1 | h2 | h3
   .by_cases hm:0<=m
    .have hp:=B.DPJ hm
     norm_num[ufX] at hp
     lia
    .lia
   .lia
   .lia
  .have hH0:0<=H:=B.Fkp (by omega)
   norm_num[ufX,uhx] at Csy hw
   rcases Csy with h1 | h2 | h3
   .by_cases hm:0<=m
    .have hp:=B.DPJ hm
     norm_num[ufX] at hp
     lia
    .lia
   .lia
   .lia
  .obtain ⟨ha1,hρp⟩:=K5 rfl
   have hH2:2<=H:=Ls rfl
   norm_num[ufX,uhx] at Csy hw
   rcases Csy with h1 | h2 | h3
   .by_cases hm:0<=m
    .have hp:=L6 rfl ha1 hm
     lia
    .lia
   .lia
   .lia
theorem SOs {a H ρ τ ApF θ γ m:ℤ}
  (B:DOz a H ρ τ ApF θ γ m)
  (DFj:τ=0->ρ<0->DY2 a H ρ ApF):
  0<=BIk a ρ τ/\
  (τ=0→a % 2=1->1<=BIk a ρ τ)/\
  (0<τ->BIk a ρ τ=0→a % 2=1->ρ<= -2/\7<=a/\(4∣τ->19<=a)):=by
 have ha:=B.CcT
 have hH:=B.FCu
 have hτ:=B.HRX
 have hy:=B.CWO
 have hγ:=B.DY5
 have hθ:=B.Bow
 have hm:=B.OKT
 have N5:=B.OJB
 have hp:=B.DPJ
 have hw:=B.CWK
 have Csy:=B.EGA
 unfold BIk
 by_cases hτ0:τ=0
 .subst hτ0
  refine ⟨?_,?_,fun h=>by lia⟩
  .by_cases hρ:ρ<0
   .rcases DFj rfl hρ with h1 | ⟨_,h2⟩ | ⟨_,h3⟩<;>lia
   .lia
  .intro _ A1z
   by_cases hρ:ρ<0
   .rcases DFj rfl hρ with h1 | ⟨_,h2⟩ | ⟨_,h3⟩<;>lia
   .lia
 .have K3:0<τ:=by lia
  have hy0:ApF=0:=B.Dyt K3
  rw[hy0] at hθ Csy
  have hD0:0<=8*a+20*ρ-8*τ:=by
   rcases Csy with h1 | h2 | h3<;>lia
  refine ⟨hD0,fun h=>by lia,?_⟩
  intro _ heq A1z
  have N2:2*τ-ρ<=m:=by
   rcases Csy with h1 | h2 | h3
   .exact h1
   .lia
   .lia
  have CRx:m=2*a+4*ρ:=by lia
  have N4:m+1<=a:=by
   by_contra! hlt
   have UA:a≠m:=by lia
   have D7M:=B.FDA (by omega)
   lia
  have Lo:ρ<= -2:=by lia
  have Mx:7<=a:=by lia
  refine ⟨Lo,Mx,?_⟩
  rintro ⟨q,hq⟩
  by_cases hρ6:ρ<= -6
  .lia
  .interval_cases ρ<;>lia
abbrev Bub (D:Mt):ℤ:=(D.Mg:ℤ)-5242874
private theorem MZ {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (G:CCg D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  let kd:=GAB S p0 m21
  1048576+(u90 data:ℚ)+4*data.e.natDegree=
   5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.AlU.natDegree/\
  ((D.gj 2).natDegree:ℚ)+2*(Mb data.R:ℚ)=
   S.p.natDegree+kd.AlU.natDegree+kd.M0s.natDegree-2097152:=by
 have w:=SSN data p0 m21 G.Brd G.C6X G.CRX G.Cin
 dsimp only at w ⊢
 rw[ujX,show 2*S.p.natDegree/2=S.p.natDegree by omega,<-S.RgH] at w
 have qI:(q.natDegree:ℤ)=1048576+u90 data+4*data.e.natDegree:=data.IZa
 have qQ:=congrArg (fun x:ℤ=>(x:ℚ)) qI
 have qL:(q.natDegree:ℚ)+2*S.D1.natDegree=
   5*(S.p.natDegree:ℚ)+(GAB S p0 m21).K1.natDegree+
    (GAB S p0 m21).AlU.natDegree:=by exact_mod_cast w.1
 have rL:=congrArg (fun x:ℤ=>(x:ℚ)) w.2
 have rQ:=congrArg (fun x:ℤ=>(x:ℚ)) data.degree_rootK
 push_cast at qQ rL rQ
 exact ⟨by linarith only[qQ,qL],by linarith only[rQ,rL]⟩
theorem IEP {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (G:CCg D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  8*((D.gj 2).natDegree:ℤ)+20*Mb data.R+
   (data.source.natDegree:ℤ)-8*(data.e.natDegree:ℤ)<=8*Bub D-24/\
  ((D.gj 2).natDegree:ℤ)<=Bub D:=by
 let kd:=GAB S p0 m21
 obtain ⟨hlink1,hlink2⟩:=MZ data G p0 m21
 have LL:=data.degree_coefficient_source G.middle
 have Lw:((D.gj 2).natDegree:ℚ)+(D.gj 1).natDegree-2097152=
   2*(u90 data:ℚ)+data.source.natDegree:=by
  have:=congrArg (fun x:ℤ=>(x:ℚ)) LL
  push_cast at this
  exact this
 have Lx:((D.gj 1).natDegree:ℚ)=2*(kd.K1.natDegree:ℚ)+kd.g2t.natDegree:=by
  exact_mod_cast kd.SRt
 have K8:(D.APd.natDegree:ℚ)=
   4*(S.D1.natDegree:ℚ)+8*(kd.AlU.natDegree:ℚ)+
    10*(kd.M0s.natDegree:ℚ)+kd.g2t.natDegree:=by
  exact_mod_cast kd.SRp
 have h5:5*wY<=D.Mg+1:=by
  have h:=D.ARc
  change 5242875<=D.Mg+1 at h
  norm_num[wY]
  omega
 have W3:20*wY<=8*D.Mg:=by
  norm_num[wY] at h5 ⊢
  omega
 have Kj:(D.APd.natDegree:ℤ)<=8*(D.Mg:ℤ)-20*(wY:ℤ)+4+((D.gj 2).natDegree:ℤ):=by
  have h:=(Nat.cast_le (α:=ℤ)).mpr D.G3F
  simp only[Nat.cast_add,Nat.cast_sub W3,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h
 have K9:(D.APd.natDegree:ℚ)<=8*(D.Mg:ℚ)-20971500+4+((D.gj 2).natDegree:ℚ):=by
  have:=(Int.cast_le (R:=ℚ)).mpr Kj
  push_cast [show wY=1048575 by rfl] at this
  exact this
 have Mr:8*((D.gj 2).natDegree:ℚ)+20*(Mb data.R:ℚ)+
   (data.source.natDegree:ℚ)-8*(data.e.natDegree:ℚ)<=
   8*((D.Mg:ℚ)-5242874)-24:=by
  change 1048576+(u90 data:ℚ)+4*data.e.natDegree=
   5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.AlU.natDegree at hlink1
  change ((D.gj 2).natDegree:ℚ)+2*(Mb data.R:ℚ)=
   S.p.natDegree+kd.AlU.natDegree+kd.M0s.natDegree-2097152 at hlink2
  linarith only[hlink1,hlink2,Lw,Lx,K8,K9]
 have hU:8*((D.gj 2).natDegree:ℤ)+20*Mb data.R+
   (data.source.natDegree:ℤ)-8*(data.e.natDegree:ℤ)<=8*Bub D-24:=by
  unfold Bub
  exact_mod_cast Mr
 have hα:((D.gj 2).natDegree:ℤ)<=Bub D:=by
  have h:=D.uh3 2
  change (D.gj 2).natDegree<=D.Mg+1-5*1048575 at h
  unfold Bub
  have hlo:5242875<=D.Mg+1:=D.ARc
  omega
 exact ⟨hU,hα⟩
noncomputable def uoo {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r):Finset L:=
 (Finset.univ:Finset I).map uh4 ∪
 Cw0 data ∪
 ((D.gj 2).map jK).roots.toFinset ∪
 ((data.source.map jK).roots.toFinset ∪ (q.map jK).roots.toFinset) ∪
 (ratModel (extend jK data.R)).num.roots.toFinset ∪
 (ratModel (extend jK data.R)).denom.roots.toFinset
theorem FW8 {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r):
  let s:=uoo data
  (∑ x∈s,Ayt D x)=((D.gj 2).natDegree:ℤ)/\
  (∑ x∈s,BfX data x)=Mb data.R/\
  (∑ x∈s,AlO data x)=262144+(data.e.natDegree:ℤ)/\
  (∑ x∈s,BFw data x)=(data.source.natDegree:ℤ)/\
  (∑ x∈s,Ayt D x % 2)=((Px (D.gj 2)).natDegree:ℤ):=by
 intro s
 have K4:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
 have K2:Cw0 data ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have L7:(ratModel (extend jK data.R)).num.roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inr hx)
 have L5:(ratModel (extend jK data.R)).denom.roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inr hx
 have LP:(∑ x∈s,Ayt D x)=((D.gj 2).natDegree:ℤ):=by
  have h:=ujo ((D.gj 2).map jK) s K4
  rw[natDegree_map_eq_of_injective (jK).injective] at h
  simp only[Ayt,<-Nat.cast_sum]
  exact_mod_cast h
 have Lg:(∑ x∈s,BfX data x)=Mb data.R:=by
  have h:=ujp (extend jK data.R) s L7 L5
  change (∑ x∈s,BfX data x)=Mb (extend jK data.R) at h
  rw[uec jK _ data.A3X] at h
  exact h
 have L9:(∑ x∈s,AlO data x)=262144+(data.e.natDegree:ℤ):=by
  have AQ2:∑ x∈Cw0 data,AlO data x=∑ x∈s,AlO data x:=by
   apply Finset.sum_subset K2
   intro x _ hnb
   have h0:¬ 0<AlO data x:=fun hp=>hnb ((ICg data x).mpr hp)
   have hnn:0<=AlO data x:=by unfold AlO;exact Int.natCast_nonneg _
   omega
  rw[<-AQ2,M5e data]
  exact_mod_cast data.GUU
 have Il3:(∑ x∈s,BFw data x)=(data.source.natDegree:ℤ):=by
  have inside:(data.source.map jK).roots.toFinset ⊆ s:=by
   intro x hx
   simp only[s,uoo,Finset.mem_union]
   exact Or.inl (Or.inl (Or.inr (Or.inl hx)))
  have h:=ujo (data.source.map jK) s inside
  rw[natDegree_map_eq_of_injective (jK).injective] at h
  simp only[BFw,<-Nat.cast_sum]
  exact_mod_cast h
 have LR:(∑ x∈s,Ayt D x % 2)=((Px (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc s K4
  have BHC:∀ x:L,Ayt D x % 2=(((((D.gj 2).map jK).rootMultiplicity x % 2:ℕ):ℤ)):=by
   intro x
   unfold Ayt
   exact (Int.natCast_emod _ 2).symm
  simp_rw[BHC]
  rw[<-Nat.cast_sum,<-h]
 exact ⟨LP,Lg,L9,Il3,LR⟩
theorem Jhr {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (i:I):
  BFw data (uh4 i)=(data.source.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold BFw
 rw[show uh4 i=jK (BinaryIRSProfile.domain i) from rfl,
  <-eq_rootMultiplicity_map (jK).injective]
theorem Mwo {D:Mt} {S:Ra D} {p q r:Fld[X]}
  {data:A0x S p q r} (F:BJm data):
  8*(∑ x∈uoo data,max 0 (AlO data x-(F.order:ℤ)))<=
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have K2:Cw0 data ⊆ uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have DnY:(∑ x∈uoo data,max 0 (AlO data x-(F.order:ℤ)))=
   ∑ x∈Cw0 data,(AlO data x-(F.order:ℤ)):=by
  rw[<-Finset.sum_subset K2]
  .apply Finset.sum_congr rfl
   intro x hx
   have AGG:0<AlO data x:=(ICg data x).mp hx
   rcases F.u45 x with ⟨q,hq⟩
   have AiW:(0:ℤ)<F.order:=by exact_mod_cast F.EqC
   have hq1:1<=q:=by nlinarith
   have hge:(F.order:ℤ)<=AlO data x:=by nlinarith
   exact max_eq_right (by omega)
  .intro x _ hnb
   have h0:¬ 0<AlO data x:=fun hp=>hnb ((ICg data x).mpr hp)
   have hnn:0<=AlO data x:=by unfold AlO;exact Int.natCast_nonneg _
   have AiW:(0:ℤ)<F.order:=by exact_mod_cast F.EqC
   exact max_eq_left (by omega)
 rw[DnY]
 have Bsu:=F.RtY
 have AiW:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.EqC
 have K6:(F.order:ℚ)≠0:=ne_of_gt AiW
 have Mp:(0:ℚ)<8*(F.order:ℚ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left Bsu Mp.le
 have EeF:8*(F.order:ℚ)*(∑ x∈Cw0 data,((AlO data x:ℚ)/(F.order:ℚ)-1))=
   8*(∑ x∈Cw0 data,((AlO data x:ℚ)-(F.order:ℚ))):=by
  rw[mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  field_simp[K6]
 have Gp8:8*(F.order:ℚ)*
   ((data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ)))=
   8*(data.e.natDegree:ℚ)+(data.source.natDegree:ℚ):=by
  field_simp[K6]
 rw[EeF,Gp8] at hmul
 have BHC:(8*(∑ x∈Cw0 data,(AlO data x-(F.order:ℤ))):ℚ)<=
   (8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):ℚ):=by
  push_cast
  exact hmul
 exact_mod_cast BHC
theorem IEY {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (G:CCg D p q r)
  (Kw:∀ i,D.k i<=3):
  (∑ x∈uoo data,Ccb D x)<=Bub D-2:=by
 let s:=uoo data
 have eq (x:L):2*(((q.map jK).rootMultiplicity x):ℤ)=
   Ayt D x+Ccb D x-BFw data x+8*AlO data x:=by
  rcases M8K data G.middle G.Brd G.C6X G.CRX G.Cin
    (fun i=>(Kw i).trans (by decide)) x with
   ⟨i,hi,m,hm,row,shape⟩ | ⟨out,m,row,poles⟩
  .exact row.Bow
  .exact row.Bow
 have sum:=Finset.sum_congr (rfl:s=s) (fun x _=>eq x)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
  <-Finset.mul_sum,<-Finset.mul_sum] at sum
 have deg:=uj9 (q.map jK) s
 rw[natDegree_map_eq_of_injective (jK).injective] at deg
 have bound:(∑ x∈s,(((q.map jK).rootMultiplicity x):ℤ))<=q.natDegree:=by exact_mod_cast deg
 have wr:(q.natDegree:ℤ)=1048576+u90 data+4*data.e.natDegree:=data.IZa
 unfold u90 at wr
 have cs:=data.degree_coefficient_source G.middle
 obtain ⟨hsa,_,hsτ,hsy,_⟩:=FW8 data
 have e:=D.uh3 1
 change (D.gj 1).natDegree<=D.Mg+1-3145725 at e
 have w0:5242874<=D.Mg:=by have h:=D.ARc;change 5242875<=D.Mg+1 at h;omega
 unfold s at sum bound
 unfold Bub
 have hi:((D.gj 1).natDegree:ℤ)+2<=(D.Mg:ℤ)-5242874+2097152:=by omega
 linarith only[sum,bound,wr,cs,hsa,hsτ,hsy,hi]
theorem SLY {D:Mt} {S:Ra D} {p q r:Fld[X]}
  {data:A0x S p q r} (F:BJm data) (h:¬ F.j<=2):
  (8:ℤ)∣(F.order:ℤ):=by
 have hh:8∣F.order:=by
  unfold BJm.order
  exact pow_dvd_pow 2 (show 3<=F.j by omega)
 exact_mod_cast hh
theorem IEV (i:I):
  LY≠0/\LY.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4
 have dn:LY.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:LY≠0:=fun z=>dn (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero LY
  (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (ujw i)
 exact ⟨nn,by omega⟩
theorem ICh {D:Mt} (i:I) (bn:D.gj 1≠0)
  (hi:1<=ord (BinaryIRSProfile.domain i) (KT (D.gj 1)/KT LY)):
  2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
 obtain ⟨mn,ms⟩:=IEV i
 have nz (P:Fld[X]) (hn:P≠0):KT P≠0:=
  fun y=>hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
 rw[AOi _ (nz _ bn) (nz _ mn),AKm,AKm,ms,Nat.cast_one] at hi
 omega
end ProximityPrize.SubmissionBinaryLower.ufn
end
end UnitBetaBase60
