import ProximityPrize.SubmissionBinaryLower.BPFix77c
import ProximityPrize.SubmissionBinaryLower.BPFix77b
import ProximityPrize.SubmissionBinaryLower.BPFix77a
import ProximityPrize.SubmissionBinaryLower.BPRows77
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x4
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x5
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyZero76
import ProximityPrize.SubmissionBinaryLower.CrossPrelude76
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OE" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OF" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADf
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
private theorem Q4:
  PU 1048575 2258 4504 2259=
   ![2552670,3842619240,0,4029272548273380,6824580378638037375,0,0,0]:=
 AGC (by decide+kernel)
private theorem Q6:
  PU 1048575 2258 4504 4505=
   ![7625261,20995586268,0,22015439223971108,69880782939517903440,0,0,0]:=AGB Q4 (by decide+kernel)
private theorem Q7:
  PU 1048575 2258 4504 6763=
   ![10174543,34397587375,1920034979,36068438697224086,144516916363653291130,11341423796603974778,10816038001997,2168200456581]:=AI6 Q6 (by decide+kernel)
theorem ufc:
  PU 1048575 2258 4504 6763=
   ![10174543,34397587375,1920034979,36068438697224086,144516916363653291130,11341423796603974778,10816038001997,2168200456581]:=
 Q7
private theorem Pn:
  PU 1048575 2257 4500 2258=
   ![2550411,3837518418,0,4023923956395141,6812503258176973713,0,0,0]:=
 AGC (by decide+kernel)
private theorem Po:
  PU 1048575 2257 4500 4500=
   ![7611726,20937171706,0,21954187192430812,69612967602938819488,0,0,0]:=AGB Pn (by decide+kernel)
private theorem Pq:
  PU 1048575 2257 4500 4501=
   ![7613983,20947328206,0,21964837041872416,69660891925426037488,0,0,0]:=AG9 Po (by decide+kernel)
private theorem Py:
  PU 1048575 2257 4500 6757=
   ![10161007,34326419646,1917483440,35993814016148304,144108589979552758484,11317301669885224996,10793033321856,2164357841856]:=AI6 Pq (by decide+kernel)
private theorem Q0:
  PU 1048575 2257 4500 6758=
   ![10161008,34326426403,1917485697,35993821101367322,144108637854377663110,11317317661224548622,10793048572405,2164362935905]:=AG9 Py (by decide+kernel)
theorem ufa:
  PU 1048575 2257 4500 6758=
   ![10161008,34326426403,1917485697,35993821101367322,144108637854377663110,11317317661224548622,10793048572405,2164362935905]:=
 Q0
open ucT.Weighted udo
abbrev base:ℕ:=1410
abbrev Asi:ℕ:=2258
abbrev AJv:ℕ:=1002
abbrev Au4:ℕ:=842
abbrev AiA:ℕ:=120
abbrev CiJ:ℕ:=4504
abbrev DzT:ℕ:=13536
abbrev CLl:ℕ:=14776118171
abbrev CL3:ℕ:=198200451
abbrev AZz (q:ℕ):=798224956*q
abbrev Bci (q:ℕ):=798319792*q
abbrev BYl (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):AQc:=
 ⟨true,724,10869707553,87,162,427923,7439995515,(if q=1 then 18307605916 else 32896290834),0,0⟩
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
theorem CxD {Kc Kl:I->K} {q:ℕ} {marks:Bool} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (many:ACO<=Az.card):
  W f marks<∑ i,if i∈Az then 2*ABd f i marks else 2*ATl f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem BfO (k r t b l:ℕ) (hk:k<=3)
  (eq:ALw (1410+r+t+b) k Asi<=l+2*r):
  (2*1410:ℤ)+2*t+2*b+Asi*(2*(k:ℤ)-1)<=l:=by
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
  (regular f).card*Fintype.card (ubo.ATL 2412 s 1002 J (T+s*H))+
  Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120))+
  Fintype.card (AJh wY (W f marks-f.WF) (s-1) q (T-UT q f.F) (J-4) d.natDegree (AND d))<
 Fintype.card (AJh wY (W f marks) s q T J d.natDegree (AND d))+
  (∑ i,Fintype.card (sS (ABd f i marks-f.k i) (s-1) q (T-H)))+
  Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120) ui7)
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
   yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\ABd f i marks=2412/\ATl f i marks=1002:=by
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
  (i:I) (UZ:i∈uhD f):ATl f i marks=120:=by
 have ex:yY f i:=by
  rcases Finset.mem_union.mp (u2y UZ) with ht | ACX
  .exact (ukj.mp ht).2.1
  .exact (uir.mp ACX).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[ATl,hr,UZ,AiA]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J T:ℕ)
  (h:∀ i,m i=2412):
  (∑ i,Fintype.card (ubo.ATL (m i) s 1002 J T))=
   Fintype.card R*Fintype.card (ubo.ATL 2412 s 1002 J T):=by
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
    (∑ j,Fintype.card (ubo.ATL (ABd f (r j) marks) s 1002 J (T+s*H)))+
    Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120))+
    Fintype.card (AJh wY (W f marks-AAE wY f.F) (s-1) q (T-UT q f.F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh wY (W f marks) s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (ABd f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120) ui7):=by
  rw[uzc _ s J _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact AN3
 have cover (i:I) (hi:i∈regular f):∃ j,r j=i/\(1002:ℕ)=AJv:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:ATl f i marks≠0):
   (∃ j,r j=i/\1002=ATl f i marks)\/(∃ j,e j=i/\120=ATl f i marks):=by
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
  (fun _=>1002) (fun _=>120) er cover Ya f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (regular f).card*Fintype.card (ubo.ATL 2412 s 1002 J (T+s*H))+
  Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120))+
  DZJ wY (W f marks-f.WF) (s-1) q (T-H) (J-4) MW h
 let rhs:=DZJ wY (W f marks) s q T J MW h+
  (∑ i,Fintype.card (sS (ABd f i marks-f.k i) (s-1) q (T-H)))+
  Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120) ui7)
 (rhs:ℤ)-lhs
theorem uzW {Kc Kl:I->K} {q:ℕ} {marks:Bool}
  (f:Model Kc Kl q) (d:K[X][X]):
  AYk f d marks↔
   0<uo2 f d.natDegree (AND d) CiJ (AZz q) marks:=by
 unfold AYk CLv uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def AMd (q T H m k:ℕ):ℤ:=
 (Qc m 2258:ℤ)*(T+1)-q*Sv m 2258 -
  ((Qc (m-k) 2257:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 2257)
def CiE (q T H n₀ LG Lc nReg nFin nSh:ℕ):ℤ:=
 let c:=AMd q T H 1410 2
 let a:=AMd q T H 1410 1
 2097152*c+(n₀:ℤ)*(AMd q T H 1410 0-c)+LG*(a-c)+
  Lc*(AMd q T H 2252 3-c)+nReg*(AMd q T H 2412 2-c)+
  nFin*(AMd q T H 1530 2-c)+nSh*(AMd q T H 1530 1-a)
theorem uzF {Kc Kl:I->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q) (T H:ℕ)
  (Kw:∀ i,f.k i<=3):
  (∑ i,AMd q T H (ABd f i marks) (f.k i))=
   CiE q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=AMd q T H 1410 2
 let a:=AMd q T H 1410 1
 have term (i:I):
   AMd q T H (ABd f i marks) (f.k i)=
   c+(if f.k i=0 then AMd q T H 1410 0-c else 0)+
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then AMd q T H 2252 3-c else 0)+
    (if i∈regular f then AMd q T H 2412 2-c else 0)+
    (if i∈uiB f then AMd q T H 1530 2-c else 0)+
    (if i∈uno f then AMd q T H 1530 1-a else 0):=by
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
  (p:q*(2258+2*m)<=T+1) (c:q*(2257+2*(m-k))<=T-H+1):
  (Fintype.card (sS m 2258 q T):ℤ)-Fintype.card (sS (m-k) 2257 q (T-H))=
   AMd q T H m k:=by
 have a:=udb m 2258 q T p
 have b:=udb (m-k) 2257 q (T-H) c
 unfold AMd
 zify [height] at a b
 omega
theorem uzG {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (H:ℕ) (height:H<=42*q) (Kw:∀ i,f.k i<=3):
  let T:=AZz q
  ((∑ i,Fintype.card (sS (ABd f i marks) 2258 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (sS (ABd f i marks-f.k i) 2257 q (T-H)):ℕ):ℤ)=
   CiE q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have Yw:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have vK (m k:ℕ) (hm:m<=12000):
   H<=T/\q*(2258+2*m)<=T+1/\q*(2257+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (sS (ABd f i marks) 2258 q T):ℤ) -
   Fintype.card (sS (ABd f i marks-f.k i) 2257 q (T-H))=
   AMd q T H (ABd f i marks) (f.k i):=by
  have upper:ABd f i marks<=12000:=by unfold ABd;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=vK (ABd f i marks) (f.k i) upper
  exact FEO q T H _ _ h p c
 rw[<-uzF (marks:=marks) f T H Kw]
 simp only[Nat.cast_sum,<-Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1))=285360:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*(i:ℤ)+6762+5*i+1))=2068024880:=by
 decide+kernel
private theorem uzZ (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ) -
   Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>3))<=
   n*(856080*((T:ℤ)+1)+2068024880*H):=by
 have single:
   (∑ i:Fin 120,(((ugH 2258 6762 T H i.val).card:ℤ)-(ugN 2258 6762 T H 3 i.val).card))<=
    856080*((T:ℤ)+1)+2068024880*H:=by
  have ACa:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H))=
    856080*((T:ℤ)+1)+2068024880*H:=by
   have A4x:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H))=
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*(i:ℤ)+6762+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uf7];ring
  rw[<-ACa,<-Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=6762+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2258:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ)=
   (n:ℤ)*(∑ i:Fin 120,((ugH 2258 6762 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>3)):ℤ)=
   (n:ℤ)*(∑ i:Fin 120,((ugN 2258 6762 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<-mul_sub,<-Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*(i:ℤ)+6762+5*i+1))=2033491080:=by
 decide+kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ) -
   Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>1))<=
   n*(285360*((T:ℤ)+1)+2033491080*H):=by
 have single:
   (∑ i:Fin 120,(((ugH 2258 6762 T H i.val).card:ℤ)-(ugN 2258 6762 T H 1 i.val).card))<=
    285360*((T:ℤ)+1)+2033491080*H:=by
  have ACa:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H))=
    285360*((T:ℤ)+1)+2033491080*H:=by
   have A4x:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H))=
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*(i:ℤ)+6762+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uza];ring
  rw[<-ACa,<-Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=6762+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2258:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ)=
   (n:ℤ)*(∑ i:Fin 120,((ugH 2258 6762 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>1)):ℤ)=
   (n:ℤ)*(∑ i:Fin 120,((ugN 2258 6762 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<-mul_sub,<-Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem Bcj (LG AyX Ata T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Ayx LG AyX Ata) 2258 6762 T H (fun _=>120)):ℤ) -
   Fintype.card (ud7 (Ayx LG AyX Ata) 2258 6762 T H (fun _=>120) ui7)<=
   LG*(856080*((T:ℤ)+1)+2068024880*H)+
   AyX*(285360*((T:ℤ)+1)+2033491080*H)+
   Ata*(285360*((T:ℤ)+1)+2033491080*H):=by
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
 8366873807-2004*(n₀+LG+E)-320*Lc+240*f
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=798224956*q
 (W+1)*((T+1)*10174543-q*34397587375-h*1920034979) -
  (T+1)*36068438697224086+q*144516916363653291130+h*11341423796603974778 -
  MW*((T+1)*1920034979-q*10816038001997-h*2168200456581)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=798224956*q
 (W-WF+2)*((T-H+1)*10161008-q*34326426403-h*1917485697) -
  (T-H+1)*35993821101367322+q*144108637854377663110+h*11317317661224548622 -
  MW*((T-H+1)*1917485697-q*10793048572405-h*2164362935905)
def CLm (q H:ℕ) (n₀ LG Lc nReg f Ts:ℤ):ℤ:=
 let T:ℕ:=798224956*q
 let c:=AMd q T H 1410 2
 let a:=AMd q T H 1410 1
 2097152*c+n₀*(AMd q T H 1410 0-c)+LG*(a-c)+
  Lc*(AMd q T H 2252 3-c)+nReg*(AMd q T H 2412 2-c)+
  f*(AMd q T H 1530 1-a)+
  nReg*2945880*((T:ℤ)+2258*H+1)+f*(856080*((T:ℤ)+1)+2068024880*H)-Ts*(570720*((T:ℤ)+1))
def ACW (q H h:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E f
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*CLm q H n₀ LG Lc (2097152-n₀-LG-Lc-E) f Ts
def AVA (q:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):Prop:=
 (1048575*(4504+2258)+2258*MW<=AA7 n₀ LG Lc E f)/\
 (1048575*(4504+2258-5)+2257*MW<=AA7 n₀ LG Lc E f-(t+5242874))/\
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
  1048575*(4504+2258)+2258*MW<=W/\1048575*(4500+2257)+2257*MW<=W-WF/\WF<=W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<-w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem FEv (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
  q*(4504+2258)+h*2258<=AZz q+1/\q*(4504+2258-5)+h*2257<=AZz q-H+1/\H<=AZz q:=by
 rcases hq with rfl | rfl<;>simp only[AZz]<;>omega
private theorem upv (q h W MW:ℕ):
  AhM 1048575 W 2258 q (AZz q) 4504 MW h 1=AgX q h W MW:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[AgX,AZz]
private theorem upn (q H h W WF MW:ℕ) (hWF:WF<=W) (hH:H<=AZz q):
  AhM 1048575 (W-WF) 2257 q (AZz q-H) 4500 MW h 2=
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
  Qc 1408 2257=2705009472/\Sv 1408 2257=5119566692064:=
 ubt.O3 (by decide+kernel)
private theorem umn:
  Qc 1409 2257=2709182930/\Sv 1409 2257=5129033268505:=
 ubt.O3 (by decide+kernel)
private theorem Dza:
  Qc 1410 2257=2713360055/\Sv 1410 2257=5138511733360:=
 ubt.O3 (by decide+kernel)
private theorem CiK:
  Qc 1410 2258=2714354810/\Sv 1410 2258=5141692296680:=
 ubt.O3 (by decide+kernel)
private theorem usM:
  Qc 2410 2257=8892388651/\Sv 2410 2257=22152670509500:=
 ubt.O3 (by decide+kernel)
private theorem Dzq:
  Qc 2412 2258=8911990203/\Sv 2412 2258=22216442870532:=
 ubt.O3 (by decide+kernel)
private theorem usO:
  Qc 2252 2258=7634311528/\Sv 2252 2258=18284179914877:=
 ubt.O3 (by decide+kernel)
private theorem usN:
  Qc 2249 2257=7608929250/\Sv 2249 2257=18206034799875:=
 ubt.O3 (by decide+kernel)
private theorem umq:
  Qc 1530 2258=3242703930/\Sv 1530 2258=6368683792290:=
 ubt.O3 (by decide+kernel)
private theorem usL:
  Qc 1528 2257=3232287652/\Sv 1528 2257=6342919449614:=
 ubt.O3 (by decide+kernel)
private theorem umr:
  Qc 1529 2257=3236908290/\Sv 1529 2257=6353875910415:=
 ubt.O3 (by decide+kernel)
attribute [local irreducible] Qc Sv in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=AZz q
  AMd q T H 1530 2-AMd q T H 1410 2+
   (285360*((T:ℤ)+1)+2033491080*H)<=
  AMd q T H 1530 1-AMd q T H 1410 1+
   (856080*((T:ℤ)+1)+2068024880*H):=by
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
 have src:=(ufl 1048575 wt 2258 q T 4504 MW h (by decide) (by simpa only [Nat.mul_comm MW] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2257 q (T-H) 4500 MW h (by decide) (by simpa only [Nat.mul_comm MW] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi Kw
 have ex:=Bcj (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.ATL 2412 2258 1002 4504 (T+2258*H)):ℤ)
   =2945880*((T:ℤ)+2258*H+1):=by
  rw[ubo.CRD 2412 2258 1002 4504 _ (by decide) (by decide)]
  norm_num[uf4.Epj,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi AAq t n₀ LG Lc nE nF Ata MW pass
 rw[<-uzd (wt:ℤ) f.WF q H h t n₀ LG Lc nR nE nF Ata MW EXg weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[Asi,CiJ,show wY=1048575 from rfl,
  show 2258-1=2257 by decide,show 4504-4=4500 by decide,
  show 4504+2258=6762 by decide,Nat.cast_add,Nat.cast_mul]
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
  (hf:0<=f) (hr:0<=Ts) (MM:n₀+LG<=265701) (M9:E+3*Lc<=289413) (EIB:MW<=428676) (A01:uos q A0z t n₀ LG Lc E f Ts MW<=0):
  -1051556836479+4000000*t+6291243*n₀+3002490*LG-3936928*Lc-1003588*MW+113583*f+449343*Ts-283376*E<=0:=by
 rcases hq with rfl | rfl<;>fin_cases A0z<;>
  norm_num[ACW,AgX,AgV,AA7,CLm,AMd,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,Dza.1,Dza.2,
   CiK.1,CiK.2,usM.1,usM.2,Dzq.1,Dzq.2,
   usO.1,usO.2,usN.1,usN.2] at A01<;>
  linarith only[A01,Sf,TI,hn3,hE,Clj,hf,hr,MM,M9,EIB]
private theorem DFC (q:ℕ) (hq:q=1\/q=2) (A0z:Fin 3)
  {t n₀ LG Lc E f Ts MW:ℤ} (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E)
  (Clj:0<=MW) (hf:0<=f) (hr:0<=Ts)
  (MM:n₀+LG<=265701) (M9:E+3*Lc<=289413) (EIB:MW<=428676)
  (hh:4011333*262144+10000000+1003588*MW<=4000000*t+6291243*n₀+3002490*LG-3936928*Lc+113582*f+449342*Ts-283376*E):0<uos q A0z t n₀ LG Lc E f Ts MW:=by
 by_contra! KG
 have hc:=ux3 q hq A0z Sf TI hn3 hE Clj hf hr MM M9 EIB KG
 linarith only[hc,hh,Clj,hf,hr,hE,Sf,TI,hn3,EIB]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (ht0:0<=t) (CI7:t<=428676)
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Bmi:0<=MW)
  (h01:t+2*(n₀+LG)<=531402) (FRc:E+Lc<=289413) (Bjp:MW<=t)
  (hf:0<=f) (hr:0<=Ts) (BDv:Ts<=f)
  (Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (BzH:E+3*Lc<=289413)
  (CRw:4011333*262144+10000000+1003588*MW<=4000000*t+6291243*n₀+3002490*LG-3936928*Lc+113582*f+449342*Ts-283376*E):
  AVA q t n₀ LG Lc E f Ts MW:=by
 unfold AVA
 refine ⟨?_,?_,?_⟩
 .unfold AA7;omega
 .unfold AA7;omega
 .exact ⟨DFC q hq 0 Sf TI hn3 hE Bmi hf hr (OD h01 ht0) BzH (Bjp.trans CI7) CRw,
   DFC q hq 1 Sf TI hn3 hE Bmi hf hr (OD h01 ht0) BzH (Bjp.trans CI7) CRw,
   DFC q hq 2 Sf TI hn3 hE Bmi hf hr (OD h01 ht0) BzH (Bjp.trans CI7) CRw⟩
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
end ProximityPrize.SubmissionBinaryLower.ufn.uADf
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
def DDs:SK:=⟨6226243,2925490,3936928,954588,76791,383376,244671⟩
private theorem N0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+76791*(i)+244671*(m)-954588*((a%2))+2925490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have te:=info.floor.BFy OA
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\ 0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ/\ 0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\ 0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\ 0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\ 0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OC dv
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+8:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=3-τ \/0<=τ-5 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8:0<=7-τ \/0<=τ-9 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ:0 <= y /\ 0 <= 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OC hp
 have RF:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+11:=OC OJ
 have PA:0<=(8*a+20*ρ-8*τ)+7 \/0<=H-a-1/\ 0<=τ-1:=OD d pos
 have Rm:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\ 0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC ze
 have yQ:0<=t-2*(t/2)/\ 0<= -(t-2*(t/2)):=OC te
 have XJ:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\ 0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have Zc:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\ 0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have Xc:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\ 0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have kG:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\ 0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have tH:0<=(t+4*τ-y)-(t+4*τ-y)/\ 0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f40:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have qG:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ)+t \/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have XW:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=((a+y+ρ-2*τ+t)/2) \/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AHX OA |>.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Pl:0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:0 <= (SB 2 τ):=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OC dv
 have ALO:0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t:0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AX6:0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 by_contra! zB
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+76791*(i)+244671*(m)-954588*((a%2))+2925490):=OC zB
 obtain Tj|Tj:=lt_or_ge t 0
 .linarith only[Mv,MQ,f6,f7,Tj]
 .obtain Ko|Ko:=Ko
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge ρ 0
    .obtain SX|SX:=lt_or_ge a 2
     .linarith only[PA,f8,Vw,SX]
     .obtain hh5|hh5:=lt_or_ge t 1
      .linarith only[Mv,MQ,f6,SX,hh5]
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .linarith only[yQ,hh5,hh6]
       .obtain RF|RF:=RF
        .linarith only[Ko,RF]
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 2
         .linarith only[KG,MX,Rc,MQ,Ko,PA,yQ,XJ,f4,f6,f9,hh6,hh8]
         .obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
          .linarith only[Xc,hh8,hh9]
          .obtain vB|vB:=lt_or_ge (a/2) 2
           .linarith only[KG,MX,Rc,Ko,PA,f3,yQ,f4,f6,f9,vB,hh6]
           .obtain AGi|AGi:=lt_or_ge a 5
            .linarith only[KG,MX,Rc,Ko,PA,f3,yQ,f6,f9,vB,AGi,hh6]
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
             .linarith only[MQ,Ko,PA,Rm,AGi,hh12]
             .obtain hh13|hh13:=lt_or_ge ρ (-2)
              .obtain hh14|hh14:=lt_or_ge (a/2) 4
               .obtain hh15|hh15:=lt_or_ge (t/2) 2
                .linarith only[Mv,Rm,yQ,f6,f8,hh12,hh13,hh15]
                .linarith only[KG,MX,Rc,Ko,f3,Rm,yQ,f4,f6,f8,f9,hh12,hh14,hh15]
               .obtain hh15|hh15:=lt_or_ge t 4
                .linarith only[Mv,MQ,f3,f4,f6,hh14,hh15]
                .obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 2
                 .linarith only[KG,MX,Rc,MQ,Ko,PA,f3,XJ,Xc,f6,f9,hh14,hh15,hh16]
                 .obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  .linarith only[KG,MX,Rc,Ko,RF,f3,f6,f9,hh14,hh15,hh17]
                  .obtain hh18|hh18:=lt_or_ge (t/2) 3
                   .obtain hh19|hh19:=lt_or_ge ρ (-3)
                    .linarith only[Mv,MQ,PA,yQ,f6,f8,hh18,hh19]
                    .linarith only[KG,MX,Mv,Rc,Ko,f3,f4,f9,hh14,hh19]
                   .linarith only[KG,MX,Mv,Rc,Ko,RF,yQ,f4,f6,f9,hh18]
              .linarith only[KG,MX,Mv,Rc,Ko,Rm,f4,f9,hh12,hh13]
    .linarith only[KG,MX,Mv,Rc,Ko,f5,f7,f9,Vw]
   .linarith only[Ko,PA]
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .linarith only[Pt,Ko,Vw]
    .obtain SX|SX:=lt_or_ge ρ 1
     .obtain Om|Om|Om|Om:=Om
      .linarith only[Ko,Om]
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .linarith only[Pt,Mv,Ko,PA,yQ,f6,Vw,SX,hh6]
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        .linarith only[PA,hh7]
        .obtain hh8|hh8:=lt_or_ge a 2
         .linarith only[Pt,PA,Vw,SX,hh8]
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .linarith only[f3,f4,hh8,hh9]
          .obtain vB|vB:=lt_or_ge (2*a+5*ρ-2*τ) 0
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            .obtain hh12|hh12:=lt_or_ge τ 3
             .linarith only[Ko,PA,Rm,AGi,hh12,hh8]
             .obtain hh13|hh13:=lt_or_ge (τ/2) 2
              .linarith only[Pt,hh12,hh13]
              .linarith only[KG,MX,Pt,TZ,Ko,Om,Rm,f4,f9,AGi,hh13,SX]
            .linarith only[KG,MX,Pt,Rc,MQ,Om,Rm,f4,f9,vB,AGi,Vw]
           .obtain Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl:=Pl
            .linarith only[Pt,Pl,Vw]
            .obtain hh12|hh12:=lt_or_ge (τ/2) 2
             .linarith only[Pt,Pl,hh12]
             .obtain OO|OO|OO:=OO
              .linarith only[Pt,OO,hh12]
              .linarith only[KG,MX,Mv,TZ,OO,MQ,Om,f4,f9,SX]
              .linarith only[KG,MX,Pt,Mv,OO,MQ,PA,f4,f9,hh12]
            .linarith only[yQ,Pl,hh6]
            .obtain hh12|hh12:=lt_or_ge (t/2) 2
             .linarith only[yQ,Pl,hh12]
             .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,yQ,f4,f6,f9,hh12]
            .linarith only[KG,MX,Rc,TZ,Ko,f3,yQ,f6,f9,Pl,vB,hh6,hh9]
            .obtain hh12|hh12:=lt_or_ge (a/2) 2
             .linarith only[MQ,f3,f4,Pl,hh12]
             .obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 11
               .linarith only[Ko,Om,f3,Rm,f4,f6,hh12,hh13,hh14]
               .obtain hh15|hh15:=lt_or_ge H 1
                .obtain hh16|hh16:=lt_or_ge t 3
                 .obtain hh17|hh17:=lt_or_ge τ 3
                  .linarith only[Ko,Om,f3,Rm,f4,hh12,hh13,hh15,hh17]
                  .obtain hh18|hh18:=lt_or_ge (τ/2) 2
                   .linarith only[Pt,hh17,hh18]
                   .linarith only[Pt,Ko,Om,f6,hh16,hh18,SX]
                 .obtain hh17|hh17:=lt_or_ge ρ 0
                  .linarith only[Ko,Om,Rm,hh13,hh15,hh17]
                  .obtain OO|OO|OO:=OO
                   .linarith only[KG,MX,Mv,TZ,OO,MQ,f4,f6,f9,hh16,hh17]
                   .linarith only[KG,MX,Mv,TZ,OO,MQ,Om,f4,f9,SX]
                   .linarith only[KG,MX,Mv,OO,MQ,PA,f3,f4,f9,hh12,hh17]
                .linarith only[KG,MX,Rc,TZ,MQ,Om,f3,f4,f9,hh12,hh15]
              .obtain hh14|hh14:=lt_or_ge t 3
               .linarith only[KG,MX,Pt,Mv,Rc,MQ,Rm,f4,f6,f9,hh13,hh14,Vw]
               .obtain hh15|hh15:=lt_or_ge (t/2) 2
                .linarith only[yQ,hh14,hh15]
                .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,yQ,f4,f6,f9,hh15]
            .linarith only[Pl,SX]
            .obtain hh12|hh12:=lt_or_ge t 4
             .linarith only[Pt,Ko,Om,f6,Pl,hh12,Vw]
             .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,f4,f6,f9,hh12]
            .linarith only[MQ,Pl]
            .linarith only[MQ,Pl]
      .obtain hh6|hh6:=lt_or_ge t 3
       .linarith only[Pt,Mv,Ko,Om,f6,Vw,SX,hh6]
       .linarith only[KG,MX,Pt,Mv,Rc,MQ,Om,f4,f6,f9,Vw,hh6]
      .linarith only[KG,MX,Pt,Mv,Rc,MQ,Om,f4,f9,Vw,SX]
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      .obtain XW|XW|XW|XW|XW|XW|XW|XW:=XW
       .linarith only[Ko,XW]
       .linarith only[XW,Tj]
       .linarith only[Pt,XW,f7,Vw,SX]
       .linarith only[Ko,XW,f7,SX]
       .linarith only[Pt,MQ,XW,Tj,Vw]
       .linarith only[Pt,XW,f7,Tj,Vw,SX]
       .linarith only[Xc,XW,hh5]
       .obtain qG|qG|qG|qG|qG|qG|qG|qG:=qG
        .linarith only[Ko,qG]
        .linarith only[qG,Tj]
        .linarith only[Ko,XJ,qG,XW,f7,Tj,SX,hh5]
        .linarith only[Ko,qG,f7,SX]
        .linarith only[Ko,XJ,qG,XW,f7,Tj,SX,hh5]
        .linarith only[Ko,XJ,qG,XW,f7,Tj,SX,hh5]
        .linarith only[XJ,qG,XW,hh5]
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .linarith only[Pt,Ko,qG,XW,f7,Tj,SX,hh5,hh8]
         .obtain OO|OO|OO:=OO
          .linarith only[Pt,OO,hh8]
          .obtain vB|vB:=lt_or_ge (τ/2) 3
           .linarith only[Pt,OO,vB]
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2)
             .obtain W8|W8|W8:=W8
              .linarith only[W8,Ko,PA,qG,XW,f7,Tj,hh12]
              .obtain hh14|hh14:=lt_or_ge (τ/2) 5
               .linarith only[Pt,W8,hh14]
               .obtain hh15|hh15:=lt_or_ge ρ 4
                .obtain Om|Om|Om|Om:=Om
                 .linarith only[Ko,Om]
                 .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,f4,f9,hh14,hh15]
                 .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,f4,f9,hh14,hh15]
                 .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,f4,f9,hh14,hh15]
                .obtain Om|Om|Om|Om:=Om
                 .linarith only[Ko,Om]
                 .linarith only[KG,MX,Mv,TZ,MQ,Om,PA,f5,f9,hh15]
                 .linarith only[KG,MX,Mv,TZ,MQ,Om,PA,f5,f9,hh15]
                 .linarith only[KG,MX,Mv,TZ,MQ,Om,PA,f5,f9,hh15]
              .linarith only[KG,MX,Pt,Mv,W8,MQ,PA,f4,f9,vB]
             .obtain W8|W8|W8:=W8
              .linarith only[KG,MX,TZ,W8,Ko,PA,Rm,XJ,Xc,f4,f6,f9,AGi,hh12]
              .obtain Om|Om|Om|Om:=Om
               .linarith only[Ko,Om]
               .linarith only[KG,MX,Mv,TZ,W8,MQ,Om,XJ,Xc,f4,f6,f9,hh12]
               .linarith only[KG,MX,Mv,TZ,W8,MQ,Om,f4,f7,f9]
               .linarith only[KG,MX,Mv,TZ,W8,MQ,Om,XJ,Xc,f4,f6,f9,hh12]
              .linarith only[KG,MX,Pt,Mv,W8,MQ,PA,f4,f9,vB]
            .obtain hh12|hh12:=lt_or_ge t 1
             .linarith only[KG,MX,Pt,Mv,TZ,MQ,Rm,f4,f6,f9,vB,AGi,hh12]
             .obtain hh13|hh13:=lt_or_ge (t/2) 1
              .linarith only[yQ,hh12,hh13]
              .obtain Om|Om|Om|Om:=Om
               .linarith only[Ko,Om]
               .obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-3)
                .linarith only[KG,MX,Mv,TZ,MQ,Om,Rm,yQ,f4,f6,f9,hh13,hh15]
                .obtain hh16|hh16:=lt_or_ge (a/2) 2
                 .linarith only[KG,MX,Pt,Mv,TZ,MQ,f3,Rm,f4,f9,vB,hh15,hh16]
                 .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,f3,f9,vB,hh16,SX]
               .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,yQ,f4,f6,f9,vB,hh13]
               .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,yQ,f4,f6,f9,vB,hh13]
          .linarith only[KG,MX,Mv,OO,MQ,PA,f4,f5,f9,SX]
      .obtain hh6|hh6:=lt_or_ge t 1
       .linarith only[KG,MX,Pt,Mv,Rc,MQ,XJ,Xc,f4,f6,f9,Vw,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (t/2) 1
        .linarith only[yQ,hh6,hh7]
        .linarith only[KG,MX,Mv,TZ,MQ,yQ,XJ,Xc,f4,f6,f9,SX,hh5,hh7]
   .obtain Vw|Vw:=lt_or_ge (t/2) 1
    .linarith only[Ko,PA,yQ,f6,f7,Vw]
    .linarith only[KG,MX,Qf,Rc,TZ,MQ,PA,yQ,f4,f6,f9,Vw]
private theorem N1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+76791*(i)+244671*(m)-954588*((a%2))-383376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.BFy OA
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\ 0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\ 0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\ 0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\ 0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=3-τ \/0<=τ-5 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ:0 <= y /\ 0 <= 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OC hp
 have RF:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+0:=OC OJ
 have PA:0<= -a/\ 0<= -(if (1:ℤ)<=a then (1:ℤ) else 0) \/0<=a-1/\ 0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\ 0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Vu:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have WH:0<=t-2*(t/2)/\ 0<= -(t-2*(t/2)):=OC te
 have Pl:0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:0 <= (SB 2 τ):=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OC dv
 have ALO:0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t:0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AX6:0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 by_contra! zB
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+76791*(i)+244671*(m)-954588*((a%2))-383376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=OC zB
 obtain PA|PA:=PA
 .obtain Ko|Ko:=Ko
  .linarith only[KG,MX,Mv,Qf,Rc,Ko,PA,f5,f9]
  .obtain Om|Om|Om|Om:=Om
   .linarith only[Ko,Om]
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .linarith only[AZZ,Ko,Vw]
    .obtain SX|SX:=lt_or_ge (t/2) 1
     .linarith only[Mv,Ko,WH,f6,f7,SX]
     .linarith only[KG,MX,Qf,Rc,TZ,MQ,PA,WH,f5,f6,f9,SX]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,f5,f9]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,f4,f7,f9]
 .obtain Ko|Ko:=Ko
  .obtain hh2|hh2:=lt_or_ge t 1
   .linarith only[Mv,MQ,PA,f6,hh2]
   .obtain RF|RF:=RF
    .linarith only[Ko,RF]
    .obtain SX|SX:=lt_or_ge (t/2) 1
     .linarith only[WH,hh2,SX]
     .obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      .linarith only[KG,MX,Rc,MQ,Ko,RF,Vu,WH,f4,f6,f9,SX,hh5]
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       .linarith only[KG,MX,AT7,Qf,Rc,MQ,Ko,Vu,WH,f4,f6,f9,SX,hh6]
       .linarith only[KG,MX,AT7,Mv,Rc,Ko,RF,Vu,f4,f9,hh6]
  .obtain Om|Om|Om|Om:=Om
   .linarith only[Ko,Om]
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .linarith only[AZZ,Ko,Vw]
    .obtain SX|SX:=lt_or_ge (a/2) 1
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .linarith only[Mv,Ko,PA,WH,f6,hh5]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[KG,MX,Qf,Rc,MQ,Vu,f3,WH,f4,f6,f9,SX,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (τ/2) 2
        .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Vu,WH,f4,f6,f9,hh5,hh6,hh7]
        .obtain OO|OO|OO:=OO
         .linarith only[AZZ,OO,hh7]
         .linarith only[KG,MX,Qf,TZ,OO,MQ,Vu,f3,WH,f4,f6,f9,SX,hh5]
         .linarith only[KG,MX,Mv,Qf,OO,MQ,PA,Vu,f4,f9,hh6]
     .obtain hh5|hh5:=lt_or_ge t 3
      .obtain hh6|hh6:=lt_or_ge t 2
       .linarith only[Mv,Ko,f3,f4,f6,SX,hh6]
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .linarith only[AZZ,Ko,Om,f6,Vw,hh5,hh7]
        .obtain OO|OO|OO:=OO
         .obtain hh9|hh9:=lt_or_ge (τ/2) 2
          .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Vu,f3,f6,f9,SX,hh6,hh7,hh9]
          .linarith only[AZZ,OO,hh9]
         .obtain hh9|hh9:=lt_or_ge (τ/2) 3
          .linarith only[AZZ,OO,hh9]
          .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Om,Vu,f3,f6,f9,SX,hh5,hh9]
         .linarith only[KG,MX,Mv,Qf,OO,Ko,Vu,f3,f6,f9,SX,hh5,hh7]
      .obtain hh6|hh6:=lt_or_ge (t/2) 2
       .linarith only[WH,hh5,hh6]
       .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,Vu,WH,f4,f6,f9,hh6]
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .linarith only[AZZ,Ko,Vw]
    .linarith only[KG,MX,AZZ,Mv,Rc,MQ,Om,PA,Vu,f4,f9,Vw]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,Vu,f4,f9]
theorem OZl {j:ℕ} (OA:2<=j):
 Brp ⟨217832,2257344,0,-227312,-2257169,2906816,0⟩ DDs 2 5 j:=by
 intro k a H ρ τ y t φ i m site div Qw info
 have Kw:=site.kind
 have hy:0<=y:=by
  by_cases hk:k<=3
  .rw[site.node hk];split_ifs<;>omega
  .exact (site.out (by omega)).1.1
 have par:0<=a%2:=Int.emod_nonneg _ (by decide)
 have fi:=site.nn
 have fm:=site.mn
 interval_cases k
 .have p:=FIP OA site div Qw info
  norm_num [CiF,DDs,SK.pen,SK.node,lK.eval] at p ⊢
  linarith only[p,par,fi,fm,hy]
 .have p:=N0 site div info OA
  norm_num [DDs,SK.pen,SK.node,lK.eval] at p ⊢
  linarith only[p]
 .have p:=N1 site div info OA
  by_cases ap:1<=a<;>norm_num [DDs,SK.pen,SK.node,lK.eval,ap] at p ⊢<;>linarith only[p]
 .have p:=FIP OA site div Qw info
  norm_num [CiF,DDs,SK.pen,SK.node,lK.eval] at p ⊢
  linarith only[p,par,fi,fm,hy]
 .have p:=FIP OA site div Qw info
  norm_num [CiF,DDs,SK.pen,SK.node,lK.eval] at p ⊢
  linarith only[p,par,fi,fm,hy]
def DDt:SK:=⟨6226243,3144490,3936928,1173588,56791,158376,224671⟩
private theorem N2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+6226243:=by
 have ht:=s.ht
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\ 0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ/\ 0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0<=(a%2)/\ 0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OC dv
 have ZO:0<=(ρ)-2*(ρ/2)/\ 0<=1-(ρ)+2*(ρ/2):=by omega
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+12:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=3-τ \/0<=τ-5 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ:0 <= y /\ 0 <= 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=OC hp
 have RF:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+13:=OC OJ
 have Uw:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=OC OJ
 have Vu:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\ 0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have Z9:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\ 0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f29:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\ 0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have yQ:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\ 0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have XJ:0<=(t+4*τ-y)-(t+4*τ-y)/\ 0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have Zc:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have WH:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ)+t \/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ZC:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=((a+y+ρ-2*τ+t)/2) \/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AHX OA |>.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Pl:0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:0 <= (SB 2 τ):=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OC dv
 have ALO:0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t:0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AX6:0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 by_contra! zB
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+6226243):=OC zB
 obtain Ko|Ko:=Ko
 .linarith only[KG,MX,Mv,Qf,Rc,Ko,f4,f9]
 .obtain mZ|mZ:=lt_or_ge (τ/2) 1
  .linarith only[Pt,Ko,mZ]
  .obtain hh2|hh2:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
   .obtain Vw|Vw:=lt_or_ge ρ 1
    .obtain OO|OO|OO:=OO
     .linarith only[AT7,Qf,OO,Ko,hh2,Vw]
     .obtain Uw|Uw|Uw:=Uw
      .linarith only[Ko,Uw]
      .linarith only[KG,MX,Mv,TZ,OO,MQ,Uw,f4,f9,Vw]
      .linarith only[KG,MX,Mv,TZ,OO,MQ,Uw,f4,f9,Vw]
     .linarith only[KG,MX,Pt,Mv,Qf,OO,MQ,f4,f9,mZ]
    .obtain SX|SX:=lt_or_ge (τ/2) 2
     .linarith only[KG,MX,Pt,Mv,Rc,MQ,f5,f7,f9,Vw,SX]
     .obtain OO|OO|OO:=OO
      .linarith only[Pt,OO,SX]
      .obtain hh6|hh6:=lt_or_ge (τ/2) 3
       .linarith only[Pt,OO,hh6]
       .obtain hh7|hh7:=lt_or_ge (ρ/2) 1
        .obtain Uw|Uw|Uw:=Uw
         .linarith only[Ko,Uw]
         .linarith only[KG,MX,Pt,ZO,Mv,TZ,MQ,Uw,f4,f9,hh6,hh7]
         .linarith only[KG,MX,Pt,ZO,Mv,TZ,MQ,Uw,f4,f9,hh6,hh7]
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
         .obtain hh9|hh9:=lt_or_ge τ 7
          .linarith only[KG,MX,ZO,Mv,TZ,MQ,f5,f7,f9,hh7,hh9]
          .obtain vB|vB:=lt_or_ge (τ/2) 4
           .linarith only[Pt,vB,hh9]
           .obtain Uw|Uw|Uw:=Uw
            .linarith only[Ko,Uw]
            .linarith only[KG,MX,Pt,Mv,TZ,MQ,Uw,f4,f5,f9,vB]
            .linarith only[KG,MX,Pt,Mv,TZ,MQ,Uw,f4,f5,f9,vB]
         .linarith only[KG,MX,AT7,ZO,Mv,TZ,MQ,f5,f7,f9,hh7,hh8]
      .linarith only[KG,MX,Mv,Qf,OO,MQ,f4,f5,f9,Vw]
   .obtain Vw|Vw:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
    .obtain WH|WH|WH|WH|WH|WH|WH|WH:=WH
     .linarith only[Ko,WH]
     .linarith only[Mv,Ko,WH,f6,f7]
     .linarith only[Pt,AT7,MQ,WH,mZ,hh2]
     .linarith only[Pt,AT7,MQ,WH,mZ,hh2]
     .linarith only[KG,MX,Pt,AT7,Mv,Rc,MQ,WH,f5,f6,f9,mZ,hh2]
     .linarith only[KG,MX,Pt,AT7,Mv,Rc,MQ,WH,f5,f6,f9,mZ,hh2]
     .linarith only[Vu,f29,WH,Vw]
     .linarith only[KG,MX,Pt,AT7,Mv,Rc,MQ,f29,WH,f5,f6,f9,mZ,hh2,Vw]
    .obtain SX|SX:=lt_or_ge ρ 0
     .obtain Uw|Uw|Uw:=Uw
      .linarith only[Ko,Uw]
      .obtain Om|Om|Om|Om:=Om
       .linarith only[Ko,Om]
       .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,f4,f9,SX]
       .linarith only[KG,MX,Pt,Mv,Rc,MQ,Om,f4,f9,mZ,SX]
       .linarith only[KG,MX,Pt,Mv,Rc,MQ,Om,f4,f9,mZ,SX]
      .linarith only[KG,MX,Mv,Rc,TZ,MQ,Uw,f4,f9,SX]
     .obtain hh5|hh5:=lt_or_ge a 2
      .linarith only[KG,MX,Pt,Mv,Rc,MQ,Vu,f29,f4,f6,f9,mZ,Vw,hh5]
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .linarith only[A2t,Mv,Ko,f6,hh5,hh6]
       .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
        rcases BO4 with zP|zP
        .lia
        .obtain Bdl|Bdl:(τ<=(3:ℤ)) \/(4:ℤ)<=τ:=by omega
         .lia
         .lia
private theorem N4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+3144490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have te:=info.floor.BFy OA
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\ 0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ/\ 0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\ 0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\ 0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\ 0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OC dv
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+8:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=3-τ \/0<=τ-5 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8:0<=7-τ \/0<=τ-9 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ:0 <= y /\ 0 <= 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OC hp
 have RF:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+11:=OC OJ
 have PA:0<=(8*a+20*ρ-8*τ)+7 \/0<=H-a-1/\ 0<=τ-1:=OD d pos
 have Rm:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\ 0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC ze
 have yQ:0<=t-2*(t/2)/\ 0<= -(t-2*(t/2)):=OC te
 have XJ:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\ 0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have Zc:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\ 0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have Xc:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\ 0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have kG:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\ 0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have tH:0<=(t+4*τ-y)-(t+4*τ-y)/\ 0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f40:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have qG:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ)+t \/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have XW:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=((a+y+ρ-2*τ+t)/2) \/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AHX OA |>.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Pl:0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:0 <= (SB 2 τ):=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OC dv
 have ALO:0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t:0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AX6:0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 by_contra! zB
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+3144490):=OC zB
 obtain Tj|Tj:=lt_or_ge t 0
 .linarith only[Mv,MQ,f6,f7,Tj]
 .obtain Ko|Ko:=Ko
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge ρ 0
    .obtain SX|SX:=lt_or_ge a 2
     .linarith only[PA,f8,Vw,SX]
     .obtain hh5|hh5:=lt_or_ge t 1
      .linarith only[Mv,MQ,f6,SX,hh5]
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .linarith only[yQ,hh5,hh6]
       .obtain RF|RF:=RF
        .linarith only[Ko,RF]
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 2
         .linarith only[KG,MX,Rc,MQ,Ko,PA,yQ,XJ,f4,f6,f9,hh6,hh8]
         .obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
          .linarith only[Xc,hh8,hh9]
          .obtain vB|vB:=lt_or_ge (a/2) 2
           .linarith only[KG,MX,Rc,Ko,PA,f3,yQ,f4,f6,f9,vB,hh6]
           .obtain AGi|AGi:=lt_or_ge a 5
            .linarith only[KG,MX,Rc,Ko,PA,f3,yQ,f6,f9,vB,AGi,hh6]
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
             .linarith only[MQ,Ko,PA,Rm,AGi,hh12]
             .obtain hh13|hh13:=lt_or_ge ρ (-2)
              .obtain hh14|hh14:=lt_or_ge (a/2) 4
               .obtain hh15|hh15:=lt_or_ge (t/2) 2
                .linarith only[Mv,Rm,yQ,f6,f8,hh12,hh13,hh15]
                .linarith only[KG,MX,Rc,Ko,f3,Rm,yQ,f4,f6,f8,f9,hh12,hh14,hh15]
               .obtain hh15|hh15:=lt_or_ge t 4
                .linarith only[Mv,MQ,f3,f4,f6,hh14,hh15]
                .obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 2
                 .linarith only[KG,MX,Rc,MQ,Ko,PA,f3,XJ,Xc,f6,f9,hh14,hh15,hh16]
                 .obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  .linarith only[KG,MX,Rc,Ko,RF,f3,f6,f9,hh14,hh15,hh17]
                  .obtain hh18|hh18:=lt_or_ge (t/2) 3
                   .obtain hh19|hh19:=lt_or_ge ρ (-3)
                    .linarith only[Mv,MQ,PA,yQ,f6,f8,hh18,hh19]
                    .linarith only[KG,MX,Mv,Rc,Ko,f3,f4,f9,hh14,hh19]
                   .linarith only[KG,MX,Mv,Rc,Ko,RF,yQ,f4,f6,f9,hh18]
              .linarith only[KG,MX,Mv,Rc,Ko,Rm,f4,f9,hh12,hh13]
    .linarith only[KG,MX,Mv,Rc,Ko,f5,f7,f9,Vw]
   .linarith only[Ko,PA]
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .linarith only[Pt,Ko,Vw]
    .obtain SX|SX:=lt_or_ge ρ 1
     .obtain Om|Om|Om|Om:=Om
      .linarith only[Ko,Om]
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .linarith only[Pt,Mv,Ko,PA,yQ,f6,Vw,SX,hh6]
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        .linarith only[PA,hh7]
        .obtain hh8|hh8:=lt_or_ge a 2
         .linarith only[Pt,PA,Vw,SX,hh8]
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .linarith only[f3,f4,hh8,hh9]
          .obtain vB|vB:=lt_or_ge (2*a+5*ρ-2*τ) 0
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            .obtain hh12|hh12:=lt_or_ge τ 3
             .linarith only[Ko,PA,Rm,AGi,hh12,hh8]
             .obtain hh13|hh13:=lt_or_ge (τ/2) 2
              .linarith only[Pt,hh12,hh13]
              .linarith only[KG,MX,Pt,TZ,Ko,Om,Rm,f4,f9,AGi,hh13,SX]
            .linarith only[KG,MX,Pt,Rc,MQ,Om,Rm,f4,f9,vB,AGi,Vw]
           .obtain Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl:=Pl
            .linarith only[Pt,Pl,Vw]
            .obtain hh12|hh12:=lt_or_ge (τ/2) 2
             .linarith only[Pt,Pl,hh12]
             .obtain OO|OO|OO:=OO
              .linarith only[Pt,OO,hh12]
              .linarith only[KG,MX,Mv,TZ,OO,MQ,Om,f4,f9,SX]
              .linarith only[KG,MX,Pt,Mv,OO,MQ,PA,f4,f9,hh12]
            .linarith only[yQ,Pl,hh6]
            .obtain hh12|hh12:=lt_or_ge (t/2) 2
             .linarith only[yQ,Pl,hh12]
             .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,yQ,f4,f6,f9,hh12]
            .linarith only[KG,MX,Rc,TZ,Ko,f3,yQ,f6,f9,Pl,vB,hh6,hh9]
            .obtain hh12|hh12:=lt_or_ge (a/2) 2
             .linarith only[MQ,f3,f4,Pl,hh12]
             .obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 11
               .linarith only[Ko,Om,f3,Rm,f4,f6,hh12,hh13,hh14]
               .obtain hh15|hh15:=lt_or_ge H 1
                .obtain hh16|hh16:=lt_or_ge t 3
                 .obtain hh17|hh17:=lt_or_ge τ 3
                  .linarith only[Ko,Om,f3,Rm,f4,hh12,hh13,hh15,hh17]
                  .obtain hh18|hh18:=lt_or_ge (τ/2) 2
                   .linarith only[Pt,hh17,hh18]
                   .linarith only[Pt,Ko,Om,f6,hh16,hh18,SX]
                 .obtain hh17|hh17:=lt_or_ge ρ 0
                  .linarith only[Ko,Om,Rm,hh13,hh15,hh17]
                  .obtain OO|OO|OO:=OO
                   .linarith only[KG,MX,Mv,TZ,OO,MQ,f4,f6,f9,hh16,hh17]
                   .linarith only[KG,MX,Mv,TZ,OO,MQ,Om,f4,f9,SX]
                   .linarith only[KG,MX,Mv,OO,MQ,PA,f3,f4,f9,hh12,hh17]
                .linarith only[KG,MX,Rc,TZ,MQ,Om,f3,f4,f9,hh12,hh15]
              .obtain hh14|hh14:=lt_or_ge t 3
               .linarith only[KG,MX,Pt,Mv,Rc,MQ,Rm,f4,f6,f9,hh13,hh14,Vw]
               .obtain hh15|hh15:=lt_or_ge (t/2) 2
                .linarith only[yQ,hh14,hh15]
                .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,yQ,f4,f6,f9,hh15]
            .linarith only[Pl,SX]
            .obtain hh12|hh12:=lt_or_ge t 4
             .linarith only[Pt,Ko,Om,f6,Pl,hh12,Vw]
             .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,f4,f6,f9,hh12]
            .linarith only[MQ,Pl]
            .linarith only[MQ,Pl]
      .obtain hh6|hh6:=lt_or_ge t 3
       .linarith only[Pt,Mv,Ko,Om,f6,Vw,SX,hh6]
       .linarith only[KG,MX,Pt,Mv,Rc,MQ,Om,f4,f6,f9,Vw,hh6]
      .linarith only[KG,MX,Pt,Mv,Rc,MQ,Om,f4,f9,Vw,SX]
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      .obtain XW|XW|XW|XW|XW|XW|XW|XW:=XW
       .linarith only[Ko,XW]
       .linarith only[XW,Tj]
       .linarith only[Pt,XW,f7,Vw,SX]
       .linarith only[Ko,XW,f7,SX]
       .linarith only[Pt,MQ,XW,Tj,Vw]
       .linarith only[Pt,XW,f7,Tj,Vw,SX]
       .linarith only[Xc,XW,hh5]
       .obtain qG|qG|qG|qG|qG|qG|qG|qG:=qG
        .linarith only[Ko,qG]
        .linarith only[qG,Tj]
        .linarith only[Ko,XJ,qG,XW,f7,Tj,SX,hh5]
        .linarith only[Ko,qG,f7,SX]
        .linarith only[Ko,XJ,qG,XW,f7,Tj,SX,hh5]
        .linarith only[Ko,XJ,qG,XW,f7,Tj,SX,hh5]
        .linarith only[XJ,qG,XW,hh5]
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .linarith only[Pt,Ko,qG,XW,f7,Tj,SX,hh5,hh8]
         .obtain OO|OO|OO:=OO
          .linarith only[Pt,OO,hh8]
          .obtain vB|vB:=lt_or_ge (τ/2) 3
           .linarith only[Pt,OO,vB]
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2)
             .obtain W8|W8|W8:=W8
              .linarith only[W8,Ko,PA,qG,XW,f7,Tj,hh12]
              .obtain hh14|hh14:=lt_or_ge (τ/2) 5
               .linarith only[Pt,W8,hh14]
               .obtain hh15|hh15:=lt_or_ge ρ 4
                .obtain Om|Om|Om|Om:=Om
                 .linarith only[Ko,Om]
                 .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,f4,f9,hh14,hh15]
                 .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,f4,f9,hh14,hh15]
                 .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,f4,f9,hh14,hh15]
                .obtain Om|Om|Om|Om:=Om
                 .linarith only[Ko,Om]
                 .linarith only[KG,MX,Mv,TZ,MQ,Om,PA,f5,f9,hh15]
                 .linarith only[KG,MX,Mv,TZ,MQ,Om,PA,f5,f9,hh15]
                 .linarith only[KG,MX,Mv,TZ,MQ,Om,PA,f5,f9,hh15]
              .linarith only[KG,MX,Pt,Mv,W8,MQ,PA,f4,f9,vB]
             .obtain W8|W8|W8:=W8
              .linarith only[KG,MX,TZ,W8,Ko,PA,Rm,XJ,Xc,f4,f6,f9,AGi,hh12]
              .obtain Om|Om|Om|Om:=Om
               .linarith only[Ko,Om]
               .linarith only[KG,MX,Mv,TZ,W8,MQ,Om,XJ,Xc,f4,f6,f9,hh12]
               .linarith only[KG,MX,Mv,TZ,W8,MQ,Om,f4,f7,f9]
               .linarith only[KG,MX,Mv,TZ,W8,MQ,Om,XJ,Xc,f4,f6,f9,hh12]
              .linarith only[KG,MX,Pt,Mv,W8,MQ,PA,f4,f9,vB]
            .obtain hh12|hh12:=lt_or_ge t 1
             .linarith only[KG,MX,Pt,Mv,TZ,MQ,Rm,f4,f6,f9,vB,AGi,hh12]
             .obtain hh13|hh13:=lt_or_ge (t/2) 1
              .linarith only[yQ,hh12,hh13]
              .obtain Om|Om|Om|Om:=Om
               .linarith only[Ko,Om]
               .obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-3)
                .linarith only[KG,MX,Mv,TZ,MQ,Om,Rm,yQ,f4,f6,f9,hh13,hh15]
                .obtain hh16|hh16:=lt_or_ge (a/2) 2
                 .linarith only[KG,MX,Pt,Mv,TZ,MQ,f3,Rm,f4,f9,vB,hh15,hh16]
                 .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,f3,f9,vB,hh16,SX]
               .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,yQ,f4,f6,f9,vB,hh13]
               .linarith only[KG,MX,Pt,Mv,TZ,MQ,Om,yQ,f4,f6,f9,vB,hh13]
          .linarith only[KG,MX,Mv,OO,MQ,PA,f4,f5,f9,SX]
      .obtain hh6|hh6:=lt_or_ge t 1
       .linarith only[KG,MX,Pt,Mv,Rc,MQ,XJ,Xc,f4,f6,f9,Vw,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (t/2) 1
        .linarith only[yQ,hh6,hh7]
        .linarith only[KG,MX,Mv,TZ,MQ,yQ,XJ,Xc,f4,f6,f9,SX,hh5,hh7]
   .obtain Vw|Vw:=lt_or_ge (t/2) 1
    .linarith only[Ko,PA,yQ,f6,f7,Vw]
    .linarith only[KG,MX,Qf,Rc,TZ,MQ,PA,yQ,f4,f6,f9,Vw]
private theorem N5 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))-158376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ht:=s.ht
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.BFy OA
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\ 0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\ 0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\ 0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\ 0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=3-τ \/0<=τ-5 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ:0 <= y /\ 0 <= 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OC hp
 have RF:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+0:=OC OJ
 have PA:0<= -a/\ 0<= -(if (1:ℤ)<=a then (1:ℤ) else 0) \/0<=a-1/\ 0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\ 0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Vu:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have WH:0<=t-2*(t/2)/\ 0<= -(t-2*(t/2)):=OC te
 have Pl:0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:0 <= (SB 2 τ):=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OC dv
 have ALO:0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t:0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AX6:0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 by_contra! zB
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))-158376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=OC zB
 obtain PA|PA:=PA
 .obtain Ko|Ko:=Ko
  .linarith only[KG,MX,Mv,Qf,Rc,Ko,PA,f5,f9]
  .obtain Om|Om|Om|Om:=Om
   .linarith only[Ko,Om]
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .linarith only[AZZ,Ko,Vw]
    .obtain SX|SX:=lt_or_ge (t/2) 1
     .linarith only[Mv,Ko,WH,f6,f7,SX]
     .linarith only[KG,MX,Qf,Rc,TZ,MQ,PA,WH,f5,f6,f9,SX]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,f5,f9]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,f4,f7,f9]
 .obtain Ko|Ko:=Ko
  .obtain hh2|hh2:=lt_or_ge t 1
   .linarith only[Mv,MQ,PA,f6,hh2]
   .obtain RF|RF:=RF
    .linarith only[Ko,RF]
    .obtain SX|SX:=lt_or_ge (t/2) 1
     .linarith only[WH,hh2,SX]
     .obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      .linarith only[KG,MX,Rc,MQ,Ko,RF,Vu,WH,f4,f6,f9,SX,hh5]
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       .linarith only[KG,MX,AT7,Qf,Rc,MQ,Ko,Vu,WH,f4,f6,f9,SX,hh6]
       .linarith only[KG,MX,AT7,Mv,Rc,Ko,RF,Vu,f4,f9,hh6]
  .obtain Om|Om|Om|Om:=Om
   .linarith only[Ko,Om]
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .linarith only[AZZ,Ko,Vw]
    .obtain SX|SX:=lt_or_ge (a/2) 1
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .linarith only[Mv,Ko,PA,WH,f6,hh5]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[KG,MX,Qf,Rc,MQ,Vu,f3,WH,f4,f6,f9,SX,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (τ/2) 2
        .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Vu,WH,f4,f6,f9,hh5,hh6,hh7]
        .obtain OO|OO|OO:=OO
         .linarith only[AZZ,OO,hh7]
         .linarith only[KG,MX,Qf,TZ,OO,MQ,Vu,f3,WH,f4,f6,f9,SX,hh5]
         .linarith only[KG,MX,Mv,Qf,OO,MQ,PA,Vu,f4,f9,hh6]
     .obtain hh5|hh5:=lt_or_ge t 3
      .obtain hh6|hh6:=lt_or_ge t 2
       .linarith only[Mv,Ko,f3,f4,f6,SX,hh6]
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .linarith only[AZZ,Ko,Om,f6,Vw,hh5,hh7]
        .obtain OO|OO|OO:=OO
         .obtain hh9|hh9:=lt_or_ge (τ/2) 2
          .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Vu,f3,f6,f9,SX,hh6,hh7,hh9]
          .linarith only[AZZ,OO,hh9]
         .obtain hh9|hh9:=lt_or_ge (τ/2) 3
          .linarith only[AZZ,OO,hh9]
          .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
           rcases BO4 with zP|zP
           .by_cases hExc:1<=a
            .lia
            .lia
           .by_cases hExc:1<=a
            .lia
            .lia
         .linarith only[KG,MX,Mv,Qf,OO,Ko,Vu,f3,f6,f9,SX,hh5,hh7]
      .obtain hh6|hh6:=lt_or_ge (t/2) 2
       .linarith only[WH,hh5,hh6]
       .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,Vu,WH,f4,f6,f9,hh6]
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .linarith only[AZZ,Ko,Vw]
    .linarith only[KG,MX,AZZ,Mv,Rc,MQ,Om,PA,Vu,f4,f9,Vw]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,Vu,f4,f9]
private theorem N6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.BFy OA
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\ 0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4:0<=(a%2)/\ 0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OC tt0
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OC dv
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ:0 <= y /\ 0 <= 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=a-1/\ 0<= -(a-1):=OC sim
 have Xt:0<=t-2*(t/2)/\ 0<= -(t-2*(t/2)):=OC te
 have Pl:0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:0 <= (SB 2 τ):=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OC dv
 have ALO:0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t:0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AX6:0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 by_contra! zB
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))-3936928):=OC zB
 obtain Tj|Tj:=lt_or_ge t 1
 .linarith only[Mv,MQ,RF,f6,Tj]
 .obtain Ko|Ko:=Ko
  .linarith only[KG,MX,Qf,Rc,Ko,RF,f4,f6,f9,Tj]
  .obtain hh2|hh2:=lt_or_ge (τ/2) 1
   .linarith only[Pt,Ko,hh2]
   .obtain Vw|Vw:=lt_or_ge (t/2) 1
    .linarith only[Xt,Tj,Vw]
    .obtain SX|SX:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain hh5|hh5:=lt_or_ge ρ 2
      .linarith only[Pt,Qf,RF,hh2,hh5]
      .obtain ADO|ADO|ADO:=ADO
       .linarith only[KG,MX,ADO,TZ,MQ,RF,Xt,f4,f6,f9,Vw,hh5]
       .linarith only[KG,MX,ADO,Qf,TZ,MQ,RF,Xt,f4,f6,f9,Vw]
       .linarith only[KG,MX,ADO,Mv,Qf,MQ,RF,f4,f9,hh5]
     .linarith only[KG,MX,Pt,AT7,Rc,MQ,RF,Xt,f4,f6,f9,hh2,Vw,SX]
private theorem N7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have te:=info.floor.BFy OA
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\ 0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ/\ 0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\ 0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\ 0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\ 0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OC dv
 have ZO:0<=(ρ)-2*(ρ/2)/\ 0<=1-(ρ)+2*(ρ/2):=by omega
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=3-τ \/0<=τ-5 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8:0<=7-τ \/0<=τ-9 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ:0<=y/\ 0<=1-y:=OD yl yh
 have Ko:0<= -τ \/0<= -y:=OC yu
 have RF:0<=(8*a+20*ρ-8*τ)-a+3*y \/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=OC OJ
 have VQ:0<= -τ \/0<=(8*a+20*ρ-8*τ)-1 \/0<= -(a%2) \/0<= -ρ-2/\ 0<=3*a-8*τ:=OD pos d
 have Rm:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y \/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OC AwT
 have XJ:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\ 0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC ze
 have Zc:0<=t-2*(t/2)/\ 0<= -(t-2*(t/2)):=OC te
 have Xc:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\ 0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have WH:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\ 0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have ZC:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\ 0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f40:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\ 0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0<=(t+4*τ-y)-(t+4*τ-y)/\ 0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have qG:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f44:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ)+t \/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Sc:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=((a+y+ρ-2*τ+t)/2) \/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AHX OA |>.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Pl:0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:0 <= (SB 2 τ):=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OC dv
 have ALO:0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t:0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AX6:0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 by_contra! zB
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-227312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1173588*((a%2))+0):=OC zB
 obtain Tj|Tj:=lt_or_ge y 1
 .obtain RF|RF:=RF
  .obtain hh2|hh2:=lt_or_ge a 1
   .obtain Vw|Vw:=lt_or_ge (t+4*τ-y) 1
    .linarith only[KG,MX,Mv,Qf,Rc,f5,f6,f9,Tj,hh2,Vw]
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[KG,MX,Mv,Qf,Rc,f5,f9,Tj,hh2,hh6]
       .obtain hh7|hh7:=lt_or_ge τ 2
        .linarith only[KG,MX,Mv,Rc,f5,f7,f9,Tj,hh6,hh7]
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         .obtain hh9|hh9:=lt_or_ge τ 3
          .linarith only[MQ,XJ,f7,hh6,hh8,hh9]
          .obtain vB|vB:=lt_or_ge (τ/2) 2
           .linarith only[Pt,vB,hh9]
           .obtain OO|OO|OO:=OO
            .linarith only[Pt,OO,vB]
            .obtain hh12|hh12:=lt_or_ge (τ/2) 3
             .linarith only[Pt,OO,hh12]
             .obtain hh13|hh13:=lt_or_ge ρ 3
              .linarith only[Pt,Qf,hh12,hh13,hh2]
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 27
               .linarith only[KG,MX,Mv,TZ,f5,f6,f7,f9,Tj,hh13,hh14]
               .obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) 2
                .obtain hh16|hh16:=lt_or_ge (τ/2) 4
                 .linarith only[KG,MX,Pt,Mv,TZ,f5,f7,f9,Tj,hh13,hh16]
                 .obtain W8|W8|W8:=W8
                  .linarith only[Pt,W8,hh16]
                  .linarith only[KG,MX,Mv,Qf,TZ,W8,f5,f9,Tj,hh2]
                  .linarith only[KG,MX,Pt,Mv,Qf,W8,f4,f9,Tj,hh16]
                .linarith only[KG,MX,Mv,TZ,f5,f6,f9,Tj,hh14,hh15,hh2]
            .linarith only[KG,MX,Pt,Mv,Qf,OO,f4,f9,Tj,vB]
         .linarith only[KG,MX,Mv,Rc,XJ,f5,f9,Tj,hh2,hh7,hh8]
      .linarith only[KG,MX,Mv,Qf,Rc,XJ,f5,f9,Tj,hh2,hh5]
     .linarith only[KG,MX,Mv,Rc,f5,f6,f9,Tj,hh2,Vw,SX]
   .obtain Vw|Vw:=lt_or_ge t 1
    .linarith only[Mv,MQ,f6,hh2,Vw]
    .obtain SX|SX:=lt_or_ge (t/2) 1
     .linarith only[Zc,Vw,SX]
     .obtain hh5|hh5:=lt_or_ge (2*a+5*ρ-2*τ) 1
      .linarith only[KG,MX,Rc,TZ,RF,Zc,f4,f6,f9,Tj,SX,hh5]
      .obtain Rm|Rm|Rm:=Rm
       .obtain Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl:=Pl
        .linarith only[KG,MX,Mv,Rc,Rm,Zc,f4,f6,f9,Pl,Tj,SX]
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .linarith only[Pt,Pl,hh8]
         .obtain OO|OO|OO:=OO
          .linarith only[Pt,OO,hh8]
          .obtain vB|vB:=lt_or_ge (τ/2) 3
           .linarith only[Pt,OO,vB]
           .linarith only[KG,MX,Pt,Mv,TZ,Rm,Zc,f4,f6,f9,Tj,vB,SX]
          .linarith only[KG,MX,Pt,Mv,Qf,OO,f4,f9,Tj,hh8]
        .linarith only[Zc,Pl,SX]
        .obtain hh8|hh8:=lt_or_ge (t/2) 2
         .linarith only[Zc,Pl,hh8]
         .linarith only[KG,MX,Mv,Rc,TZ,Rm,Zc,f4,f6,f9,Tj,hh8]
        .obtain hh8|hh8:=lt_or_ge t 3
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .linarith only[KG,MX,Qf,Rc,TZ,f3,Zc,f4,f6,f9,Tj,SX,hh9]
          .obtain vB|vB:=lt_or_ge (a+y+ρ-2*τ) (-1)
           .obtain AGi|AGi:=lt_or_ge a 3
            .first | linarith only[KG,MX,Qf,Rc,TZ,f3,Zc,f6,f9,Tj,AGi,SX,hh9] | (unfold SB W5 at zB;split_ifs at zB<;>omega)
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
             .obtain OO|OO|OO:=OO
              .linarith only[OO,MQ,RF,Zc,Xc,AGi,hh12,SX]
              .linarith only[KG,MX,TZ,OO,Rm,Zc,f4,f6,f9,Pl,Tj,SX]
              .linarith only[KG,MX,Mv,Qf,OO,Zc,Xc,f4,f6,f9,Tj,hh12,SX]
             .obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 13
              .linarith only[MQ,Rm,f6,vB,AGi,hh13]
              .obtain hh14|hh14:=lt_or_ge ρ 1
               .linarith only[MQ,Rm,f6,vB,AGi,hh14,hh8]
               .linarith only[KG,MX,Mv,TZ,Zc,Xc,f4,f6,f9,Tj,hh12,hh14,SX]
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            .linarith only[XJ,vB,AGi]
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
             .linarith only[XJ,Zc,Xc,AGi,hh12,SX]
             .obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 8
              .linarith only[KG,MX,Rc,Rm,Zc,f4,f6,f9,Pl,Tj,hh13,SX]
              .linarith only[KG,MX,Rc,XJ,Zc,f4,f6,f9,Pl,Tj,AGi,hh13,SX]
         .linarith only[KG,MX,Rc,TZ,Rm,f4,f6,f9,Pl,Tj,hh8]
        .obtain hh8|hh8:=lt_or_ge (t/2) 2
         .linarith only[Mv,Zc,f6,Pl,hh8]
         .linarith only[KG,MX,Mv,Rc,TZ,Rm,Zc,f4,f6,f9,Tj,hh8]
        .obtain OO|OO|OO:=OO
         .linarith only[KG,MX,Mv,TZ,OO,Zc,f4,f6,f9,Pl,Tj,SX]
         .obtain hh9|hh9:=lt_or_ge (τ/2) 3
          .linarith only[Pt,OO,hh9]
          .linarith only[KG,MX,Pt,Mv,TZ,Rm,Zc,f4,f6,f9,Tj,SX,hh9]
         .linarith only[KG,MX,Mv,Qf,OO,f4,f6,f9,Pl,Tj,Vw]
        .linarith only[KG,MX,Mv,Rc,TZ,MQ,Rm,f4,f9,Pl]
        .linarith only[MQ,Pl]
        .linarith only[MQ,Pl]
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .linarith only[KG,MX,Rc,f3,Rm,Zc,f4,f6,f8,f9,Tj,SX,hh7]
        .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
         rcases BO4 with zP|zP
         .obtain Bdl|Bdl:(t<=(2:ℤ)) \/(3:ℤ)<=t:=by omega
          .lia
          .lia
         .lia
       .linarith only[KG,MX,Mv,Rc,Rm,Zc,f4,f6,f8,f9,Tj,SX]
  .obtain hh2|hh2:=lt_or_ge a 1
   .obtain Vw|Vw:=lt_or_ge (t+4*τ-y) 1
    .linarith only[KG,MX,Mv,Qf,Rc,f5,f6,f9,Tj,hh2,Vw]
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[KG,MX,Mv,Qf,Rc,f5,f9,Tj,hh2,hh6]
       .obtain hh7|hh7:=lt_or_ge τ 2
        .linarith only[KG,MX,Mv,Rc,f5,f7,f9,Tj,hh6,hh7]
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         .obtain hh9|hh9:=lt_or_ge τ 3
          .linarith only[MQ,XJ,f7,hh6,hh8,hh9]
          .obtain vB|vB:=lt_or_ge (τ/2) 2
           .linarith only[Pt,vB,hh9]
           .obtain OO|OO|OO:=OO
            .linarith only[Pt,OO,vB]
            .obtain hh12|hh12:=lt_or_ge (τ/2) 3
             .linarith only[Pt,OO,hh12]
             .obtain hh13|hh13:=lt_or_ge ρ 3
              .linarith only[Pt,Qf,hh12,hh13,hh2]
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 27
               .linarith only[KG,MX,Mv,TZ,f5,f6,f7,f9,Tj,hh13,hh14]
               .obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) 2
                .obtain hh16|hh16:=lt_or_ge (τ/2) 4
                 .linarith only[KG,MX,Pt,Mv,TZ,f5,f7,f9,Tj,hh13,hh16]
                 .obtain W8|W8|W8:=W8
                  .linarith only[Pt,W8,hh16]
                  .linarith only[KG,MX,Mv,Qf,TZ,W8,f5,f9,Tj,hh2]
                  .linarith only[KG,MX,Pt,Mv,Qf,W8,f4,f9,Tj,hh16]
                .linarith only[KG,MX,Mv,TZ,f5,f6,f9,Tj,hh14,hh15,hh2]
            .linarith only[KG,MX,Pt,Mv,Qf,OO,f4,f9,Tj,vB]
         .linarith only[KG,MX,Mv,Rc,XJ,f5,f9,Tj,hh2,hh7,hh8]
      .linarith only[KG,MX,Mv,Qf,Rc,XJ,f5,f9,Tj,hh2,hh5]
     .linarith only[KG,MX,Mv,Rc,f5,f6,f9,Tj,hh2,Vw,SX]
   .obtain Vw|Vw:=lt_or_ge t 1
    .linarith only[Mv,MQ,f6,hh2,Vw]
    .obtain VQ|VQ|VQ|VQ:=VQ
     .linarith only[KG,MX,Mv,Rc,RF,VQ,f4,f6,f9,Tj,Vw]
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .linarith only[Zc,Vw,hh5]
      .obtain hh6|hh6:=lt_or_ge a 2
       .linarith only[KG,MX,Rc,TZ,VQ,Zc,f4,f6,f9,Tj,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (a/2) 1
        .linarith only[f3,f4,hh6,hh7]
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .linarith only[VQ,hh8]
         .obtain Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl:=Pl
          .linarith only[KG,MX,Mv,Rc,RF,Zc,f4,f6,f9,Pl,Tj,hh5]
          .obtain vB|vB:=lt_or_ge (τ/2) 2
           .linarith only[Pt,Pl,vB]
           .obtain OO|OO|OO:=OO
            .linarith only[Pt,OO,vB]
            .obtain hh12|hh12:=lt_or_ge (τ/2) 3
             .linarith only[Pt,OO,hh12]
             .linarith only[KG,MX,Pt,Mv,TZ,RF,Zc,f4,f6,f9,Tj,hh12,hh5]
            .linarith only[KG,MX,Pt,Mv,OO,VQ,f4,f9,Tj,vB]
          .linarith only[Zc,Pl,hh5]
          .obtain vB|vB:=lt_or_ge (a/2) 3
           .linarith only[KG,MX,Rc,TZ,RF,f3,f4,f6,f9,Pl,Tj,vB]
           .linarith only[KG,MX,Mv,Rc,TZ,RF,f3,f4,f9,Tj,vB]
          .obtain vB|vB:=lt_or_ge (a+y+ρ-2*τ) (-1)
           .obtain AGi|AGi:=lt_or_ge a 3
            .linarith only[KG,MX,Rc,TZ,VQ,f3,Zc,f6,f9,Tj,AGi,hh5,hh7]
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
             .obtain OO|OO|OO:=OO
              .linarith only[OO,MQ,VQ,Zc,Xc,AGi,hh12,hh5]
              .linarith only[KG,MX,TZ,OO,RF,Zc,f4,f6,f9,Pl,Tj,hh5]
              .linarith only[KG,MX,Mv,OO,VQ,Zc,Xc,f4,f6,f9,Tj,hh12,hh5]
             .obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 13
              .linarith only[MQ,RF,f6,vB,AGi,hh13]
              .obtain hh14|hh14:=lt_or_ge ρ 1
               .linarith only[KG,MX,TZ,MQ,RF,f4,f9,vB,AGi,hh14]
               .linarith only[KG,MX,Mv,TZ,Zc,Xc,f4,f6,f9,Tj,hh12,hh14,hh5]
           .obtain AGi|AGi:=lt_or_ge (a/2) 2
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
             .linarith only[XJ,vB,hh12]
             .obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
              .linarith only[XJ,Zc,Xc,hh12,hh13,hh5]
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 8
               .linarith only[KG,MX,Rc,RF,f3,Zc,f4,f6,f9,Tj,AGi,hh14,hh5]
               .linarith only[KG,MX,Rc,f3,XJ,Zc,f4,f6,f9,Tj,AGi,hh12,hh14,hh5]
            .linarith only[MQ,f3,f4,Pl,AGi]
          .obtain vB|vB:=lt_or_ge t 3
           .linarith only[Mv,f6,Pl,vB]
           .obtain AGi|AGi:=lt_or_ge (t/2) 2
            .linarith only[Zc,vB,AGi]
            .linarith only[KG,MX,Mv,Rc,TZ,RF,Zc,f4,f6,f9,Tj,AGi]
          .obtain OO|OO|OO:=OO
           .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
            rcases BO4 with zP|zP
            .lia
            .lia
           .obtain AGi|AGi:=lt_or_ge (τ/2) 3
            .linarith only[Pt,OO,AGi]
            .linarith only[KG,MX,Pt,Mv,TZ,RF,Zc,f4,f6,f9,Tj,AGi,hh5]
           .linarith only[KG,MX,Mv,OO,VQ,f3,f4,f9,Pl,Tj,hh7]
          .linarith only[KG,MX,Mv,Rc,TZ,RF,f4,f9,Pl,Tj]
          .linarith only[MQ,Pl]
          .linarith only[MQ,Pl]
     .obtain hh5|hh5:=lt_or_ge (a/2) 1
      .linarith only[VQ,f3,hh2,hh5]
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .linarith only[Zc,Vw,hh6]
       .obtain Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl:=Pl
        .linarith only[KG,MX,Mv,Rc,RF,VQ,Zc,f6,f9,Pl,Tj,hh6]
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .linarith only[Pt,Pl,hh8]
         .linarith only[KG,MX,Pt,Mv,TZ,RF,VQ,Zc,f6,f9,Tj,hh6,hh8]
        .linarith only[Zc,Pl,hh6]
        .linarith only[KG,MX,Mv,Rc,TZ,RF,VQ,f6,f9,Pl,Tj]
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .first | linarith only[KG,MX,Rc,TZ,RF,VQ,Zc,f6,f9,Tj,hh6,hh8] | (unfold SB W5 at zB;split_ifs at zB<;>omega)
         .obtain hh9|hh9:=lt_or_ge a 3
          .first | linarith only[KG,MX,Qf,Rc,TZ,VQ,Zc,f6,f9,Tj,hh6,hh9] | (unfold SB W5 at zB;split_ifs at zB<;>omega)
          .obtain vB|vB:=lt_or_ge (a/2) 2
           .linarith only[VQ,f3,vB,hh9]
           .linarith only[MQ,f3,f4,Pl,vB]
        .obtain hh8|hh8:=lt_or_ge (a/2) 3
         .linarith only[VQ,f3,Pl,Tj,hh8]
         .linarith only[KG,MX,Mv,Rc,TZ,RF,VQ,f3,f9,Tj,hh8]
        .linarith only[KG,MX,Mv,TZ,RF,VQ,Zc,f6,f9,Pl,Tj,hh6]
        .linarith only[KG,MX,Mv,Rc,TZ,RF,VQ,f9,Pl,Tj]
        .linarith only[MQ,Pl]
        .linarith only[MQ,Pl]
     .linarith only[KG,MX,Mv,Rc,TZ,RF,VQ,f4,f9,Tj]
 .obtain mZ|mZ:=lt_or_ge t 1
  .linarith only[Mv,f6,f7,Tj,mZ]
  .obtain Ko|Ko:=Ko
   .obtain Vw|Vw:=lt_or_ge (t/2) 1
    .linarith only[Zc,mZ,Vw]
    .obtain Rm|Rm|Rm:=Rm
     .linarith only[KG,MX,Mv,Rc,MQ,Ko,Rm,Zc,f4,f6,f9,Vw]
     .obtain hh5|hh5:=lt_or_ge (a/2) 2
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
       .linarith only[KG,MX,Qf,Rc,Ko,Zc,Xc,ZC,f4,f6,f9,Tj,Vw,hh6]
       .obtain hh7|hh7:=lt_or_ge (ρ/2) 0
        .obtain hh8|hh8:=lt_or_ge a 3
         .linarith only[ZO,Qf,f8,hh7,hh8]
         .obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
          .linarith only[Qf,Ko,XJ,Tj,hh8,hh9]
          .linarith only[KG,MX,Mv,Rc,MQ,f3,XJ,f4,f8,f9,hh5,hh9]
        .linarith only[KG,MX,ZO,Mv,Rc,MQ,Ko,f5,f6,f9,mZ,hh7]
      .obtain hh6|hh6:=lt_or_ge t 3
       .linarith only[Mv,f3,f4,f6,Tj,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (t/2) 2
        .linarith only[Zc,hh6,hh7]
        .obtain hh8|hh8:=lt_or_ge ρ (-2)
         .obtain hh9|hh9:=lt_or_ge (ρ/2) (-1)
          .obtain vB|vB:=lt_or_ge (a/2) 4
           .linarith only[Qf,f3,f4,f8,vB,hh8]
           .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
            rcases BO4 with zP|zP
            .obtain Bdl|Bdl:(((t)/2)<=(2:ℤ)) \/(3:ℤ)<=((t)/2):=by omega
             .lia
             .lia
            .lia
          .linarith only[ZO,hh8,hh9]
         .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
          rcases BO4 with zP|zP
          .lia
          .lia
     .obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       .linarith only[ZO,Qf,Ko,XJ,Tj,hh5,hh6]
       .linarith only[KG,MX,Mv,Rc,MQ,Rm,XJ,f4,f8,f9,hh6]
      .linarith only[KG,MX,ZO,Mv,Rc,MQ,Ko,f5,f6,f9,mZ,hh5]
   .linarith only[Ko,Tj]
theorem OgK {j:ℕ} (OA:2<=j):
 Brp ⟨217832,2257344,0,-227312,-2257169,2906816,0⟩ DDt 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=N2 s div info OA
  norm_num [DDt,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=N4 s div info OA
  norm_num [DDt,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=N5 s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [DDt,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=N6 s div info OA
  norm_num [DDt,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=N7 s div info OA
  norm_num [DDt,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem OJJ {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:(⟨6226243,2925490,3936928,954588,76791,383376,244671⟩:SK).total
  ((⟨217832,2257344,0,-227312,-2257169,2906816,0⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs ⟨6226243,2925490,3936928,954588,76791,383376,244671⟩
   3999610 500 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[SK.total,lK.eval] at RA
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
theorem OJi {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:(⟨6226243,3144490,3936928,1173588,56791,158376,224671⟩:SK).total
  ((⟨217832,2257344,0,-227312,-2257169,2906816,0⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs ⟨6226243,3144490,3936928,1173588,56791,158376,224671⟩
   3999610 500 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[SK.total,lK.eval] at RA
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
private theorem N9 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1083588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ASJ:=info.floor.second OA
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\ 0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ/\ 0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\ 0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\ 0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\ 0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OC dv
 have ZO:0<=(ρ)-2*(ρ/2)/\ 0<=1-(ρ)+2*(ρ/2):=by omega
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ:0<=y/\ 0<=1-y:=OD yl yh
 have Ko:0<= -τ \/0<= -y:=OC yu
 have RF:0<=(8*a+20*ρ-8*τ)-a+3*y \/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=OC OJ
 have VQ:0<= -τ \/0<=(8*a+20*ρ-8*τ)-1 \/0<= -(a%2) \/0<= -ρ-2/\ 0<=3*a-8*τ:=OD pos d
 have Z9:0<=τ-(2) \/0<=(0)-τ \/0<=(8*a+20*ρ-8*τ)-(5) \/0<=(3)-(8*a+20*ρ-8*τ) \/0<=H-1:=OD e1 mh
 have Qb:0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= τ-1 \/ 0 <= -a:=by have BZX:=s.ht;clear * - d e0 BZX;omega
 have Rm:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y \/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OC AwT
 have XJ:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\ 0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC ze
 have Zc:0<=(t)-2*(t/2)/\ 0<=1-(t)+2*(t/2):=by omega
 have Xc:0<=φ+t-2*(t/2):=OC ASJ
 have WH:0<=φ+1:=OC ASJ
 have ZC:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\ 0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f41:0<=(3*a+1)-(3*a+1)/\ 0<= -((3*a+1)-(3*a+1)):=by omega
 have qG:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\ 0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have XW:0<=(t+4*τ-y)-(t+4*τ-y)/\ 0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f44:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have Oy:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have SU:0 <= (SB 2 τ):=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OC dv
 have ALO:0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have ADO:0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AX6:0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 by_contra! zB
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1083588*((a%2))+0):=OC zB
 obtain Tj|Tj:=lt_or_ge φ 0
 .obtain mZ|mZ:=lt_or_ge (t/2) 0
  .linarith only[Mv,MQ,Zc,f6,f7,mZ]
  .obtain Qb|Qb|Qb:=Qb
   .obtain Vw|Vw:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    .obtain SX|SX:=lt_or_ge (2*a+5*ρ-2*τ) 2
     .obtain hh5|hh5:=lt_or_ge τ 1
      .linarith only[MQ,Qb,XJ,f7,Vw,hh5]
      .obtain Ko|Ko:=Ko
       .linarith only[Ko,hh5]
       .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
        .linarith only[Oy,hh5]
        .linarith only[Mv,MQ,Oy,f6,f7]
        .linarith only[KG,SU,MX,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ,hh5]
        .linarith only[KG,SU,MX,MQ,Qb,Xc,Oy,f5,f6,f9,Tj,mZ,hh5]
        .linarith only[Ko,Xc,Oy,Tj,mZ,hh5]
        .linarith only[KG,SU,MX,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ,hh5]
        .obtain RF|RF:=RF
         .obtain Rm|Rm|Rm:=Rm
          .obtain vB|vB:=lt_or_ge (τ/2) 1
           .linarith only[Pt,vB,hh5]
           .linarith only[Pt,Ko,RF,Oy,vB,SX]
          .linarith only[KG,SU,MX,Mv,Ko,Rm,WH,f4,Oy,f9,hh5]
          .linarith only[KG,SU,MX,Mv,Ko,Rm,WH,f4,Oy,f9,hh5]
         .obtain hh9|hh9:=lt_or_ge (τ/2) 1
          .linarith only[Pt,hh5,hh9]
          .linarith only[KG,SU,MX,Pt,Ko,RF,WH,f4,Oy,f9,SX,hh9]
        .linarith only[KG,SU,MX,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ,hh5]
        .linarith only[KG,SU,MX,MQ,Qb,f4,Oy,f5,f6,f9,Tj,hh5]
        .linarith only[Ko,XJ,Oy,Tj,Vw,hh5]
        .linarith only[Ko,Oy,Tj,hh5]
        .linarith only[XJ,Oy,Tj,Vw]
     .obtain Ko|Ko:=Ko
      .linarith only[MQ,Ko,Qb,XJ,f7,Vw]
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .linarith only[MQ,Qb,XJ,Oy,f7,Vw]
       .linarith only[Mv,MQ,Oy,f6,f7]
       .linarith only[KG,SU,MX,Mv,MQ,Xc,WH,f4,Oy,f6,f9,mZ,SX]
       .linarith only[KG,SU,MX,MQ,Xc,f4,Oy,f5,f6,f9,Tj,mZ,SX]
       .linarith only[KG,SU,MX,Mv,Ko,Xc,WH,f4,Oy,f9,mZ,SX]
       .linarith only[KG,SU,MX,Mv,Ko,Xc,WH,f4,Oy,f6,f9,mZ,SX]
       .obtain hh7|hh7:=lt_or_ge (τ/2) 1
        .linarith only[Pt,MQ,Qb,XJ,f7,Vw,hh7]
        .obtain Rm|Rm|Rm:=Rm
         .obtain hh9|hh9:=lt_or_ge t 3
          .obtain vB|vB:=lt_or_ge (a/2) 2
           .linarith only[KG,SU,MX,Pt,Mv,Ko,f3,WH,f4,Oy,f9,vB,hh7]
           .linarith only[KG,SU,MX,Pt,Mv,Ko,f3,WH,Oy,f6,f9,vB,hh7,hh9]
          .linarith only[KG,SU,MX,Pt,Ko,Rm,WH,f4,Oy,f6,f9,hh7,hh9]
         .linarith only[KG,SU,MX,Pt,Mv,Ko,Rm,WH,f4,Oy,f9,hh7]
         .linarith only[KG,SU,MX,Pt,Mv,Ko,Rm,WH,f4,Oy,f9,hh7]
       .linarith only[KG,SU,MX,Mv,Ko,Xc,f4,Oy,f6,f9,Tj,mZ,SX]
       .linarith only[KG,SU,MX,Mv,MQ,Xc,WH,f4,Oy,f6,f9,mZ,SX]
       .linarith only[KG,SU,MX,Ko,XJ,Xc,f4,Oy,f6,f9,Tj,mZ,Vw,SX]
       .linarith only[KG,SU,MX,Ko,XJ,Xc,f4,Oy,f6,f9,Tj,mZ,Vw,SX]
       .linarith only[XJ,Oy,Tj,Vw]
    .obtain SX|SX:=lt_or_ge (2*a+5*ρ-2*τ) 2
     .obtain hh5|hh5:=lt_or_ge t 2
      .linarith only[KG,SU,MX,Mv,MQ,XJ,WH,f4,f6,f8,f9,Vw,hh5]
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .linarith only[Zc,hh5,hh6]
       .obtain Rm|Rm|Rm:=Rm
        .linarith only[KG,SU,MX,Qb,Rm,XJ,Xc,WH,f4,f6,f7,f9,Vw,hh6]
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .linarith only[Qb,hh8]
         .obtain hh9|hh9:=lt_or_ge ρ (-1)
          .obtain vB|vB:=lt_or_ge a 6
           .linarith only[Qb,f8,vB,hh9]
           .obtain AGi|AGi:=lt_or_ge (a+y+ρ-2*τ) 5
            .linarith only[Mv,Rm,f8,vB,AGi,SX]
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             .linarith only[Mv,Rm,XJ,f8,vB,hh12,SX]
             .linarith only[Mv,MQ,Rm,XJ,f8,hh12,SX]
          .linarith only[KG,SU,MX,MQ,Rm,Xc,f4,f6,f9,Tj,SX,hh6,hh9]
        .linarith only[KG,SU,MX,Mv,MQ,Rm,Xc,f4,f6,f8,f9,Tj,hh6]
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge a 4
       .linarith only[f8,SX,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .linarith only[f3,f4,hh6,hh7]
        .obtain hh8|hh8:=lt_or_ge t 3
         .linarith only[KG,SU,MX,Mv,MQ,f3,WH,f6,f9,SX,hh5,hh7,hh8]
         .obtain hh9|hh9:=lt_or_ge (a/2) 3
          .obtain Ko|Ko:=Ko
           .linarith only[KG,SU,MX,Mv,Ko,f3,WH,f4,f6,f9,SX,hh8,hh9]
           .linarith only[KG,SU,MX,Ko,f3,XJ,WH,f4,f6,f9,Vw,SX,hh8,hh9]
          .obtain vB|vB:=lt_or_ge t 4
           .obtain Rm|Rm|Rm:=Rm
            .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
             rcases BO4 with zP|zP
             .lia
             .lia
            .linarith only[KG,SU,MX,Mv,MQ,f3,Rm,WH,f6,f9,vB,SX,hh9]
            .linarith only[KG,SU,MX,Mv,MQ,f3,Rm,WH,f6,f9,vB,SX,hh9]
           .obtain AGi|AGi:=lt_or_ge (a/2) 4
            .obtain Ko|Ko:=Ko
             .linarith only[KG,SU,MX,Mv,Ko,f3,WH,f4,f6,f9,vB,AGi,SX]
             .obtain Rm|Rm|Rm:=Rm
              .first | linarith only[KG,SU,MX,MQ,f3,Qb,Rm,WH,f4,f9,hh5,hh9] | (unfold SB W5 at zB;split_ifs at zB<;>omega)
              .linarith only[KG,SU,MX,Ko,f3,Rm,WH,f4,f6,f9,vB,AGi,SX]
              .linarith only[KG,SU,MX,Ko,f3,Rm,WH,f4,f6,f9,vB,AGi,SX]
            .obtain RF|RF:=RF
             .obtain Ko|Ko:=Ko
              .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
               rcases BO4 with zP|zP
               .obtain Bdl|Bdl:(y<=(0:ℤ)) \/(1:ℤ)<=y:=by omega
                .lia
                .lia
               .lia
              .obtain Rm|Rm|Rm:=Rm
               .first | linarith only[KG,SU,MX,MQ,f3,Qb,Rm,WH,f4,f9,AGi,hh5] | (unfold SB W5 at zB;split_ifs at zB<;>omega)
               .linarith only[KG,SU,MX,Mv,Ko,RF,f3,Rm,WH,f4,f9,AGi]
               .linarith only[KG,SU,MX,Mv,Ko,RF,f3,Rm,WH,f4,f9,AGi]
             .first | linarith only[KG,SU,MX,MQ,RF,f3,Qb,WH,f4,f9,AGi,hh5] | (unfold SB W5 at zB;split_ifs at zB<;>omega)
      .linarith only[KG,SU,MX,Mv,MQ,XJ,WH,f4,f8,f9,Vw,hh5]
   .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
    .linarith only[Qb,Oy]
    .linarith only[Mv,MQ,Oy,f6,f7]
    .linarith only[Qf,Qb,Oy,f7]
    .linarith only[Qf,MQ,Qb,Oy,f7]
    .linarith only[Mv,MQ,Qb,Oy,f6,f7]
    .linarith only[Qf,Qb,Xc,Oy,f7,Tj,mZ]
    .obtain Ko|Ko:=Ko
     .linarith only[Ko,Qb]
     .obtain hh5|hh5:=lt_or_ge (τ/2) 1
      .linarith only[Pt,Qb,hh5]
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .linarith only[KG,SU,MX,Pt,Mv,Ko,Zc,WH,f4,Oy,f6,f9,hh5,hh6]
       .obtain RF|RF:=RF
        .obtain Rm|Rm|Rm:=Rm
         .linarith only[KG,SU,MX,Pt,Ko,Rm,Xc,WH,f4,Oy,f6,f9,hh5,hh6]
         .linarith only[KG,SU,MX,Pt,Mv,Ko,Rm,WH,f4,Oy,f9,hh5]
         .linarith only[KG,SU,MX,Pt,Mv,Ko,Rm,WH,f4,Oy,f9,hh5]
        .linarith only[KG,SU,MX,Pt,Ko,RF,Xc,WH,f4,Oy,f6,f9,hh5,hh6]
    .obtain Ko|Ko:=Ko
     .linarith only[Ko,Qb]
     .linarith only[KG,SU,MX,Qf,Ko,Qb,f4,Oy,f6,f7,f9,Tj]
    .linarith only[KG,SU,MX,Qf,MQ,Qb,f4,Oy,f6,f7,f9,Tj]
    .obtain Ko|Ko:=Ko
     .linarith only[Ko,Qb]
     .obtain Rm|Rm|Rm:=Rm
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,f4,Oy,f9,Tj]
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,WH,f4,Oy,f9]
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,WH,f4,Oy,f9]
    .linarith only[MQ,Qb,Oy,Tj]
    .obtain Ko|Ko:=Ko
     .linarith only[Ko,Qb]
     .obtain Rm|Rm|Rm:=Rm
      .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
       rcases BO4 with zP|zP
       .obtain Bdl|Bdl:(((τ)/2)<=(0:ℤ)) \/(1:ℤ)<=((τ)/2):=by omega
        .lia
        .lia
       .lia
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,WH,f4,Oy,f9]
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,WH,f4,Oy,f9]
   .obtain Ko|Ko:=Ko
    .linarith only[KG,SU,MX,Qf,MQ,Ko,Qb,Xc,f5,f6,f9,Tj,mZ]
    .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
     .linarith only[KG,SU,MX,Qf,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
     .linarith only[Mv,MQ,Oy,f6,f7]
     .linarith only[KG,SU,MX,Qf,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
     .linarith only[KG,SU,MX,Qf,MQ,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
     .linarith only[KG,SU,MX,Qf,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
     .linarith only[KG,SU,MX,Qf,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
     .linarith only[KG,SU,MX,Qf,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
     .linarith only[KG,SU,MX,Qf,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
     .linarith only[KG,SU,MX,Qf,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
     .linarith only[KG,SU,MX,Qf,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
     .linarith only[KG,SU,MX,Qf,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
     .linarith only[KG,SU,MX,Qf,Ko,Qb,Xc,Oy,f5,f6,f9,Tj,mZ]
 .obtain RF|RF:=RF
  .obtain Qb|Qb|Qb:=Qb
   .obtain Vw|Vw:=lt_or_ge a 1
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .linarith only[KG,SU,MX,Mv,MQ,Qb,Oy,f5,f9,Tj,Vw]
       .linarith only[Mv,MQ,Oy,f6,f7]
       .linarith only[MQ,Qb,XJ,Oy,f7,hh5]
       .linarith only[MQ,Qb,XJ,Oy,f7,hh5]
       .linarith only[Mv,MQ,Qb,XJ,Oy,f6,f7,hh5]
       .linarith only[Mv,MQ,Qb,XJ,Oy,f6,f7,hh5]
       .linarith only[Oy,SX]
       .obtain Ko|Ko:=Ko
        .linarith only[KG,SU,MX,Mv,MQ,Ko,Qb,f5,f9,Tj,Vw]
        .first
         | (clear * - KG SU ha ht mn hn tt0 mh yl yh yu dv d mi Tj Vw SX hh5 Ko Qb Oy ze;omega)
         | linarith only[KG,SU,f8,f9,MX,Pt,MQ,Ko,Qb,Oy,ze,Tj,Vw,SX,hh5]
         | (clear * - KG SU ha ht mn hn tt0 mh yl yh yu dv d mi Tj Vw SX hh5 Ko Qb Oy ze
            obtain hτ|hτ:=lt_or_ge (τ/2) 3<;>omega)
       .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
        rcases BO4 with zP|zP
        .lia
        .lia
       .linarith only[KG,SU,MX,Mv,MQ,Qb,XJ,Oy,f5,f7,f9,hh5]
       .linarith only[KG,SU,MX,Mv,MQ,Qb,XJ,Oy,f5,f7,f9,hh5]
       .linarith only[KG,SU,MX,Mv,MQ,Qb,XJ,Oy,f5,f9,Vw,hh5]
      .linarith only[XJ,SX,hh5]
     .obtain Ko|Ko:=Ko
      .linarith only[KG,SU,MX,Mv,MQ,Ko,Qb,f5,f9,Tj,Vw]
      .linarith only[KG,SU,MX,Mv,Ko,Qb,f5,f9,Tj,Vw,SX]
    .obtain SX|SX:=lt_or_ge t 1
     .linarith only[Mv,MQ,f6,Vw,SX]
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       .obtain hh7|hh7:=lt_or_ge (a%2) 1
        .obtain Ko|Ko:=Ko
         .linarith only[KG,SU,MX,Mv,MQ,Ko,Qb,f9,Tj,hh7]
         .obtain Rm|Rm|Rm:=Rm
          .linarith only[KG,SU,MX,Mv,MQ,RF,Rm,f9,Tj,hh5,hh7]
          .linarith only[KG,SU,MX,Mv,Ko,RF,Rm,f9,Tj,hh5,hh7]
          .linarith only[KG,SU,MX,Mv,Ko,RF,Rm,f9,Tj,hh5,hh7]
        .obtain hh8|hh8:=lt_or_ge y 1
         .obtain hh9|hh9:=lt_or_ge t 2
          .linarith only[Mv,MQ,Qb,f6,f8,hh5,hh9]
          .obtain Rm|Rm|Rm:=Rm
           .first | linarith only[KG,SU,MX,MQ,Qb,Rm,f4,f9,Tj,Vw,hh5] | (unfold SB W5 at zB;split_ifs at zB<;>omega)
           .linarith only[KG,SU,MX,Mv,RF,Rm,f4,f6,f9,Tj,hh8,hh9]
           .linarith only[KG,SU,MX,Mv,RF,Rm,f4,f6,f9,Tj,hh8,hh9]
         .obtain hh9|hh9:=lt_or_ge (t/2) 1
          .linarith only[Mv,Qb,Zc,f6,f8,hh5,hh8,hh9]
          .obtain vB|vB:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           .obtain Ko|Ko:=Ko
            .linarith only[Ko,Qb,XJ,vB,hh5,hh8]
            .linarith only[Ko,hh8]
           .obtain AGi|AGi:=lt_or_ge (2*a+5*ρ-2*τ) 1
            .linarith only[MQ,RF,XJ,f8,vB,AGi]
            .obtain Ko|Ko:=Ko
             .linarith only[KG,SU,MX,Mv,Ko,f4,f9,Tj,AGi,hh8]
             .linarith only[Ko,hh8]
       .linarith only[ZO,hh5,hh6]
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .linarith only[KG,SU,MX,Mv,MQ,f4,Oy,f9,Tj,Vw,hh5]
       .linarith only[Oy,SX]
       .linarith only[KG,SU,MX,Mv,f4,Oy,f6,f9,Tj,Vw,SX,hh5]
       .linarith only[MQ,Oy,Vw,hh5]
       .linarith only[KG,SU,MX,Mv,MQ,f4,Oy,f6,f9,Tj,Vw,hh5]
       .linarith only[KG,SU,MX,Mv,f4,Oy,f6,f9,Tj,Vw,SX,hh5]
       .obtain Ko|Ko:=Ko
        .linarith only[KG,SU,MX,Mv,MQ,Ko,f4,f9,Tj,Vw,hh5]
        .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
         rcases BO4 with zP|zP
         .obtain Bdl|Bdl:(((ρ)/2)<=(-1:ℤ)) \/(0:ℤ)<=((ρ)/2):=by omega
          .lia
          .obtain CEC|CEC:(((τ)/2)<=(0:ℤ)) \/(1:ℤ)<=((τ)/2):=by omega
           .lia
           .lia
         .lia
       .obtain Ko|Ko:=Ko
        .linarith only[KG,SU,MX,Mv,MQ,Ko,f4,f9,Tj,Vw,hh5]
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .linarith only[Qb,hh8]
         .linarith only[KG,SU,MX,Ko,f4,Oy,f6,f9,Vw,SX,hh5,hh8]
       .linarith only[KG,SU,MX,Mv,Qb,f4,Oy,f6,f9,Vw,SX,hh5]
       .obtain Ko|Ko:=Ko
        .linarith only[KG,SU,MX,Mv,MQ,Ko,f4,f9,Tj,Vw,hh5]
        .linarith only[KG,SU,MX,Ko,f4,Oy,f6,f9,Tj,Vw,SX,hh5]
       .obtain Ko|Ko:=Ko
        .linarith only[KG,SU,MX,Mv,MQ,Ko,f4,f9,Tj,Vw,hh5]
        .linarith only[KG,SU,MX,Ko,f4,Oy,f6,f9,Tj,Vw,SX,hh5]
       .obtain Ko|Ko:=Ko
        .linarith only[KG,SU,MX,Mv,MQ,Ko,f4,f9,Tj,Vw,hh5]
        .obtain Rm|Rm|Rm:=Rm
         .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
          rcases BO4 with zP|zP
          .obtain Bdl|Bdl:(((ρ)/2)<=(-1:ℤ)) \/(0:ℤ)<=((ρ)/2):=by omega
           .lia
           .obtain CEC|CEC:(((τ)/2)<=(0:ℤ)) \/(1:ℤ)<=((τ)/2):=by omega
            .lia
            .lia
          .lia
         .linarith only[KG,SU,MX,Mv,Ko,Rm,f4,Oy,f6,f9,SX,hh5]
         .linarith only[KG,SU,MX,Mv,Ko,Rm,f4,Oy,f6,f9,SX,hh5]
   .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
    .linarith only[Qb,Oy]
    .linarith only[Mv,MQ,Oy,f6,f7]
    .linarith only[Qf,Qb,Oy,f7]
    .linarith only[Qf,MQ,Qb,Oy,f7]
    .linarith only[Mv,MQ,Qb,Oy,f6,f7]
    .linarith only[Mv,Qf,MQ,Qb,Oy,f6,f7]
    .obtain Ko|Ko:=Ko
     .linarith only[Ko,Qb]
     .obtain Rm|Rm|Rm:=Rm
      .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
       rcases BO4 with zP|zP
       .obtain Bdl|Bdl:(((ρ)/2)<=(-1:ℤ)) \/(0:ℤ)<=((ρ)/2):=by omega
        .lia
        .obtain CEC|CEC:(((τ)/2)<=(0:ℤ)) \/(1:ℤ)<=((τ)/2):=by omega
         .lia
         .lia
       .lia
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,f4,Oy,f9,Tj]
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,f4,Oy,f9,Tj]
    .obtain SX|SX:=lt_or_ge (τ/2) 1
     .linarith only[Pt,Qb,SX]
     .obtain Ko|Ko:=Ko
      .linarith only[Ko,Qb]
      .linarith only[KG,SU,MX,Pt,Mv,Qf,Ko,f4,Oy,f5,f6,f9,SX]
    .obtain Ko|Ko:=Ko
     .linarith only[Ko,Qb]
     .linarith only[KG,SU,MX,Mv,Ko,RF,Qb,f4,Oy,f5,f6,f9]
    .obtain Ko|Ko:=Ko
     .linarith only[Ko,Qb]
     .obtain Rm|Rm|Rm:=Rm
      .linarith only[KG,SU,MX,Mv,Ko,RF,Qb,Rm,f4,Oy,f9]
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,f4,Oy,f9,Tj]
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,f4,Oy,f9,Tj]
    .linarith only[KG,SU,MX,Mv,Qf,MQ,Qb,f4,Oy,f9]
    .obtain Ko|Ko:=Ko
     .linarith only[Ko,Qb]
     .obtain Rm|Rm|Rm:=Rm
      .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
       rcases BO4 with zP|zP
       .obtain Bdl|Bdl:(t<=(0:ℤ)) \/(1:ℤ)<=t:=by omega
        .lia
        .obtain CEC|CEC:(((ρ)/2)<=(-1:ℤ)) \/(0:ℤ)<=((ρ)/2):=by omega
         .lia
         .obtain Ckg|Ckg:(((τ)/2)<=(0:ℤ)) \/(1:ℤ)<=((τ)/2):=by omega
          .lia
          .lia
       .lia
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,f4,f5,f9,Tj]
      .linarith only[KG,SU,MX,Mv,Ko,Qb,Rm,f4,f5,f9,Tj]
   .obtain Vw|Vw:=lt_or_ge (t+4*τ-y) 1
    .linarith only[KG,SU,MX,Mv,Qf,MQ,Qb,f5,f6,f9,Tj,Vw]
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .linarith only[KG,SU,MX,Mv,Qf,MQ,Qb,Oy,f5,f9,Tj]
       .linarith only[Mv,MQ,Oy,f6,f7]
       .linarith only[Qf,MQ,XJ,Oy,f7,hh5]
       .linarith only[Qf,MQ,XJ,Oy,f7,hh5]
       .linarith only[Oy,Vw]
       .linarith only[Mv,Qf,MQ,XJ,Oy,f6,f7,hh5]
       .linarith only[Oy,SX]
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .linarith only[KG,SU,MX,Mv,Qf,MQ,Qb,f5,f9,Tj,hh7]
        .obtain Ko|Ko:=Ko
         .linarith only[KG,SU,MX,Mv,MQ,Ko,f4,f7,f9,Tj,hh7]
         .linarith only[KG,SU,MX,Mv,Qf,Ko,Oy,f5,f6,f7,f9,hh7]
       .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
        rcases BO4 with zP|zP
        .lia
        .lia
       .linarith only[KG,SU,MX,Mv,Qf,MQ,XJ,Oy,f5,f7,f9,hh5]
       .linarith only[KG,SU,MX,Mv,Qf,MQ,XJ,Oy,f5,f7,f9,hh5]
       .linarith only[KG,SU,MX,Mv,Qf,MQ,Qb,XJ,Oy,f5,f9,hh5]
      .linarith only[XJ,SX,hh5]
     .obtain Ko|Ko:=Ko
      .linarith only[KG,SU,MX,Mv,Qf,MQ,Ko,Qb,f5,f9,Tj]
      .linarith only[KG,SU,MX,Mv,Ko,Qb,f5,f6,f9,Tj,Vw,SX]
  .obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   .linarith only[KG,SU,MX,Mv,Qf,MQ,RF,f5,f6,f9,Tj,hh2]
   .obtain Vw|Vw:=lt_or_ge (a+y+ρ-2*τ) 0
    .obtain SX|SX:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
      .linarith only[KG,SU,MX,Mv,Qf,MQ,XJ,Oy,f5,f9,Tj,SX]
      .linarith only[Mv,MQ,Oy,f6,f7]
      .linarith only[Qf,MQ,XJ,Oy,f7,SX]
      .linarith only[Qf,MQ,XJ,Oy,f7,SX]
      .linarith only[Oy,hh2]
      .linarith only[Mv,Qf,MQ,XJ,Oy,f6,f7,SX]
      .linarith only[Oy,Vw]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[KG,SU,MX,Qf,MQ,RF,XJ,f4,Oy,f6,f9,SX,hh6]
       .obtain Ko|Ko:=Ko
        .linarith only[KG,SU,MX,Mv,MQ,Ko,f4,f7,f9,Tj,hh6]
        .linarith only[KG,SU,MX,Mv,Qf,Ko,Oy,f5,f6,f7,f9,hh6]
      .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
       rcases BO4 with zP|zP
       .lia
       .lia
      .linarith only[KG,SU,MX,Mv,Qf,MQ,XJ,Oy,f5,f7,f9,SX]
      .linarith only[KG,SU,MX,Mv,Qf,MQ,XJ,Oy,f5,f7,f9,SX]
      .linarith only[KG,SU,MX,Mv,MQ,RF,XJ,f4,Oy,f5,f9,SX]
     .linarith only[XJ,Vw,SX]
    .obtain Ko|Ko:=Ko
     .linarith only[KG,SU,MX,Mv,Qf,MQ,Ko,RF,f5,f9,Tj]
     .obtain Qb|Qb|Qb:=Qb
      .obtain hh6|hh6:=lt_or_ge a 1
       .linarith only[KG,SU,MX,Mv,Ko,f5,f6,f9,Tj,hh2,Vw,hh6]
       .obtain Z9|Z9|Z9|Z9|Z9:=Z9
        .linarith only[KG,SU,MX,Mv,Ko,RF,Z9,f4,f9,Tj,Vw]
        .linarith only[KG,SU,MX,Mv,MQ,RF,Z9,f4,f9,Tj,hh6]
        .obtain hh8|hh8:=lt_or_ge t 1
         .linarith only[Mv,MQ,f6,hh6,hh8]
         .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
          rcases BO4 with zP|zP
          .obtain Bdl|Bdl:(((ρ)/2)<=(-1:ℤ)) \/(0:ℤ)<=((ρ)/2):=by omega
           .lia
           .obtain CEC|CEC:(((τ)/2)<=(0:ℤ)) \/(1:ℤ)<=((τ)/2):=by omega
            .lia
            .lia
          .lia
        .obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         .linarith only[KG,SU,MX,MQ,RF,Z9,f4,f6,f9,Tj,hh6,hh8]
         .obtain hh9|hh9:=lt_or_ge t 1
          .linarith only[Mv,MQ,f6,hh6,hh9]
          .obtain vB|vB:=lt_or_ge τ 1
           .linarith only[KG,SU,MX,Ko,RF,Qb,f4,f6,f9,Tj,vB,hh9]
           .linarith only[KG,SU,MX,Ko,RF,Z9,f4,f9,Tj,vB,Vw]
        .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
         rcases BO4 with zP|zP
         .obtain Bdl|Bdl:(τ<=(0:ℤ)) \/(1:ℤ)<=τ:=by omega
          .lia
          .lia
         .lia
      .have BO4:τ % 4=0 \/τ % 4=2:=OC dv
       rcases BO4 with zP|zP
       .obtain Bdl|Bdl:(((ρ)/2)<=(-1:ℤ)) \/(0:ℤ)<=((ρ)/2):=by omega
        .lia
        .obtain CEC|CEC:(((τ)/2)<=(0:ℤ)) \/(1:ℤ)<=((τ)/2):=by omega
         .lia
         .lia
       .lia
      .linarith only[KG,SU,MX,Mv,Ko,Qb,f5,f6,f9,Tj,hh2,Vw]
def C5w:SK:=⟨6371243,3094490,3856928,1083588,56791,194000,224671⟩
theorem Oke {j:ℕ} (OA:j=1):
 Brp ⟨316136,1470912,0,315511,-1472734,5000,1562000⟩ C5w 2 5 j:=by
 intro k a H ρ τ y t φ i m s dv OJ info
 have Kw:=s.kind
 have v:=GZW OA s dv OJ info
 have ha:=s.ha
 have rem:a%2 <= 1:=by clear * -;omega
 interval_cases k
 .norm_num [CWT,C5w,SK.pen,SK.node] at v ⊢
  linarith only [v,rem]
 .norm_num [CWT,C5w,SK.pen,SK.node] at v ⊢
  linarith only [v,rem]
 .by_cases ap:(1:ℤ)<=a
  .norm_num [CWT,C5w,SK.pen,SK.node,ap] at v ⊢
   linarith only [v,rem]
  .have aa:a=0:=OD ha ap
   norm_num [CWT,C5w,SK.pen,SK.node,aa] at v ⊢
   exact v
 .norm_num [CWT,C5w,SK.pen,SK.node] at v ⊢
  linarith only [v,rem]
 .have u:=N9 s dv info OA
  norm_num [C5w,SK.pen,SK.node,lK.eval] at u ⊢
  linarith only [u]
theorem OKK {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:(⟨6371243,3094490,3856928,1083588,56791,194000,224671⟩:SK).total
  ((⟨316136,1470912,0,315511,-1472734,5000,1562000⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs ⟨6371243,3094490,3856928,1083588,56791,194000,224671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[SK.total,lK.eval] at RA
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end
section
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn
open vA
inductive FkD (t n₀ LG Lc MW E F Ts:ℤ):Prop
 | one
   (RA:ABs DPO 4001610 1000 t n₀ LG Lc MW E F Ts)
   (flat:ABs Cwo 4017610 1000 t n₀ LG Lc MW E F Ts)
   (L5:ABs Cp3 4200000 0 t n₀ LG Lc MW E F Ts)
   (L6:ABs Cp4 4199995 0 t n₀ LG Lc MW E F Ts)
 | twoZero
   (RA:ABs C55 4001610 1000 t n₀ LG Lc MW E F Ts)
   (flat:ABs DDu 4006410 1000 t n₀ LG Lc MW E F Ts)
   (bz0:ABs CiT 4199997 0 t n₀ LG Lc MW E F Ts)
   (K6:ABs CiU 4199997 0 t n₀ LG Lc MW E F Ts)
   (K7:ABs CiV 4200000 0 t n₀ LG Lc MW E F Ts)
   (L7:ABs Cpw 4199999 0 t n₀ LG Lc MW E F Ts)
   (L8:ABs Cpx 4200001 0 t n₀ LG Lc MW E F Ts)
   (L9:ABs Cpy 4199997 0 t n₀ LG Lc MW E F Ts)
 | twoFirst
   (RA:ABs CWT 4001610 1000 t n₀ LG Lc MW E F Ts)
   (K3:ABs DO1 4001610 1000 t n₀ LG Lc MW E F Ts)
   (flat:ABs DDv 4009610 1000 t n₀ LG Lc MW E F Ts)
   (den:ABs C5w 4001610 1000 t n₀ LG Lc MW E F Ts)
   (K5:ABs Cis 4200003 0 t n₀ LG Lc MW E F Ts)
   (K9:ABs Cp9 4199996 0 t n₀ LG Lc MW E F Ts)
   (Kj:ABs CqA 4199998 0 t n₀ LG Lc MW E F Ts)
 | twoDeep
   (RA:ABs CiF 3999610 500 t n₀ LG Lc MW E F Ts)
   (K3:ABs DY4 3999610 500 t n₀ LG Lc MW E F Ts)
   (AD1:ABs DDs 3999610 500 t n₀ LG Lc MW E F Ts)
   (Yw:ABs DDt 3999610 500 t n₀ LG Lc MW E F Ts)
   (bd0:ABs CiR 3999979 0 t n₀ LG Lc MW E F Ts)
   (K4:ABs CiS 3999980 0 t n₀ LG Lc MW E F Ts)
   (K8:ABs Cpv 3999978 0 t n₀ LG Lc MW E F Ts)
end ProximityPrize.SubmissionBinaryLower.ufn
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ucZ ucV ucK ubY ubQ
open ucg ucb udR uby ucu vA
open udD (VJ)
open udj (three)
open scoped Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 6500
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem OfE {Kc Kl:I->Fld} {q:ℕ} (hq:q=1\/q=2)
 (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
 (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
 (BSf:VF f+3*(three f).card<=289413)
 (ones:count f.k 1<=262535)
 (Sk:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402)
 (DAY:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317876000+1210*count f.k 3)
 (C6K:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
 (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<334947001+1053*count f.k 3)
 (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset I)
 (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
 (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
 :
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:ℤ:=count f.k 0
 let LG:ℤ:=count f.k 1
 let Lc:ℤ:=count f.k 3
 let E:ℤ:=VF f
 let F:ℤ:=(uhD f).card
 let Ts:ℤ:=(uh6 f).card
 let MW:ℤ:=den.natDegree
 let Aty:=t+4*n₀+2*LG-2*Lc-235680
 (BMN:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999) ->
 (RU:16*Lc+E+2097176<=8*t+12*n₀+7*LG) ->
 (O0:4*E+31*Lc+4194354<=17*t+26*n₀+16*LG+MW) ->
 (ON:2*E<=t+MW) ->
 (DZi:F<=LG+E) ->
 (DDz:Ts<=LG) ->
 (Mo:MW<=t) ->
 (LI:F<45000) ->
 (legacy:SK.RA ulU 3997610 t n₀ LG Lc MW E F Ts) ->
 (AcM:FkD t n₀ LG Lc MW E F Ts) ->
 (BpD:30000<Aty) ->
 AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=by
 intro t n₀ LG Lc E F Ts MW Aty BMN RU O0 ON DZi DDz Mo LI legacy AcM BpD
 have Sf:0<=n₀:=Int.natCast_nonneg _
 have TI:0<=LG:=Int.natCast_nonneg _
 have hn3:0<=Lc:=Int.natCast_nonneg _
 have hE:0<=E:=Int.natCast_nonneg _
 have hf:0<=F:=Int.natCast_nonneg _
 have hr:0<=Ts:=Int.natCast_nonneg _
 have Bmi:0<=MW:=Int.natCast_nonneg _
 have BDv:Ts<=F:=Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)
 have BzL:F<=45000:=le_of_lt LI
 have ht0:0<=t:=by clear * - ACs;dsimp only[t];omega
 have CI7:t<=428676:=by clear * - ALl;dsimp only[t];omega
 have h01:t+2*(n₀+LG)<=531402:=by clear * - ACs Sk;dsimp only[t,n₀,LG];omega
 have Q9:1000*t+1278*(2*n₀+LG)<=317876000+1210*Lc:=by clear * - ACs DAY;dsimp only[t,n₀,LG,Lc];omega
 have Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc:=by clear * - ACs C6K;dsimp only[t,n₀,LG,Lc];omega
 have hD:1000*t+1360*(n₀+LG)<=334947000+1053*Lc:=by clear * - ACs deriv;dsimp only[t,n₀,LG,Lc];omega
 have BzH:E+3*Lc<=289413:=by
  have eq:(three f).card=count f.k 3:=rfl
  clear * - eq BSf
  dsimp only[E,Lc]
  omega
 by_cases direct:4011333*262144+10000000+1003588*MW+3936928*Lc+283376*E<=
     4000000*t+6291243*n₀+3002490*LG+113582*F+449342*Ts
 .have X7:4011333*262144+10000000+1003588*MW<=4000000*t+6291243*n₀+3002490*LG-
       3936928*Lc+113582*F+449342*Ts-283376*E:=by linarith only[direct]
  have pass:uADf.Aek f den.natDegree false:=
   uADf.uxc (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    ht0 CI7 Sf TI hn3 hE Bmi h01 (OD BzH hn3)
    Mo hf hr BDv Dbv BzH X7
  exact uADf.uzB hq f ACs ALl height den red Kw BSf ones
   S P Az native O1 (uADf.uzX hq f ACs height Kw den red pass)
 have BNW:4000000*t+6291243*n₀+3002490*LG+113582*F+449342*Ts<=
     3936928*Lc+283376*E+1003588*MW+1051556877951:=OC direct
 have GWU:3936928*Lc+283376*E+1003588*MW+1047959475840<=
     4000000*t+6291243*n₀+3002490*LG+56791*F+224671*Ts:=by
  simp only[SK.RA,ulU] at legacy
  linarith only[legacy]
 have realGap (z:Fld) (hz:z∈S):VJ f.WF f.k (Az z)<=Aty:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.ACO<=(Az z).card:=(by decide:ueX.ACO<=ubx.A).trans (d.ARs ▸ d.D.A5a)
  have split (i:I):
     2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
       (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
   have hi:=Kw i
   interval_cases f.k i<;>decide
  have ACC:=uADf.upI d
  have one (k:ℕ):((Az z).filter (fun i=>f.k i=k)).card<=count f.k k:=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have AYb:(Az z).filter (fun i=>f.k i=3)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   exact ⟨And.right,fun hi=>⟨ACC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
  have charge:=uld.uz9 d Kw
  rw[charge]
  simp_rw[split]
  rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
   AYb,show (three f).card=count f.k 3 from rfl]
  have FKi:(1476660:ℤ)<=(Az z).card:=by exact_mod_cast many
  have h0:(((Az z).filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
  have h1:(((Az z).filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
  dsimp [Aty,t,n₀,LG,Lc]
  linarith only[FKi,h0,h1]
 have markedGap (z:Fld) (hz:z∈S):
   VJ f.WF f.k (Az z)+2*((uhD f).card:ℤ)-2*((Az z ∩ uhD f).card:ℤ)<=Aty+2*E:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.ACO<=(Az z).card:=(by decide:ueX.ACO<=ubx.A).trans (d.ARs ▸ d.D.A5a)
  exact LEj d Kw many
 have creditAt {width depth limit C09:ℤ} (hd:0<=depth) (hw:depth<=width)
     (hg:Aty<=limit) (he:E<=C09) (z:Fld) (hz:z∈S):
     width*VJ f.WF f.k (Az z)+2*depth*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=
       (width-depth)*limit+depth*(limit+2*C09):=by
  have ag:=(realGap z hz).trans hg
  have jg:=markedGap z hz
  have joined:VJ f.WF f.k (Az z)+2*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=limit+2*C09:=by
   linarith only[jg,hg,he]
  exact LD8 ag joined hd hw
 by_cases cell0:Aty<=50000/\ E<=8000
 .have pass:uADfEarlydirectrefund076.Aek f den.natDegree false:=by
   cases AcM with
   | one RA flat L5 L6=>
    have BNX:3936928*Lc+279000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DPO] at RA
     linarith only[RA]
    have BQp:3936928*Lc+271000*E+979588*MW+1053202355840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,Cwo] at flat
     linarith only[flat]
    exact uADfEarlydirectrefund076.Dyx (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BMN (by clear * - cell0 BpD;dsimp only [Aty] at *;omega) (by clear * - cell0 BpD;dsimp only [Aty] at *;omega) Sf TI hf hr (OD cell0 LI) BNW BNX BQp DDz (by simp only[ABs,Cp3] at L5; linarith only[L5]) (by simp only[ABs,Cp4] at L6; linarith only[L6])
   | twoZero RA _ bz0 K6 K7 L7 L8 L9=>
    have BNX:3936928*Lc+283376*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,C55] at RA
     linarith only[RA]
    exact uADfEarlydirectrefund076.IaF (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BMN (by clear * - cell0 BpD;dsimp only [Aty] at *;omega) (by clear * - cell0 BpD;dsimp only [Aty] at *;omega) Sf TI hn3 hf hr Bmi (OD cell0 LI) BNW BNX DDz (by simp only[ABs,CiT] at bz0; linarith only[bz0]) (by simp only[ABs,CiU] at K6; linarith only[K6]) (by simp only[ABs,CiV] at K7; linarith only[K7]) (by simp only[ABs,Cpw] at L7; linarith only[L7]) (by simp only[ABs,Cpx] at L8; linarith only[L8]) (by simp only[ABs,Cpy] at L9; linarith only[L9])
   | twoFirst RA K3 _ _ K5 K9 Kj=>
    have BNX:3936928*Lc+274000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,CWT] at RA
     linarith only[RA]
    have BQp:3936928*Lc+344000*E+913588*MW+1049008051840<=4000250*t+6291493*n₀+2984740*LG+76791*F+244671*Ts:=by
     simp only[ABs,DO1] at K3
     linarith only[K3]
    exact uADfEarlydirectrefund076.IaE (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BMN (by clear * - cell0 BpD;dsimp only [Aty] at *;omega) (by clear * - cell0 BpD;dsimp only [Aty] at *;omega) Sf TI hn3 hf hr (OD cell0 LI) BNW BNX BQp DDz (by simp only[ABs,Cis] at K5; linarith only[K5]) (by simp only[ABs,Cp9] at K9; linarith only[K9]) (by simp only[ABs,CqA] at Kj; linarith only[Kj])
   | twoDeep RA K3 _ _ bd0 K4 K8=>
    have BNX:3936928*Lc+283376*E+1003588*MW+1048483763840<=4000125*t+6226368*n₀+3014615*LG+56791*F+224671*Ts:=by
     simp only[ABs,CiF] at RA
     linarith only[RA]
    have BQp:3936928*Lc+348376*E+933588*MW+1048483763840<=4000125*t+6226368*n₀+2964615*LG+76791*F+244671*Ts:=by
     simp only[ABs,DY4] at K3
     linarith only[K3]
    exact uADfEarlydirectrefund076.IZe (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BMN DZi (by clear * - cell0 BpD;dsimp only [Aty] at *;omega) (by clear * - cell0 BpD;dsimp only [Aty] at *;omega) Sf TI hn3 hf hr (OD cell0 LI) BNX BQp DDz (by simp only[ABs,CiR] at bd0; linarith only[bd0]) (by simp only[ABs,CiS] at K4; linarith only[K4]) (by simp only[ABs,Cpv] at K8; linarith only[K8])
  have AFp (z:Fld) (hz:z∈S):(3172:ℤ)*VJ f.WF f.k (Az z)+2*130*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=160680000:=
   creditAt (width:=3172) (depth:=130) (limit:=50000) (C09:=8000) (by decide) (by decide) (OC cell0) (OC cell0) z hz
  exact uADfEarlydirectrefund076.uzB hq f ACs ALl height den red Kw BSf ones
   S P Az native AFp (uADfEarlydirectrefund076.uzX hq f ACs height Kw den red pass)
 by_cases cell1:Aty<=82994/\ 45000<=E
 .have pass:uADfEarlydirectrefund376.Aek f den.natDegree false:=by
   cases AcM with
   | one RA flat L5 L6=>
    have BNX:3936928*Lc+279000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DPO] at RA
     linarith only[RA]
    have BQp:3936928*Lc+271000*E+979588*MW+1053202355840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,Cwo] at flat
     linarith only[flat]
    exact uADfEarlydirectrefund376.Dyx (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     (by linarith only[hn3])
     BMN ON RU Sf TI hf hr (OD cell1 LI) BNW BNX BQp DDz (by simp only[ABs,Cp3] at L5;linarith only[L5]) (by simp only[ABs,Cp4] at L6;linarith only[L6])
   | twoZero RA _ bz0 K6 K7 L7 L8 L9=>
    have BNX:3936928*Lc+283376*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,C55] at RA
     linarith only[RA]
    exact uADfEarlydirectrefund376.IaF (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BDv BMN RU (by clear * - cell1 BpD;dsimp only [Aty] at *;omega) Sf TI hn3 hf (OD cell1 LI) BNW BNX DDz (by simp only[ABs,CiT] at bz0; linarith only[bz0]) (by simp only[ABs,CiU] at K6; linarith only[K6]) (by simp only[ABs,CiV] at K7; linarith only[K7]) (by simp only[ABs,Cpw] at L7; linarith only[L7]) (by simp only[ABs,Cpx] at L8; linarith only[L8]) (by simp only[ABs,Cpy] at L9; linarith only[L9])
   | twoFirst RA K3 _ _ K5 K9 Kj=>
    have BNX:3936928*Lc+274000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,CWT] at RA
     linarith only[RA]
    have BQp:3936928*Lc+344000*E+913588*MW+1049008051840<=4000250*t+6291493*n₀+2984740*LG+76791*F+244671*Ts:=by
     simp only[ABs,DO1] at K3
     linarith only[K3]
    exact uADfEarlydirectrefund376.IaE (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BDv BMN RU Sf TI hn3 (OD cell1 LI) BNW BNX BQp DDz (by simp only[ABs,Cis] at K5;linarith only[K5]) (by simp only[ABs,Cp9] at K9;linarith only[K9]) (by simp only[ABs,CqA] at Kj;linarith only[Kj])
   | twoDeep RA K3 _ _ bd0 K4 K8=>
    have BNX:3936928*Lc+283376*E+1003588*MW+1048483763840<=4000125*t+6226368*n₀+3014615*LG+56791*F+224671*Ts:=by
     simp only[ABs,CiF] at RA
     linarith only[RA]
    have BQp:3936928*Lc+348376*E+933588*MW+1048483763840<=4000125*t+6226368*n₀+2964615*LG+76791*F+244671*Ts:=by
     simp only[ABs,DY4] at K3
     linarith only[K3]
    exact uADfEarlydirectrefund376.IZe (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     (by linarith only[hr])
     BMN RU Sf TI hn3 hf (OD cell1 LI) BNW BNX BQp DDz (by simp only[ABs,CiR] at bd0;linarith only[bd0]) (by simp only[ABs,CiS] at K4;linarith only[K4]) (by simp only[ABs,Cpv] at K8;linarith only[K8])
  have AFp (z:Fld) (hz:z∈S):(3104:ℤ)*VJ f.WF f.k (Az z)+2*83*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=265083376:=
   by have ag:=(realGap z hz).trans (show Aty<=82994 by clear * - cell1;omega)
      have hm:((uhD f).card:ℤ)-(Az z∩uhD f).card<=45000:=
       (sub_le_self _ (Int.natCast_nonneg _)).trans BzL
      linarith only[ag,hm]
  exact uADfEarlydirectrefund376.uzB hq f ACs ALl height den red Kw BSf ones
   S P Az native AFp (uADfEarlydirectrefund376.uzX hq f ACs height Kw den red pass)
 by_cases cell2:Aty<=50000/\ 8000<=E/\ E<=45000
 .have pass:uADfEarlynewdirectrefund076.Aek f den.natDegree false:=by
   cases AcM with
   | one RA flat L5 L6=>
    have BNX:3936928*Lc+279000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DPO] at RA
     linarith only[RA]
    have BQp:3936928*Lc+271000*E+979588*MW+1053202355840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,Cwo] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund076.Dyx (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BMN RU (by clear * - cell2 BpD;dsimp only [Aty] at *;omega) (by clear * - cell2 BpD;dsimp only [Aty] at *;omega) Sf TI hf hr (OD cell2 LI) BNW BNX BQp DDz (by simp only[ABs,Cp3] at L5; linarith only[L5]) (by simp only[ABs,Cp4] at L6; linarith only[L6])
   | twoZero RA flat bz0 K6 K7 L7 L8 L9=>
    have BNX:3936928*Lc+283376*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,C55] at RA
     linarith only[RA]
    have BQp:3936928*Lc+280376*E+989188*MW+1050266343040<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDu] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund076.FDB (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BDv BMN RU (by clear * - cell2 BpD;dsimp only [Aty] at *;omega) (by clear * - cell2 BpD;dsimp only [Aty] at *;omega) Sf TI hn3 (OD cell2 LI) BNW BNX BQp DDz (by simp only[ABs,CiT] at bz0; linarith only[bz0]) (by simp only[ABs,CiU] at K6; linarith only[K6]) (by simp only[ABs,CiV] at K7; linarith only[K7]) (by simp only[ABs,Cpw] at L7; linarith only[L7]) (by simp only[ABs,Cpx] at L8; linarith only[L8]) (by simp only[ABs,Cpy] at L9; linarith only[L9])
   | twoFirst RA K3 flat den K5 K9 Kj=>
    have CMF:3936928*Lc+271000*E+979588*MW+1051105203840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDv] at flat
     linarith only[flat]
    have CL8:3856928*Lc+194000*E+1083588*MW+1049008051840<=4000250*t+6371493*n₀+3094740*LG+56791*F+224671*Ts:=by
     simp only[ABs,C5w] at den
     linarith only[den]
    exact uADfEarlynewdirectrefund076.FDQ (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BDv RU (by clear * - cell2 BpD;dsimp only [Aty] at *;omega) Sf hn3 hf hr (OD cell2 LI) BNW CMF CL8 (by simp only[ABs,Cis] at K5; linarith only[K5]) (by simp only[ABs,Cp9] at K9; linarith only[K9]) (by simp only[ABs,CqA] at Kj; linarith only[Kj])
   | twoDeep RA K3 AD1 Yw bd0 K4 K8=>
    have CMF:3936928*Lc+383376*E+954588*MW+1048483763840<=4000125*t+6226368*n₀+2925615*LG+76791*F+244671*Ts:=by
     simp only[ABs,DDs] at AD1
     linarith only[AD1]
    have CL8:3936928*Lc+158376*E+1173588*MW+1048483763840<=4000125*t+6226368*n₀+3144615*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDt] at Yw
     linarith only[Yw]
    exact uADfEarlynewdirectrefund076.FDP (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BDv RU Sf hn3 hf hr (OD cell2 LI) BNW CMF CL8 (by simp only[ABs,CiR] at bd0;linarith only[bd0]) (by simp only[ABs,CiS] at K4;linarith only[K4]) (by simp only[ABs,Cpv] at K8;linarith only[K8])
  have AFp (z:Fld) (hz:z∈S):(3044:ℤ)*VJ f.WF f.k (Az z)+2*79*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=159310000:=
   creditAt (width:=3044) (depth:=79) (limit:=50000) (C09:=45000) (by decide) (by decide) (OC cell2) (OC cell2) z hz
  exact uADfEarlynewdirectrefund076.uzB hq f ACs ALl height den red Kw BSf ones
   S P Az native AFp (uADfEarlynewdirectrefund076.uzX hq f ACs height Kw den red pass)
 by_cases cell3:50000<=Aty/\ Aty<=65000/\ E<=45000
 .have pass:uADfEarlynewdirectrefund176.Aek f den.natDegree false:=by
   cases AcM with
   | one RA flat L5 L6=>
    have BQp:3936928*Lc+271000*E+979588*MW+1053202355840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,Cwo] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund176.Dyx (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     (by clear * - cell3 BpD BzH hn3;dsimp only [Aty] at *;omega)
     BMN (by clear * - cell3 BpD;dsimp only [Aty] at *;omega) Sf TI hf hr (OD cell3 LI) BNW BQp DDz (by simp only[ABs,Cp3] at L5; linarith only[L5]) (by simp only[ABs,Cp4] at L6; linarith only[L6])
   | twoZero RA flat bz0 K6 K7 L7 L8 L9=>
    have BNX:3936928*Lc+283376*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,C55] at RA
     linarith only[RA]
    have BQp:3936928*Lc+280376*E+989188*MW+1050266343040<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDu] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund176.FDB (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BMN (by clear * - cell3 BpD;dsimp only [Aty] at *;omega) (by clear * - cell3 BpD;dsimp only [Aty] at *;omega) Sf TI hn3 hf hr (OD cell3 LI) BNW BNX BQp DDz (by simp only[ABs,CiT] at bz0; linarith only[bz0]) (by simp only[ABs,CiU] at K6; linarith only[K6]) (by simp only[ABs,CiV] at K7; linarith only[K7]) (by simp only[ABs,Cpw] at L7; linarith only[L7]) (by simp only[ABs,Cpx] at L8; linarith only[L8]) (by simp only[ABs,Cpy] at L9; linarith only[L9])
   | twoFirst RA K3 flat den K5 K9 Kj=>
    have CMF:3936928*Lc+271000*E+979588*MW+1051105203840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDv] at flat
     linarith only[flat]
    have CL8:3856928*Lc+194000*E+1083588*MW+1049008051840<=4000250*t+6371493*n₀+3094740*LG+56791*F+224671*Ts:=by
     simp only[ABs,C5w] at den
     linarith only[den]
    exact uADfEarlynewdirectrefund176.FDQ (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BMN RU (by clear * - cell3 BpD;dsimp only [Aty] at *;omega) Sf hn3 hf hr (OD cell3 LI) BNW CMF CL8 (by simp only[ABs,Cis] at K5; linarith only[K5]) (by simp only[ABs,Cp9] at K9; linarith only[K9]) (by simp only[ABs,CqA] at Kj; linarith only[Kj])
   | twoDeep RA K3 AD1 Yw bd0 K4 K8=>
    have CMF:3936928*Lc+383376*E+954588*MW+1048483763840<=4000125*t+6226368*n₀+2925615*LG+76791*F+244671*Ts:=by
     simp only[ABs,DDs] at AD1
     linarith only[AD1]
    have CL8:3936928*Lc+158376*E+1173588*MW+1048483763840<=4000125*t+6226368*n₀+3144615*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDt] at Yw
     linarith only[Yw]
    exact uADfEarlynewdirectrefund176.FDP (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     (by linarith only[DZi])
     RU (by clear * - cell3 BpD;dsimp only [Aty] at *;omega) Sf hn3 hE hf hr BNW CMF CL8 (by simp only[ABs,CiR] at bd0; linarith only[bd0]) (by simp only[ABs,CiS] at K4; linarith only[K4]) (by simp only[ABs,Cpv] at K8; linarith only[K8])
  have AFp (z:Fld) (hz:z∈S):(2934:ℤ)*VJ f.WF f.k (Az z)+2*134*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=202770000:=
   creditAt (width:=2934) (depth:=134) (limit:=65000) (C09:=45000) (by decide) (by decide) (OC cell3) (OC cell3) z hz
  exact uADfEarlynewdirectrefund176.uzB hq f ACs ALl height den red Kw BSf ones
   S P Az native AFp (uADfEarlynewdirectrefund176.uzX hq f ACs height Kw den red pass)
 by_cases cell4:65000<=Aty/\ Aty<=82994/\ E<=45000
 .have pass:uADfEarlynewdirectrefund276.Aek f den.natDegree false:=by
   cases AcM with
   | one RA flat L5 L6=>
    have BQp:3936928*Lc+271000*E+979588*MW+1053202355840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,Cwo] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund276.Dyx (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BMN (by clear * - cell4 BpD;dsimp only [Aty] at *;omega) Sf hn3 hE hf hr BNW BQp (by simp only[ABs,Cp3] at L5; linarith only[L5]) (by simp only[ABs,Cp4] at L6; linarith only[L6])
   | twoZero RA flat bz0 K6 K7 L7 L8 L9=>
    have BNX:3936928*Lc+283376*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,C55] at RA
     linarith only[RA]
    have BQp:3936928*Lc+280376*E+989188*MW+1050266343040<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDu] at flat
     linarith only[flat]
    exact uADfEarlynewdirectrefund276.FDB (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BDv BMN (by clear * - cell4 BpD;dsimp only [Aty] at *;omega) Sf hn3 hE hf (OD cell4 LI) BNW BNX BQp (by simp only[ABs,CiT] at bz0; linarith only[bz0]) (by simp only[ABs,CiU] at K6; linarith only[K6]) (by simp only[ABs,CiV] at K7; linarith only[K7]) (by simp only[ABs,Cpw] at L7; linarith only[L7]) (by simp only[ABs,Cpx] at L8; linarith only[L8]) (by simp only[ABs,Cpy] at L9; linarith only[L9])
   | twoFirst RA K3 flat den K5 K9 Kj=>
    have CMF:3936928*Lc+271000*E+979588*MW+1051105203840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDv] at flat
     linarith only[flat]
    have CL8:3856928*Lc+194000*E+1083588*MW+1049008051840<=4000250*t+6371493*n₀+3094740*LG+56791*F+224671*Ts:=by
     simp only[ABs,C5w] at den
     linarith only[den]
    exact uADfEarlynewdirectrefund276.FDQ (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BDv BMN (by clear * - cell4 BpD;dsimp only [Aty] at *;omega) Sf hn3 hf hr (OD cell4 LI) BNW CMF CL8 (by simp only[ABs,Cis] at K5; linarith only[K5]) (by simp only[ABs,Cp9] at K9; linarith only[K9]) (by simp only[ABs,CqA] at Kj; linarith only[Kj])
   | twoDeep RA K3 AD1 Yw bd0 K4 K8=>
    have CMF:3936928*Lc+383376*E+954588*MW+1048483763840<=4000125*t+6226368*n₀+2925615*LG+76791*F+244671*Ts:=by
     simp only[ABs,DDs] at AD1
     linarith only[AD1]
    have CL8:3936928*Lc+158376*E+1173588*MW+1048483763840<=4000125*t+6226368*n₀+3144615*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDt] at Yw
     linarith only[Yw]
    exact uADfEarlynewdirectrefund276.FDP (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BDv (by clear * - cell4 BpD;dsimp only [Aty] at *;omega) Sf hn3 hE hf hr BNW CMF CL8 (by simp only[ABs,CiR] at bd0; linarith only[bd0]) (by simp only[ABs,CiS] at K4; linarith only[K4]) (by simp only[ABs,Cpv] at K8; linarith only[K8])
  have AFp (z:Fld) (hz:z∈S):(2646:ℤ)*VJ f.WF f.k (Az z)+2*119*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=230312124:=
   creditAt (width:=2646) (depth:=119) (limit:=82994) (C09:=45000) (by decide) (by decide) (OC cell4) (OC cell4) z hz
  exact uADfEarlynewdirectrefund276.uzB hq f ACs ALl height den red Kw BSf ones
   S P Az native AFp (uADfEarlynewdirectrefund276.uzX hq f ACs height Kw den red pass)
 by_cases cell6:82994<=Aty
 .have pass:uADfEarlynewdirecthigh476.Aek f den.natDegree false:=by
   cases AcM with
   | one RA flat L5 L6=>
    have BQp:3936928*Lc+271000*E+979588*MW+1053202355840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,Cwo] at flat
     linarith only[flat]
    exact uADfEarlynewdirecthigh476.Dyx (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BMN (by clear * - cell6 BpD;dsimp only [Aty] at *;omega) Sf hn3 hE hf hr BNW BQp (by simp only[ABs,Cp3] at L5; linarith only[L5]) (by simp only[ABs,Cp4] at L6; linarith only[L6])
   | twoZero RA flat bz0 K6 K7 L7 L8 L9=>
    have BQp:3936928*Lc+280376*E+989188*MW+1050266343040<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDu] at flat
     linarith only[flat]
    exact uADfEarlynewdirecthigh476.FDB (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     BMN (by clear * - cell6 BpD;dsimp only [Aty] at *;omega) Sf hn3 hE hf hr BNW BQp (by simp only[ABs,Cpw] at L7; linarith only[L7]) (by simp only[ABs,Cpx] at L8; linarith only[L8]) (by simp only[ABs,Cpy] at L9; linarith only[L9])
   | twoFirst RA K3 flat den K5 K9 Kj=>
    have BQp:3936928*Lc+344000*E+913588*MW+1049008051840<=4000250*t+6291493*n₀+2984740*LG+76791*F+244671*Ts:=by
     simp only[ABs,DO1] at K3
     linarith only[K3]
    have CMF:3936928*Lc+271000*E+979588*MW+1051105203840<=4000250*t+6291493*n₀+3014740*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDv] at flat
     linarith only[flat]
    have CL8:3856928*Lc+194000*E+1083588*MW+1049008051840<=4000250*t+6371493*n₀+3094740*LG+56791*F+224671*Ts:=by
     simp only[ABs,C5w] at den
     linarith only[den]
    exact uADfEarlynewdirecthigh476.FDQ (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     (by linarith only[TI])
     BDv BMN (by clear * - cell6 BpD;dsimp only [Aty] at *;omega) Sf hn3 hf hr BNW BQp CMF CL8 (by simp only[ABs,Cp9] at K9; linarith only[K9]) (by simp only[ABs,CqA] at Kj; linarith only[Kj])
   | twoDeep RA K3 AD1 Yw bd0 K4 K8=>
    have CMF:3936928*Lc+383376*E+954588*MW+1048483763840<=4000125*t+6226368*n₀+2925615*LG+76791*F+244671*Ts:=by
     simp only[ABs,DDs] at AD1
     linarith only[AD1]
    have CL8:3936928*Lc+158376*E+1173588*MW+1048483763840<=4000125*t+6226368*n₀+3144615*LG+56791*F+224671*Ts:=by
     simp only[ABs,DDt] at Yw
     linarith only[Yw]
    exact uADfEarlynewdirecthigh476.FDP (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
     (by clear * - cell6 BpD;dsimp only [Aty] at *;omega) Sf hn3 hE hf hr BNW CMF CL8 (by simp only[ABs,Cpv] at K8; linarith only[K8])
  exact uADfEarlynewdirecthigh476.uzB hq f ACs ALl height den red Kw BSf ones
   S P Az native O1 (uADfEarlynewdirecthigh476.uzX hq f ACs height Kw den red pass)
 exfalso
 clear * - BpD cell0 cell1 cell2 cell3 cell4 cell6
 omega
end ProximityPrize.SubmissionBinaryLower.ufn
end
section ProofsBetaClose62
section UnitBetaResult60
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open Polynomial ubl ubY ubY.Mt u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes ubQ.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] LY
variable {D:Mt} {S:Ra D} {p q r:Fld[X]}
variable {data:A0x S p q r} {g:Fld}
section
open ucb ucg udD udj ucZ ucV ucK ucu
local notation "K" => BinaryIRSProfile.Field
inductive FkU (order:ℕ) (W n0 n1 v den E i m:ℤ):Prop
 | one (ord:order=0) (RA:ABs DPO 4001610 1000 W n0 n1 v den E i m) (LL:ABs Cwo 4017610 1000 W n0 n1 v den E i m) (Lq:ABs DnV 4199995 0 W n0 n1 v den E i m) (Ls:ABs DnW 4200000 0 W n0 n1 v den E i m) (L5:ABs Cp3 4200000 0 W n0 n1 v den E i m) (L6:ABs Cp4 4199995 0 W n0 n1 v den E i m)
 | twoZero (ord:order=1) (RA:ABs C55 4001610 1000 W n0 n1 v den E i m) (flat:ABs DDu 4006410 1000 W n0 n1 v den E i m) (bz0:ABs CiT 4199997 0 W n0 n1 v den E i m) (K6:ABs CiU 4199997 0 W n0 n1 v den E i m) (K7:ABs CiV 4200000 0 W n0 n1 v den E i m) (L7:ABs Cpw 4199999 0 W n0 n1 v den E i m) (L8:ABs Cpx 4200001 0 W n0 n1 v den E i m) (L9:ABs Cpy 4199997 0 W n0 n1 v den E i m)
 | twoFirst (ord:order=1) (RA:ABs CWT 4001610 1000 W n0 n1 v den E i m) (K3:ABs DO1 4001610 1000 W n0 n1 v den E i m) (flat:ABs DDv 4009610 1000 W n0 n1 v den E i m) (LP:ABs C5w 4001610 1000 W n0 n1 v den E i m) (K5:ABs Cis 4200003 0 W n0 n1 v den E i m) (Lo:ABs Dnr 4199997 0 W n0 n1 v den E i m) (K9:ABs Cp9 4199996 0 W n0 n1 v den E i m) (Kj:ABs CqA 4199998 0 W n0 n1 v den E i m)
 | twoDeep (ord:order=1) (RA:ABs CiF 3999610 500 W n0 n1 v den E i m) (K3:ABs DY4 3999610 500 W n0 n1 v den E i m) (AD1:ABs DDs 3999610 500 W n0 n1 v den E i m) (Yw:ABs DDt 3999610 500 W n0 n1 v den E i m) (bd0:ABs CiR 3999979 0 W n0 n1 v den E i m) (K4:ABs CiS 3999980 0 W n0 n1 v den E i m) (fd0:ABs Dmx 3999991 0 W n0 n1 v den E i m) (Lg:ABs Dmy 3999991 0 W n0 n1 v den E i m) (K8:ABs Cpv 3999978 0 W n0 n1 v den E i m)
theorem OTV (F:BJm data) (G:CCg D p q r) {J A97:Finset I}
 (M:EZJ F J A97) (p0:S.P0=0) (m21:S.M21≠0) (AWy:F.j<=1):
 FkU F.j (Bub D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree (ujU D).card J.card A97.card:=by
 obtain ⟨g,c,_⟩:=data.FEN
 obtain ⟨T⟩:=BEy (alpha data) (H9M data g)
 obtain ⟨A,R,H,Ws,AOG,U,C,B,bnd,uc,_,AcM⟩:=LEq F T c G M p0 m21
 have OA:level F T=5:=by simp only[level,ite_eq_right (by omega:¬2<=F.j)]
 by_cases one:F.j=0
 .have ord:(F.order:ℤ)=1:=by rw[BJm.order,one];rfl
  apply FkU.one one
  .apply OOP bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact O5M trivial s dv OJ.1 info
  .apply OJL bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OZn trivial s dv OJ.1 info
  .apply OsP bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OsN trivial s dv OJ.1 info
  .apply OsQ bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OsO trivial s dv OJ.1 info
  .apply Oru bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact Ors trivial s dv OJ.1 info
  .apply Orv bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact Ort trivial s dv OJ.1 info
 have two:F.j=1:=by omega
 have ord:(F.order:ℤ)=2:=by rw[BJm.order,two];rfl
 rcases (show T.j=0\/T.j=1\/2<=T.j by omega) with z|o|ZU
 .apply FkU.twoZero two
  .apply OON bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact O5L z s dv OJ.1 info
  .apply OJh bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OgJ z s dv OJ.1 info
  .apply Olf bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OlV z s dv OJ.1 info
  .apply Olg bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OlW z s dv OJ.1 info
  .apply Olh bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OlX z s dv OJ.1 info
  .apply Olx bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact Olt z s dv OJ.1 info
  .apply Oly bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact Olu z s dv OJ.1 info
  .apply Olz bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact Olv z s dv OJ.1 info
 .apply FkU.twoFirst two
  .apply OOQ bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact GZW o s dv OJ.1 info
  .apply OJM bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OZo o s dv OJ.1 info
  .apply OJj bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OgL o s dv OJ.1 info
  .apply OKK bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact Oke o s dv OJ.1 info
  .apply OyL bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OyK o s dv OJ.1 info
  .apply O0o bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact O0n o s dv OJ.1 info
  .apply OyO bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OyM o s dv OJ.1 info
  .apply OyP bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OyN o s dv OJ.1 info
 .apply FkU.twoDeep two
  .apply OOO bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact FIP ZU s dv OJ.1 info
  .apply OJK bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OZm ZU s dv OJ.1 info
  .apply OJJ bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OZl ZU s dv OJ.1 info
  .apply OJi bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OgK ZU s dv OJ.1 info
  .apply OlY bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OlP ZU s dv OJ.1 info
  .apply OlZ bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OlQ ZU s dv OJ.1 info
  .apply OnG bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OnE ZU s dv OJ.1 info
  .apply OnH bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact OnF ZU s dv OJ.1 info
  .apply Olw bnd uc
   apply AcM
   intro k a H ρ τ y t φ i m s dv OJ info _
   rw[ord] at dv ⊢
   rw[OA] at s
   exact Ols ZU s dv OJ.1 info
theorem SYY (F:BJm data) (AVn:Lab data g)
 (c:g^4=LY.coeff 1) (G:CCg D p q r) {J A97:Finset I}
 (M:EZJ F J A97) (p0:S.P0=0) (m21:S.M21≠0) (Bst:F.j=5) (three:level F AVn=3):
 SK.RA uka 4115628 (Bub D) D.n0 D.n1 D.n3
   (Px (D.gj 2)).natDegree (ujU D).card J.card A97.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=FW8 data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.FkQ
  exact OC this
 have bnd:Bounds (Bub D) (D.gj 2).natDegree (Mb data.R)
  (∑ x∈s,Ccb D x) (∑ x∈s,BFw data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,max 0 (AlO data x-(F.order:ℤ))) (∑ x∈s,Ba7 F AVn x):=
  ⟨IEY data G M.Kw,(IEP data G p0 m21).1,hsy,he,Mwo F,
   Int.natCast_nonneg _,HZr F AVn c G.Brd,IEO data G⟩
 have MZ:(F.order:ℤ)=32:=by rw[BJm.order,Bst];rfl
 let b:=EI6
 let w:=uka
 let cost (x:L):ℤ:=b.eval (8*Ayt D x+20*BfX data x-8*AlO data x)
   (Ccb D x) (Ayt D x) (BFw data x) (AlO data x)
   (max 0 (AlO data x-(F.order:ℤ))) (Ba7 F AVn x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have FDw:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have FFj:nodes ∪ ext=s:=Finset.union_sdiff_of_subset FDw
 have C7Q:Disjoint nodes ext:=Finset.disjoint_sdiff
 have BdI (i:I):
   w.den*(Ayt D (uh4 i)%2)+w.pen (D.k i) (Ayt D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*Ya J i+w.m*Ya A97 i)+1890000*BFw data (uh4 i):=
  O2Y (BTm F AVn c G M i) (M.Kw i) MZ (F.u45 _) three (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=GBZ data i ((M.Kw i).trans (by decide))
     G.middle G.Brd G.C6X G.CRX G.Cin
   rw[GBa,HDL,FW1,HDK D G.middle]
   exact h)
 have hext (x:L) (hx:x∈ext):w.den*(Ayt D x%2)<=cost x:=by
  have COl:Bx0 x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,raw72⟩:=IEb data G.middle G.Brd
   G.C6X G.CRX G.Cin x COl
  have Qw:Bum (Ayt D x) (Ccb D x) (BfX data x) (AlO data x):=by
   rw[HDB D G.middle x COl]
   exact raw72
  exact SUp (AOM F AVn c G x COl) MZ (F.u45 x) three Qw
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>BdI i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*Ya J i+w.m*Ya A97 i))=w.i*J.card+w.m*A97.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,DnA,DnA]
 have O2:(∑ i:I,1890000*BFw data (uh4 i))=
   1890000*∑ i:I,BFw data (uh4 i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(Ayt D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*A97.card)+
     1890000*(∑ i:I,BFw data (uh4 i)):=by
  rw[<-FFj,Finset.sum_union C7Q,Finset.sum_union C7Q,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,O2,GW4,GVU D M.Kw] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,lK.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 have sr:=LD3 F
 rw[show F.order=32 from by unfold BJm.order;rw[Bst];rfl] at sr
 have P5:8*(data.e.natDegree:ℤ)+128<=data.source.natDegree:=by exact_mod_cast sr
 exact Oyk bnd (SNV F Bst) P5 all
end
section
section
def other (D:Mt):Prop:=
 285002*1000000<=1000000*Bub D+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((Px (D.gj 2)).natDegree:ℤ)
private theorem Mx {W n0 n1 v den E i m:ℤ}
 (h:SK.RA EVo 4116302 W n0 n1 v den E i m):
 SK.RA uka 4115628 W n0 n1 v den E i m∨
 SK.RA DEp 4116870 W n0 n1 v den E i m:=by
 simp only [SK.RA,EVo,uka,DEp] at h ⊢
 by_contra! h1
 linarith only [h,h1.1,h1.2]
private theorem Mr (F:BJm data) (h:6<=F.j):(64:ℤ)∣(F.order:ℤ):=by
 have hh:64∣F.order:=by unfold BJm.order;exact pow_dvd_pow 2 h
 exact_mod_cast hh
theorem choose (F:BJm data) (G:CCg D p q r) {J A97:Finset I}
 (M:EZJ F J A97) (p0:S.P0=0) (m21:S.M21≠0) (no:¬other D):
 Lbk (Bub D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree (ujU D).card/\
 ((F.j<=2/\ ((SK.RA ulU 3997610
   (Bub D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree
    (ujU D).card J.card A97.card/\
    (F.j=2 ->LFw (Bub D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree (ujU D).card J.card A97.card)/\
    (F.j<=1 ->FkU F.j (Bub D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree (ujU D).card J.card A97.card)) \/
   C6t
   (Bub D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree
    (ujU D).card J.card A97.card)) \/
 (¬F.j<=2/\ (SK.RA Avx 4096637
   (Bub D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree
    (ujU D).card J.card A97.card \/
   SK.RA uka 4115628
   (Bub D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree
    (ujU D).card J.card A97.card \/
   SK.RA DEp 4116870
   (Bub D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree
    (ujU D).card J.card A97.card))):=by
 obtain ⟨g,c,_⟩:=data.FEN
 obtain ⟨T⟩:=BEy (alpha data) (H9M data g)
 let BXT:ℤ:=(D.gj 2).natDegree
 obtain ⟨R₁,H₁,ARw,BDH,C8A,BBy,A1p,AZK,sourceGap,AA0⟩:=Rh2 F T c G M p0 m21
 have MT:∀ (p:lK) (r:SK),uik p r F.order (level F T)->
    r.total (p.eval (8*BXT+20*R₁-8*(262144+C8A)) H₁ BXT ARw (262144+C8A) BBy A1p) D.n0 D.n1 D.n3
     (Px (D.gj 2)).natDegree (ujU D).card J.card A97.card:=
   fun p r h=>AA0 p r (fun x dv _ _ _=>h x dv)
 refine ⟨OTb AZK (LD0 data G p0 m21) AA0,?_⟩
 by_cases sm:F.j<=1
 .left
  have h:(F.order:ℤ)=1\/(F.order:ℤ)=2:=by
   unfold BJm.order
   interval_cases F.j<;>decide
  refine ⟨by omega,?_⟩
  left
  refine ⟨?_,(fun h=>by omega),OTV F G M p0 m21⟩
  exact SYS AZK (fun p r g=>AA0 p r (fun x dv Qw i _=>g x dv Qw.1 i)) h (by simp only[level,ite_eq_right (by omega:¬2<=F.j)])
 have Kw:level F T<=4:=by rw[level,ite_eq_left (by omega:2<=F.j)];exact T.Kw
 by_cases four:F.j=2
 .left
  have h:(F.order:ℤ)=4:=by rw[BJm.order,four];rfl
  refine ⟨by omega,?_⟩
  have Lw:∀ (p:lK) (r:SK),CPR p r F.order (level F T)->
    r.total (p.eval (8*BXT+20*R₁-8*(262144+C8A)) H₁ BXT ARw (262144+C8A) BBy A1p) D.n0 D.n1 D.n3
     (Px (D.gj 2)).natDegree (ujU D).card J.card A97.card:=
    fun p r h=>AA0 p r (fun x dv _ AWy _=>h x dv (by simpa [level,four] using AWy))
  by_cases active:level F T<=2
  .right
   rcases AZK.alt with h0|h1
   .by_cases ll:level F T=0
    .exact PdK AZK Lw h ll h0
    exact PdL AZK Lw h (by omega) h0
   by_cases ll:level F T=0
   .exact PdG AZK Lw h ll h1
   exact O2q AZK Lw h (by omega) h1
  left
  refine ⟨?_,(fun _=>OVc F T c G M p0 m21 h (by omega)),(fun h=>by omega)⟩
  rcases AZK.alt with h0|h1
  .exact Ctq AZK MT h (by omega) h0
  exact As3 AZK MT h (by omega) h1
 have NL:¬F.j<=2:=by omega
 right
 refine ⟨NL,?_⟩
 obtain ⟨A,R,H,Ws,s,U,XP,B,b,AcM⟩:=DD6 F T c G M p0 m21
 have Mp:(8:ℤ)∣(F.order:ℤ):=by
  have dd:8∣F.order:=by unfold BJm.order;exact pow_dvd_pow 2 (by omega:3<=F.j)
  exact_mod_cast dd
 by_cases z:level F T=0
 .left;exact SYq b AcM Mp z
 by_cases one:level F T=1
 .left;exact SYr b AcM Mp one
 by_cases two:level F T=2
 .left;exact SYs b AcM (if j3:F.j=3 then Or.inl (by rw[BJm.order,j3];rfl) else Or.inr (by have dd:16∣F.order:=(by unfold BJm.order;exact pow_dvd_pow 2 (by omega:4<=F.j));exact_mod_cast dd)) two
 by_cases eight:F.j=3
 .have h:(F.order:ℤ)=8:=by rw[BJm.order,eight];rfl
  left;exact SYd b AcM h (by omega)
 by_cases OA:F.j=4
 .have h:(F.order:ℤ)=16:=by rw[BJm.order,OA];rfl
  left;exact SYb b AcM h (by omega)
 by_cases u:level F T=3
 .by_cases Bst:F.j=5
  .right;left;exact SYY F T c G M p0 m21 Bst u
  right;exact Mx (SYt AZK (fun p r h=>AA0 p r (fun x dv Qw _ _=>h x dv Qw)) (Mr F (by omega)) u)
 have Md:level F T=4:=by omega
 by_cases Bst:F.j=5
 .have h:(F.order:ℤ)=32:=by rw[BJm.order,Bst];rfl
  right;left;exact SYc AZK (fun p r h=>AA0 p r (fun x dv Qw _ _=>h x dv Qw)) h Md
 have Mc:=Mr F (by omega)
 have hp:(0:ℤ)<F.order:=by unfold BJm.order;positivity
 have h5:¬(5:ℤ)∣(F.order:ℤ):=by
  unfold BJm.order
  intro h
  have hn:5∣2^F.j:=Int.ofNat_dvd.mp h
  have KG:=Nat.Prime.dvd_of_dvd_pow (by decide:Nat.Prime 5) hn
  omega
 right
 right
 have lower:(256:ℤ)<=4*(F.order:ℤ):=by
  have hd:64∣F.order:=Int.ofNat_dvd.mp Mc
  have hp':0<F.order:=by exact_mod_cast hp
  obtain ⟨q,hq⟩:=hd
  exact_mod_cast (show 256<=4*F.order by omega)
 exact OJI AZK (by omega)
  (fun p r h=>AA0 p r (fun x dv Qw _ g=>h x dv Qw g)) Mc hp h5 Md
end
end
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaResult60
section UnitBetaClose62
section
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ucV ucZ ucK ubY ubQ
open ucb udR uby
open udD (VJ)
open udj (three)
open ucg (count ueQ)
open ucu (VF)
open BetaKernel.NativeTypes
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem Q1 {Kc Kl:I->Fld} {q:ℕ}
  (f:Model Kc Kl q) (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
  (den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by
 have part:=ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu den red
 have w:=part.2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 omega
private theorem JpG {D:Mt} {p Q r:Fld[X]}
  (G:CCg D p Q r) (T:Finset I) (wf:D.Mg<=5634299+T.card)
  (ht:∀ i∈T,1<=Q.rootMultiplicity (BinaryIRSProfile.domain i))
  (J:Finset I) (sep:Disjoint J T) (b:ℕ)
  (many:∀ i∈J,b<=Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card*b<=1440000:=by
 have Dn1:=uj9 Q ((J∪T).map BinaryIRSProfile.domain)
 rw[Finset.sum_map,Finset.sum_union sep] at Dn1
 have low:=Finset.sum_le_sum (s:=J) (fun i hi=>many i hi)
 have high:=Finset.sum_le_sum (s:=T) (fun i hi=>ht i hi)
 rw[Finset.sum_const,nsmul_eq_mul] at low high
 have points:=le_trans (Nat.add_le_add low high) Dn1
 simp only[Nat.cast_id,mul_one] at points
 have CE8:2*Q.natDegree<=(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw[<-natDegree_pow,G.CRX]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.uh3 2
 have f1:=D.uh3 1
 change (D.gj 2).natDegree<=D.Mg+1-5242875 at f2
 change (D.gj 1).natDegree<=D.Mg+1-3145725 at f1
 omega
private def IC2:vA.SK:=⟨8990289,4494195,4447079,441041,242886,0,719648⟩
private def MP:vA.SK:=⟨6291243,3002490,3936928,1003588,113582,283376,449342⟩
private theorem Q3 {w n₀ LG Lc MW E f r:ℤ}
 (hn:0<=n₀) (hm:0<=LG) (Kw:Lc<=96471) (he:0<=E) (hf:0<=f) (hr:0<=r)
 (RA:vA.SK.RA vA.Avx 4096637 w n₀ LG Lc MW E f r \/
       vA.SK.RA vA.uka 4115628 w n₀ LG Lc MW E f r \/
 vA.SK.RA vA.DEp 4116870 w n₀ LG Lc MW E f r):
 ((MW<=265000∨(n₀+LG<=1000∧95000<=Lc∧MW<=267000))/\ vA.SK.RA vA.Avx 4096637 w n₀ LG Lc MW E f r) \/
 vA.SK.RA vA.uka 4115628 w n₀ LG Lc MW E f r \/
 vA.SK.RA vA.DEp 4116870 w n₀ LG Lc MW E f r:=by
 rcases RA with h|h
 .by_cases small:MW<=265000∨(n₀+LG<=1000∧95000<=Lc∧MW<=267000)
  .exact Or.inl ⟨small,h⟩
  right
  left
  simp only[vA.SK.RA,vA.Avx,vA.uka] at h ⊢
  by_contra! hno
  apply small
  by_cases lo:MW<=265000
  . exact Or.inl lo
  right
  push Not at lo
  exact ⟨by linarith,by linarith,by linarith⟩
 .exact Or.inr h
theorem OH0 {Kc Kl:I->Fld} {q:ℕ} (f:Model Kc Kl q)
  {J A97:Finset I} (sub:J⊆umK f) (P6:A97⊆utI f) (small:(uhD f).card<45000):
  J.card<=(uhD f).card/\ A97.card<=(uh6 f).card:=by
  have eq:(uhD f).card=(umK f).card:=by
    rw[u2x] at small ⊢
    omega
  have JgT:utI f⊆umK f:=fun i hi=>
    Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
  have GZG:(utI f).card<=45000:=(Finset.card_le_card JgT).trans
    (eq ▸ Nat.le_of_lt small)
  have c:=M8y (f:=f)
  rw[min_eq_right GZG] at c
  exact ⟨(Finset.card_le_card sub).trans eq.ge,(Finset.card_le_card P6).trans c⟩
theorem LFQ {Kc Kl:I->Fld} {q:ℕ} {f:Model Kc Kl q}
  {x:Fld} {P:Fld[X]} {Az:Finset I} (d:yK f x P Az):
  (uhD f).card<=count f.k 1+VF f:=by
  have Nz:(oX f).card<=ucu.sK d.D:=by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hk,he,_⟩:=ukj.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      d.orders.symm ▸ hk,(d.CiL i).mpr he⟩
  have Q8:(Ccd f).card<=count f.k 1:=by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp hi).1⟩
  have joined:(umK f).card<=(oX f).card+(Ccd f).card:=
    Finset.card_union_le _ _
  rw[<-ucu.uss d] at Nz
  have sub:=Finset.card_le_card (u2y (f:=f))
  omega
theorem LD5 {Kc Kl:I->Fld} {q:ℕ} (f:Model Kc Kl q):
  (uh6 f).card<=count f.k 1:=by
  apply Finset.card_le_card
  intro i hi
  have ho:i∈Ccd f:=(Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp ho).1⟩
set_option maxHeartbeats 6500000 in
theorem RjJ {Kc Kl:I->Fld} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (ALl:f.WF<=5671550) (height:UT q f.F<=42*q)
  (Kw:∀ i,f.k i<=3)
  (DAY:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317876000+1210*count f.k 3)
  (Sk:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402)
  (C6K:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (BSf:VF f+3*(three f).card<=289413)
  (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<334947001+1053*count f.k 3)
  (h01:count f.k 0+count f.k 1<=262535)
  (FRc:VF f+(three f).card<=289413)
  (hn3:(three f).card<=96471)
  (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  {z:Fld} (d:yK f z (P z) (Az z))
  (s:Ra d.D) (p0:s.P0=0) (m21:s.M21≠0)
  {p Q r:Fld[X]} (data:A0x s p Q r) (G:CCg d.D p Q r)
  (ASX:(Px (d.D.gj 2)).natDegree=den.natDegree) (no:¬vA.other d.D):
  AFe Kc Kl q S P Az
   (5940000000000000000*q-500000000*q-ASq q-ASp q):=by
 have GlT:∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ Kw i
 have sc:=ueQ d Kw
 have hwt:Bub d.D=(f.WF:ℤ)-5242874:=by
  unfold Bub;rw[d.weight]
 have Lx:(d.D.n0:ℤ)=(count f.k 0:ℤ):=by exact_mod_cast sc.1
 have M5:(d.D.n1:ℤ)=(count f.k 1:ℤ):=by exact_mod_cast sc.2.1
 have M8:(d.D.n3:ℤ)=(count f.k 3:ℤ):=by exact_mod_cast sc.2.2.2
 have Bjp:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=Q1 f den red
 have LC:(three f).card=count f.k 3:=rfl
 obtain ⟨F⟩:=SS3 data
 let threshold:=if F.j<=2 then 16 else 32
 let Ciu (U:Finset I):Finset I:=U.filter (fun i=>threshold<=Q.rootMultiplicity (BinaryIRSProfile.domain i))
 let J:=Ciu (umK f)
 let A97:=Ciu (utI f)
 have threeQ (i:I) (hi:i∈three f):1<=Q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have k:d.D.k i=3:=by rw[d.orders];exact (Finset.mem_filter.mp hi).2
  obtain ⟨_,_,_,_,row,high,_,_⟩:=GBZ data i ((GlT i).trans (by decide))
   G.middle G.Brd G.C6X G.CRX G.Cin
  have y:=row.CWO
  have h:=high k
  have w:=row.Bow
  clear * - y h w;split_ifs at y<;>omega
 have w:d.D.Mg<=5634299+(three f).card:=by
  rw[d.weight,LC]
  have u:=hn3;rw[LC] at u;clear * - deriv u;omega
 have budget (U:Finset I) (Pe:U⊆umK f):
   (Ciu U).card<=(if F.j<=2 then 2 else 1)*min 45000 U.card:=by
  have sub:(Ciu U).card<=U.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have sep:Disjoint (Ciu U) (three f):=by
   refine Finset.disjoint_left.mpr ?_
   intro i hi ht
   have k:f.k i=3:=(Finset.mem_filter.mp ht).2
   rcases Finset.mem_union.mp (Pe (Finset.mem_filter.mp hi).1) with a|a
   .exact (by decide:(2:ℕ)≠3) ((ukj.mp a).1.symm.trans k)
   exact (by decide:(1:ℕ)≠3) ((uir.mp a).1.symm.trans k)
  have few:=JpG G (three f) w threeQ (Ciu U) sep threshold (fun i h=>(Finset.mem_filter.mp h).2)
  unfold threshold at few
  clear * - few sub;split_ifs at *<;>omega
 have b1:J.card<=(if F.j<=2 then 2 else 1)*(uhD f).card:=by
  rw[u2x];exact budget _ (Finset.Subset.refl _)
 have b2:A97.card<=(if F.j<=2 then 2 else 1)*(uh6 f).card:=
  (budget (utI f) (fun _ h=>Finset.mem_union_right _ (Finset.mem_filter.mp h).1)).trans
   (Nat.mul_le_mul_left _ M8y)
 have M:vA.EZJ F J A97:=by
  refine ⟨GlT,d.DO4,?_,?_⟩
  .intro i k b t
   refine Finset.mem_filter.mpr ⟨?_,t⟩
   rcases k with ⟨k,a⟩|⟨k,a⟩
   .exact Finset.mem_union_right _ (M1Z d i k G.middle a (OC b))
   .exact Finset.mem_union_left _ (M1a d i k G.middle a b)
  exact fun i k a b t c=>Finset.mem_filter.mpr ⟨O9R d i k G.middle a b c,t⟩
 obtain ⟨RU,raw⟩:=vA.choose F G M p0 m21 no
 have ZJ:(ujU d.D).card=VF f:=by
  rw[urY,ucu.uss d]
  rfl
 rw[hwt,Lx,M5,M8,ASX,ZJ] at raw RU
 rcases raw with ⟨sm,raw⟩ | ⟨sm,raw⟩
 .rcases raw with raw|raw
  .obtain ⟨raw,extraFour,extraEarly⟩:=raw
   have common:vA.SK.RA MP 3997610 ((f.WF:ℤ)-5242874)
     (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (VF f)
     (uhD f).card (uh6 f).card:=by
    clear * - raw b1 b2 sm
    simp only[vA.SK.RA,MP,vA.ulU,ite_eq_left sm] at raw b1 b2 ⊢
    omega
   by_cases hG:((f.WF:ℤ)-5242874)+4*count f.k 0+2*count f.k 1-2*count f.k 3<=265680
   .have BMN:1000000*((f.WF:ℤ)-5242874)+2284487*count f.k 0+1142110*count f.k 1-
       1125920*count f.k 3-108072*den.natDegree<=285001999999:=by
      unfold vA.other at no
      rw[hwt,Lx,M5,M8,ASX] at no
      clear * - no
      omega
    have MN:(uhD f).card<=45000:=by rw[u2x];exact min_le_left _ _
    have hsz:((uhD f).card:ℤ)<=45000:=by exact_mod_cast MN
    have KX:uADfLow76.Aek f den.natDegree false:=by
     have cJ:J.card<=2*(uhD f).card:=by
      simp only[ite_eq_left sm] at b1
      exact b1
     have K2:A97.card<=2*(uh6 f).card:=by
      simp only[ite_eq_left sm] at b2
      exact b2
     by_cases four:F.j=2
     .obtain ⟨exRate,tiltRate,denRate,bf0,bf1,bf2,bf3⟩:=extraFour four
      have hX0:3936928*(count f.k 3:ℤ)+383376*VF f+1003588*den.natDegree+1048566601344<=4000146*((f.WF:ℤ)-5242874)+6231389*count f.k 0+3014636*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.EGD] at exRate
       clear * - exRate cJ K2
       omega
      have hX1:3936928*(count f.k 3:ℤ)+283376*VF f+1003588*den.natDegree+1048566601344<=4002646*((f.WF:ℤ)-5242874)+6253889*count f.k 0+2947136*count f.k 1+273582*(uhD f).card+609342*(uh6 f).card:=by
       simp only[vA.ABs,vA.EGs] at tiltRate
       clear * - tiltRate cJ K2
       omega
      have hX2:3936928*(count f.k 3:ℤ)+383376*VF f+1013588*den.natDegree+1048566601344<=4000146*((f.WF:ℤ)-5242874)+6241389*count f.k 0+3024636*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.EGr] at denRate
       clear * - denRate cJ K2
       omega
      have hB0:6278625*(count f.k 3:ℤ)+38338*VF f+1665095*den.natDegree+1048583902848<=4000000*((f.WF:ℤ)-5242874)+6775088*count f.k 0+3406567*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
       simp only[vA.ABs,vA.DZo] at bf0
       clear * - bf0 cJ K2
       omega
      have hB1:7480163*(count f.k 3:ℤ)+728414*VF f+100359*den.natDegree+1048584689280<=4000000*((f.WF:ℤ)-5242874)+5302395*count f.k 0+1968391*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
       simp only[vA.ABs,vA.DZp] at bf1
       clear * - bf1 cJ K2
       omega
      have hB2:6071933*(count f.k 3:ℤ)+728414*VF f+1906817*den.natDegree+1048584164992<=4000000*((f.WF:ℤ)-5242874)+7072859*count f.k 0+3725355*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
       simp only[vA.ABs,vA.DZq] at bf2
       clear * - bf2 cJ K2
       omega
      have hB3:393693*(count f.k 3:ℤ)+728414*VF f+1274872*den.natDegree+1048583378560<=4000000*((f.WF:ℤ)-5242874)+6717445*count f.k 0+3439292*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
       simp only[vA.ABs,vA.DZr] at bf3
       clear * - bf3 cJ K2
       omega
      exact uADfLow76.OR7 q hq (OC ACs) (OC ALl) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OD ACs Sk) (by rw[<-LC];exact_mod_cast BSf) Bjp (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (OD ACs C6K) BMN hG common hX0 hX1 hX2 hB0 hB1 hB2 hB3
     have small:F.j<=1:=OD sm four
     rcases extraEarly small with ⟨ord,RA,LL,Lq,Ls,L5,L6⟩|⟨ord,RA,flat,bz0,K6,K7,L7,L8,L9⟩|⟨ord,RA,K3,flat,LP,K5,Lo,K9,Kj⟩|⟨ord,RA,K3,AD1,Yw,bd0,K4,fd0,Lg,K8⟩
     .have hX0:3936928*(count f.k 3:ℤ)+279000*VF f+1003588*den.natDegree+1049008051840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.DPO] at RA
       clear * - RA cJ K2
       omega
      have hX1:3936928*(count f.k 3:ℤ)+271000*VF f+979588*den.natDegree+1053202355840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.Cwo] at LL
       clear * - LL cJ K2
       omega
      have hF0:393693*(count f.k 3:ℤ)+38338*VF f+1250056*den.natDegree+1101013489280<=4000000*((f.WF:ℤ)-5242874)+11839362*count f.k 0+5727531*count f.k 1+11358*(uhD f).card+853750*(uh6 f).card:=by
       simp only[vA.ABs,vA.DnV] at Lq
       clear * - Lq cJ K2
       omega
      have hF1:393693*(count f.k 3:ℤ)+728414*VF f+700141*den.natDegree+1101014800000<=4000000*((f.WF:ℤ)-5242874)+11839362*count f.k 0+3071589*count f.k 1+11358*(uhD f).card+853750*(uh6 f).card:=by
       simp only[vA.ABs,vA.DnW] at Ls
       clear * - Ls cJ K2
       omega
      exact uADfLow76.OUJ q hq (OC ACs) (OC ALl) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OD ACs Sk) (by rw[<-LC];exact_mod_cast BSf) Bjp (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (OD ACs C6K) BMN hG common hX0 hX1 hF0 hF1
     .have hX0:3936928*(count f.k 3:ℤ)+283376*VF f+1003588*den.natDegree+1049008051840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.C55] at RA
       clear * - RA cJ K2
       omega
      have hX1:3936928*(count f.k 3:ℤ)+280376*VF f+989188*den.natDegree+1050266343040<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.DDu] at flat
       clear * - flat cJ K2
       omega
      have hB0:393693*(count f.k 3:ℤ)+586210*VF f+1659760*den.natDegree+1101014013568<=4000000*((f.WF:ℤ)-5242874)+11839362*count f.k 0+4862060*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
       simp only[vA.ABs,vA.CiT] at bz0
       clear * - bz0 cJ K2
       omega
      have hB1:393693*(count f.k 3:ℤ)+38338*VF f+763068*den.natDegree+1101014013568<=4000000*((f.WF:ℤ)-5242874)+6350769*count f.k 0+2779489*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
       simp only[vA.ABs,vA.CiU] at K6
       clear * - K6 cJ K2
       omega
      have hB2:393693*(count f.k 3:ℤ)+38338*VF f+1689698*den.natDegree+1101014800000<=4000000*((f.WF:ℤ)-5242874)+7440737*count f.k 0+5727531*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
       simp only[vA.ABs,vA.CiV] at K7
       clear * - K7 cJ K2
       omega
      exact uADfLow76.OR8 q hq (OC ACs) (OC ALl) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OD ACs Sk) (by rw[<-LC];exact_mod_cast BSf) Bjp (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (OD ACs C6K) BMN hG common hX0 hX1 hB0 hB1 hB2
     .have hX0:3936928*(count f.k 3:ℤ)+274000*VF f+1003588*den.natDegree+1049008051840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.CWT] at RA
       clear * - RA cJ K2
       omega
      have hX1:3936928*(count f.k 3:ℤ)+344000*VF f+913588*den.natDegree+1049008051840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+2984740*count f.k 1+153582*(uhD f).card+489342*(uh6 f).card:=by
       simp only[vA.ABs,vA.DO1] at K3
       clear * - K3 cJ K2
       omega
      have hX2:3936928*(count f.k 3:ℤ)+271000*VF f+979588*den.natDegree+1051105203840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.DDv] at flat
       clear * - flat cJ K2
       omega
      have hX3:3856928*(count f.k 3:ℤ)+194000*VF f+1083588*den.natDegree+1049008051840<=4000250*((f.WF:ℤ)-5242874)+6371493*count f.k 0+3094740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.C5w] at LP
       clear * - LP cJ K2
       omega
      have hB0:393693*(count f.k 3:ℤ)+728414*VF f+1782685*den.natDegree+1101015586432<=4000000*((f.WF:ℤ)-5242874)+7271588*count f.k 0+4827139*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
       simp only[vA.ABs,vA.Cis] at K5
       clear * - K5 cJ K2
       omega
      have hF0:39369*(count f.k 3:ℤ)+72841*VF f+611755*den.natDegree+1101014013568<=4000000*((f.WF:ℤ)-5242874)+13816017*count f.k 0+1850983*count f.k 1+1136*(uhD f).card+85374*(uh6 f).card:=by
       simp only[vA.ABs,vA.Dnr] at Lo
       clear * - Lo cJ K2
       omega
      exact uADfLow76.OXc q hq (OC ACs) (OC ALl) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OD ACs Sk) (by rw[<-LC];exact_mod_cast BSf) Bjp (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (OD ACs C6K) BMN hG common hX0 hX1 hX2 hX3 hB0 hF0
     .have hX0:3936928*(count f.k 3:ℤ)+283376*VF f+1003588*den.natDegree+1048483763840<=4000125*((f.WF:ℤ)-5242874)+6226368*count f.k 0+3014615*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.CiF] at RA
       clear * - RA cJ K2
       omega
      have hX1:3936928*(count f.k 3:ℤ)+348376*VF f+933588*den.natDegree+1048483763840<=4000125*((f.WF:ℤ)-5242874)+6226368*count f.k 0+2964615*count f.k 1+153582*(uhD f).card+489342*(uh6 f).card:=by
       simp only[vA.ABs,vA.DY4] at K3
       clear * - K3 cJ K2
       omega
      have hX2:3936928*(count f.k 3:ℤ)+383376*VF f+954588*den.natDegree+1048483763840<=4000125*((f.WF:ℤ)-5242874)+6226368*count f.k 0+2925615*count f.k 1+153582*(uhD f).card+489342*(uh6 f).card:=by
       simp only[vA.ABs,vA.DDs] at AD1
       clear * - AD1 cJ K2
       omega
      have hX3:3936928*(count f.k 3:ℤ)+158376*VF f+1173588*den.natDegree+1048483763840<=4000125*((f.WF:ℤ)-5242874)+6226368*count f.k 0+3144615*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[vA.ABs,vA.DDt] at Yw
       clear * - Yw cJ K2
       omega
      have hB0:4364467*(count f.k 3:ℤ)+38338*VF f+1088896*den.natDegree+1048580494976<=4000000*((f.WF:ℤ)-5242874)+5816317*count f.k 0+2909609*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
       simp only[vA.ABs,vA.CiR] at bd0
       clear * - bd0 cJ K2
       omega
      have hB1:393693*(count f.k 3:ℤ)+728414*VF f+1906817*den.natDegree+1048580757120<=4000000*((f.WF:ℤ)-5242874)+6939399*count f.k 0+4130273*count f.k 1+215806*(uhD f).card+44934*(uh6 f).card:=by
       simp only[vA.ABs,vA.CiS] at K4
       clear * - K4 cJ K2
       omega
      have hF0:39369*(count f.k 3:ℤ)+1383987*VF f+190682*den.natDegree+1048583640704<=4000000*((f.WF:ℤ)-5242874)+13184858*count f.k 0+2103729*count f.k 1+21580*(uhD f).card+85374*(uh6 f).card:=by
       simp only[vA.ABs,vA.Dmx] at fd0
       clear * - fd0 cJ K2
       omega
      have hF1:39369*(count f.k 3:ℤ)+1383987*VF f+190682*den.natDegree+1048583640704<=4000000*((f.WF:ℤ)-5242874)+5059036*count f.k 0+2103729*count f.k 1+21580*(uhD f).card+85374*(uh6 f).card:=by
       simp only[vA.ABs,vA.Dmy] at Lg
       clear * - Lg cJ K2
       omega
      exact uADfLow76.OR6 q hq (OC ACs) (OC ALl) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OD ACs Sk) (by rw[<-LC];exact_mod_cast BSf) Bjp (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (OD ACs C6K) BMN hG common hX0 hX1 hX2 hX3 hB0 hB1 hF0 hF1
    have gap' (y:Fld) (hy:y∈S):VJ f.WF f.k (Az y)<30001:=by
      obtain ⟨e⟩:=native y hy
      have many:ueX.ACO<=(Az y).card:=(by decide:ueX.ACO<=ubx.A).trans (e.ARs ▸ e.D.A5a)
      have MG:=vA.Onf e Kw many
      clear * - MG hG
      omega
    exact uADfLow76.uzB hq f ACs ALl height den red Kw BSf (OC h01)
      S P Az native gap' (uADfLow76.uzX hq f ACs height Kw den red KX)
   have LR:2*(VF f:ℤ)<=(f.WF:ℤ)-5242874+den.natDegree:=by
    have site:=vA.LD0 data G p0 m21
    rw[ASX,ZJ] at site
    have ADK:=d.D.uh3 2
    change (d.D.gj 2).natDegree<=d.D.Mg+1-5242875 at ADK
    rw[d.weight] at ADK
    clear * - site ADK ACs
    omega
   have BMN:1000000*((f.WF:ℤ)-5242874)+2284487*count f.k 0+1142110*count f.k 1<=
       1125920*count f.k 3+108072*den.natDegree+285001999999:=by
    unfold vA.other at no
    rw[hwt,Lx,M5,M8,ASX] at no
    clear * - no
    omega
   have hmarks:((uhD f).card:ℤ)<=(count f.k 1:ℤ)+VF f:=by
    have aux:=Int.ofNat_le.mpr (LFQ d)
    simpa only[Nat.cast_add] using aux
   have mX:((uh6 f).card:ℤ)<=count f.k 1:=Int.ofNat_le.mpr (LD5 f)
   have MN:(uhD f).card<=45000:=by rw[u2x];exact min_le_left _ _
   have hsz:((uhD f).card:ℤ)<=45000:=Int.ofNat_le.mpr MN
   by_cases uncapped:(uhD f).card<45000
   .have PR:J⊆umK f:=Finset.filter_subset _ _
    have Nr:A97⊆utI f:=Finset.filter_subset _ _
    obtain ⟨hJ,hJ₄⟩:=OH0 f PR Nr uncapped
    by_cases four:F.j=2
    .obtain ⟨exRate,tiltRate,denRate,bf0,bf1,bf2,bf3⟩:=extraFour four
     have AcM:3936928*(count f.k 3:ℤ)+383376*VF f+1003588*den.natDegree+1048566601344<=
       4000146*((f.WF:ℤ)-5242874)+6231389*count f.k 0+3014636*count f.k 1+
         56791*(uhD f).card+224671*(uh6 f).card:=by
      simp only[vA.ABs,vA.EGD] at exRate
      clear * - exRate hJ hJ₄
      omega
     have Aap:3936928*(count f.k 3:ℤ)+283376*VF f+1003588*den.natDegree+1048566601344<=
       4002646*((f.WF:ℤ)-5242874)+6253889*count f.k 0+2947136*count f.k 1+
         136791*(uhD f).card+304671*(uh6 f).card:=by
      simp only[vA.ABs,vA.EGs] at tiltRate
      clear * - tiltRate hJ hJ₄
      omega
     have denom:3936928*(count f.k 3:ℤ)+383376*VF f+1013588*den.natDegree+1048566601344<=
       4000146*((f.WF:ℤ)-5242874)+6241389*count f.k 0+3024636*count f.k 1+
         56791*(uhD f).card+224671*(uh6 f).card:=by
      simp only[vA.ABs,vA.EGr] at denRate
      clear * - denRate hJ hJ₄
      omega
     have P7:6278625*(count f.k 3:ℤ)+38338*VF f+1665095*den.natDegree+1048583902848<=4000000*((f.WF:ℤ)-5242874)+6775088*count f.k 0+3406567*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[vA.ABs,vA.DZo] at bf0
      clear * - bf0 hJ hJ₄
      omega
     have P8:7480163*(count f.k 3:ℤ)+728414*VF f+100359*den.natDegree+1048584689280<=4000000*((f.WF:ℤ)-5242874)+5302395*count f.k 0+1968391*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[vA.ABs,vA.DZp] at bf1
      clear * - bf1 hJ hJ₄
      omega
     have P9:6071933*(count f.k 3:ℤ)+728414*VF f+1906817*den.natDegree+1048584164992<=4000000*((f.WF:ℤ)-5242874)+7072859*count f.k 0+3725355*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[vA.ABs,vA.DZq] at bf2
      clear * - bf2 hJ hJ₄
      omega
     have PL:393693*(count f.k 3:ℤ)+728414*VF f+1274872*den.natDegree+1048583378560<=4000000*((f.WF:ℤ)-5242874)+6717445*count f.k 0+3439292*count f.k 1+5679*(uhD f).card+22467*(uh6 f).card:=by
      simp only[vA.ABs,vA.DZr] at bf3
      clear * - bf3 hJ hJ₄
      omega
     exact ONW hq f ACs ALl height Kw BSf (OC h01) den red
       S P Az native O1 BMN (by linarith only [RU.1]) LR hmarks mX AcM Aap denom P7 P8 P9 PL (OC hG)
    have small:F.j<=1:=OD sm four
    have Nn:=extraEarly small
    have AWy:FkD ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
      (count f.k 3) den.natDegree (VF f) (uhD f).card (uh6 f).card:=by
     rcases Nn with ⟨ord,RA,LL,Lq,Ls,L5,L6⟩|⟨ord,RA,flat,bz0,K6,K7,L7,L8,L9⟩|⟨ord,RA,K3,flat,LP,K5,Lo,K9,Kj⟩|⟨ord,RA,K3,AD1,Yw,bd0,K4,fd0,Lg,K8⟩
     .apply FkD.one
      .simp only[vA.ABs,vA.DPO] at RA ⊢
       exact OE RA hJ hJ₄
      .simp only[vA.ABs,vA.Cwo] at LL ⊢
       exact OE LL hJ hJ₄
      .simp only[vA.ABs,vA.Cp3] at L5 ⊢
       exact OE L5 hJ hJ₄
      .simp only[vA.ABs,vA.Cp4] at L6 ⊢
       exact OE L6 hJ hJ₄
     .apply FkD.twoZero
      .simp only[vA.ABs,vA.C55] at RA ⊢
       exact OE RA hJ hJ₄
      .simp only[vA.ABs,vA.DDu] at flat ⊢
       exact OE flat hJ hJ₄
      .simp only[vA.ABs,vA.CiT] at bz0 ⊢
       exact OE bz0 hJ hJ₄
      .simp only[vA.ABs,vA.CiU] at K6 ⊢
       exact OE K6 hJ hJ₄
      .simp only[vA.ABs,vA.CiV] at K7 ⊢
       exact OE K7 hJ hJ₄
      .simp only[vA.ABs,vA.Cpw] at L7 ⊢
       exact OE L7 hJ hJ₄
      .simp only[vA.ABs,vA.Cpx] at L8 ⊢
       exact OE L8 hJ hJ₄
      .simp only[vA.ABs,vA.Cpy] at L9 ⊢
       exact OE L9 hJ hJ₄
     .apply FkD.twoFirst
      .simp only[vA.ABs,vA.CWT] at RA ⊢
       exact OE RA hJ hJ₄
      .simp only[vA.ABs,vA.DO1] at K3 ⊢
       exact OE K3 hJ hJ₄
      .simp only[vA.ABs,vA.DDv] at flat ⊢
       exact OE flat hJ hJ₄
      .simp only[vA.ABs,vA.C5w] at LP ⊢
       exact OE LP hJ hJ₄
      .simp only[vA.ABs,vA.Cis] at K5 ⊢
       exact OE K5 hJ hJ₄
      .simp only[vA.ABs,vA.Cp9] at K9 ⊢
       exact OE K9 hJ hJ₄
      .simp only[vA.ABs,vA.CqA] at Kj ⊢
       exact OE Kj hJ hJ₄
     .apply FkD.twoDeep
      .simp only[vA.ABs,vA.CiF] at RA ⊢
       exact OE RA hJ hJ₄
      .simp only[vA.ABs,vA.DY4] at K3 ⊢
       exact OE K3 hJ hJ₄
      .simp only[vA.ABs,vA.DDs] at AD1 ⊢
       exact OE AD1 hJ hJ₄
      .simp only[vA.ABs,vA.DDt] at Yw ⊢
       exact OE Yw hJ hJ₄
      .simp only[vA.ABs,vA.CiR] at bd0 ⊢
       exact OE bd0 hJ hJ₄
      .simp only[vA.ABs,vA.CiS] at K4 ⊢
       exact OE K4 hJ hJ₄
      .simp only[vA.ABs,vA.Cpv] at K8 ⊢
       exact OE K8 hJ hJ₄
    have legacy:vA.SK.RA vA.ulU 3997610 ((f.WF:ℤ)-5242874)
      (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (VF f)
      (uhD f).card (uh6 f).card:=by
     simp only[vA.SK.RA,vA.ulU] at raw ⊢
     exact OE raw hJ hJ₄
    exact OfE hq f ACs ALl height Kw BSf (OC h01)
     Sk DAY C6K deriv den red S P Az native O1 BMN
     (by linarith only[RU.1]) (by linarith only[RU.2]) LR hmarks mX Bjp
     (by exact_mod_cast uncapped) legacy AWy (OC hG)
   have DEj:3936928*(count f.k 3:ℤ)+283376*VF f+1003588*den.natDegree+1047959475840<=
     4000000*((f.WF:ℤ)-5242874)+6291243*count f.k 0+3002490*count f.k 1+
        113582*(uhD f).card+449342*(uh6 f).card:=by
    simp only[vA.SK.RA,MP] at common
    clear * - common
    omega
   have KX:uADfOldcapcommon076.Aek f den.natDegree false:=by
    have cJ:J.card<=2*(uhD f).card:=by
     simp only[ite_eq_left sm] at b1
     exact b1
    have K2:A97.card<=2*(uh6 f).card:=by
     simp only[ite_eq_left sm] at b2
     exact b2
    by_cases four:F.j=2
    .obtain ⟨exRate,tiltRate,denRate,bf0,bf1,bf2,bf3⟩:=extraFour four
     have hX0:3936928*(count f.k 3:ℤ)+383376*VF f+1003588*den.natDegree+1048566601344<=4000146*((f.WF:ℤ)-5242874)+6231389*count f.k 0+3014636*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.EGD] at exRate
      clear * - exRate cJ K2
      omega
     have hX1:3936928*(count f.k 3:ℤ)+283376*VF f+1003588*den.natDegree+1048566601344<=4002646*((f.WF:ℤ)-5242874)+6253889*count f.k 0+2947136*count f.k 1+273582*(uhD f).card+609342*(uh6 f).card:=by
      simp only[vA.ABs,vA.EGs] at tiltRate
      clear * - tiltRate cJ K2
      omega
     have hX2:3936928*(count f.k 3:ℤ)+383376*VF f+1013588*den.natDegree+1048566601344<=4000146*((f.WF:ℤ)-5242874)+6241389*count f.k 0+3024636*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.EGr] at denRate
      clear * - denRate cJ K2
      omega
     have hB0:6278625*(count f.k 3:ℤ)+38338*VF f+1665095*den.natDegree+1048583902848<=4000000*((f.WF:ℤ)-5242874)+6775088*count f.k 0+3406567*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[vA.ABs,vA.DZo] at bf0
      clear * - bf0 cJ K2
      omega
     have hB1:7480163*(count f.k 3:ℤ)+728414*VF f+100359*den.natDegree+1048584689280<=4000000*((f.WF:ℤ)-5242874)+5302395*count f.k 0+1968391*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[vA.ABs,vA.DZp] at bf1
      clear * - bf1 cJ K2
      omega
     have hB2:6071933*(count f.k 3:ℤ)+728414*VF f+1906817*den.natDegree+1048584164992<=4000000*((f.WF:ℤ)-5242874)+7072859*count f.k 0+3725355*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[vA.ABs,vA.DZq] at bf2
      clear * - bf2 cJ K2
      omega
     have hB3:393693*(count f.k 3:ℤ)+728414*VF f+1274872*den.natDegree+1048583378560<=4000000*((f.WF:ℤ)-5242874)+6717445*count f.k 0+3439292*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
      simp only[vA.ABs,vA.DZr] at bf3
      clear * - bf3 cJ K2
      omega
     exact uADfOldcapcommon076.ONU q hq hsz BMN LR hmarks (by linarith only [RU.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OC uncapped) mX DEj (OC hG) (Int.natCast_nonneg _) (OC ACs) hX0 hX1 hX2 hB0 hB1 hB2 hB3
    have small:F.j<=1:=OD sm four
    rcases extraEarly small with ⟨ord,RA,LL,Lq,Ls,L5,L6⟩|⟨ord,RA,flat,bz0,K6,K7,L7,L8,L9⟩|⟨ord,RA,K3,flat,LP,K5,Lo,K9,Kj⟩|⟨ord,RA,K3,AD1,Yw,bd0,K4,fd0,Lg,K8⟩
    .have hX0:3936928*(count f.k 3:ℤ)+279000*VF f+1003588*den.natDegree+1049008051840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.DPO] at RA
      clear * - RA cJ K2
      omega
     have hX1:3936928*(count f.k 3:ℤ)+271000*VF f+979588*den.natDegree+1053202355840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.Cwo] at LL
      clear * - LL cJ K2
      omega
     have hF0:393693*(count f.k 3:ℤ)+38338*VF f+1250056*den.natDegree+1101013489280<=4000000*((f.WF:ℤ)-5242874)+11839362*count f.k 0+5727531*count f.k 1+11358*(uhD f).card+853750*(uh6 f).card:=by
      simp only[vA.ABs,vA.DnV] at Lq
      clear * - Lq cJ K2
      omega
     have hF1:393693*(count f.k 3:ℤ)+728414*VF f+700141*den.natDegree+1101014800000<=4000000*((f.WF:ℤ)-5242874)+11839362*count f.k 0+3071589*count f.k 1+11358*(uhD f).card+853750*(uh6 f).card:=by
      simp only[vA.ABs,vA.DnW] at Ls
      clear * - Ls cJ K2
      omega
     exact uADfOldcapcommon076.OR5 q hq hsz BMN LR hmarks (by linarith only [RU.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OC uncapped) mX DEj (OC hG) (Int.natCast_nonneg _) (OC ACs) hX0 hX1 hF0 hF1
    .have hX0:3936928*(count f.k 3:ℤ)+283376*VF f+1003588*den.natDegree+1049008051840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.C55] at RA
      clear * - RA cJ K2
      omega
     have hX1:3936928*(count f.k 3:ℤ)+280376*VF f+989188*den.natDegree+1050266343040<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.DDu] at flat
      clear * - flat cJ K2
      omega
     have hB0:393693*(count f.k 3:ℤ)+586210*VF f+1659760*den.natDegree+1101014013568<=4000000*((f.WF:ℤ)-5242874)+11839362*count f.k 0+4862060*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[vA.ABs,vA.CiT] at bz0
      clear * - bz0 cJ K2
      omega
     have hB1:393693*(count f.k 3:ℤ)+38338*VF f+763068*den.natDegree+1101014013568<=4000000*((f.WF:ℤ)-5242874)+6350769*count f.k 0+2779489*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
      simp only[vA.ABs,vA.CiU] at K6
      clear * - K6 cJ K2
      omega
     have hB2:393693*(count f.k 3:ℤ)+38338*VF f+1689698*den.natDegree+1101014800000<=4000000*((f.WF:ℤ)-5242874)+7440737*count f.k 0+5727531*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[vA.ABs,vA.CiV] at K7
      clear * - K7 cJ K2
      omega
     exact uADfOldcapcommon076.ONV q hq hsz BMN LR hmarks (by linarith only [RU.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OC uncapped) mX DEj (OC hG) (Int.natCast_nonneg _) (OC ACs) hX0 hX1 hB0 hB1 hB2
    .have hX0:3936928*(count f.k 3:ℤ)+274000*VF f+1003588*den.natDegree+1049008051840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.CWT] at RA
      clear * - RA cJ K2
      omega
     have hX1:3936928*(count f.k 3:ℤ)+344000*VF f+913588*den.natDegree+1049008051840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+2984740*count f.k 1+153582*(uhD f).card+489342*(uh6 f).card:=by
      simp only[vA.ABs,vA.DO1] at K3
      clear * - K3 cJ K2
      omega
     have hX2:3936928*(count f.k 3:ℤ)+271000*VF f+979588*den.natDegree+1051105203840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.DDv] at flat
      clear * - flat cJ K2
      omega
     have hX3:3856928*(count f.k 3:ℤ)+194000*VF f+1083588*den.natDegree+1049008051840<=4000250*((f.WF:ℤ)-5242874)+6371493*count f.k 0+3094740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.C5w] at LP
      clear * - LP cJ K2
      omega
     have hB0:393693*(count f.k 3:ℤ)+728414*VF f+1782685*den.natDegree+1101015586432<=4000000*((f.WF:ℤ)-5242874)+7271588*count f.k 0+4827139*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
      simp only[vA.ABs,vA.Cis] at K5
      clear * - K5 cJ K2
      omega
     have hF0:39369*(count f.k 3:ℤ)+72841*VF f+611755*den.natDegree+1101014013568<=4000000*((f.WF:ℤ)-5242874)+13816017*count f.k 0+1850983*count f.k 1+1136*(uhD f).card+85374*(uh6 f).card:=by
      simp only[vA.ABs,vA.Dnr] at Lo
      clear * - Lo cJ K2
      omega
     exact uADfOldcapcommon076.OUI q hq hsz BMN LR hmarks (by linarith only [RU.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OC uncapped) mX DEj (OC hG) (Int.natCast_nonneg _) (OC ACs) hX0 hX1 hX2 hX3 hB0 hF0
    .have hX0:3936928*(count f.k 3:ℤ)+283376*VF f+1003588*den.natDegree+1048483763840<=4000125*((f.WF:ℤ)-5242874)+6226368*count f.k 0+3014615*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.CiF] at RA
      clear * - RA cJ K2
      omega
     have hX1:3936928*(count f.k 3:ℤ)+348376*VF f+933588*den.natDegree+1048483763840<=4000125*((f.WF:ℤ)-5242874)+6226368*count f.k 0+2964615*count f.k 1+153582*(uhD f).card+489342*(uh6 f).card:=by
      simp only[vA.ABs,vA.DY4] at K3
      clear * - K3 cJ K2
      omega
     have hX2:3936928*(count f.k 3:ℤ)+383376*VF f+954588*den.natDegree+1048483763840<=4000125*((f.WF:ℤ)-5242874)+6226368*count f.k 0+2925615*count f.k 1+153582*(uhD f).card+489342*(uh6 f).card:=by
      simp only[vA.ABs,vA.DDs] at AD1
      clear * - AD1 cJ K2
      omega
     have hX3:3936928*(count f.k 3:ℤ)+158376*VF f+1173588*den.natDegree+1048483763840<=4000125*((f.WF:ℤ)-5242874)+6226368*count f.k 0+3144615*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
      simp only[vA.ABs,vA.DDt] at Yw
      clear * - Yw cJ K2
      omega
     have hB0:4364467*(count f.k 3:ℤ)+38338*VF f+1088896*den.natDegree+1048580494976<=4000000*((f.WF:ℤ)-5242874)+5816317*count f.k 0+2909609*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[vA.ABs,vA.CiR] at bd0
      clear * - bd0 cJ K2
      omega
     have hB1:393693*(count f.k 3:ℤ)+728414*VF f+1906817*den.natDegree+1048580757120<=4000000*((f.WF:ℤ)-5242874)+6939399*count f.k 0+4130273*count f.k 1+215806*(uhD f).card+44934*(uh6 f).card:=by
      simp only[vA.ABs,vA.CiS] at K4
      clear * - K4 cJ K2
      omega
     have hF0:39369*(count f.k 3:ℤ)+1383987*VF f+190682*den.natDegree+1048583640704<=4000000*((f.WF:ℤ)-5242874)+13184858*count f.k 0+2103729*count f.k 1+21580*(uhD f).card+85374*(uh6 f).card:=by
      simp only[vA.ABs,vA.Dmx] at fd0
      clear * - fd0 cJ K2
      omega
     have hF1:39369*(count f.k 3:ℤ)+1383987*VF f+190682*den.natDegree+1048583640704<=4000000*((f.WF:ℤ)-5242874)+5059036*count f.k 0+2103729*count f.k 1+21580*(uhD f).card+85374*(uh6 f).card:=by
      simp only[vA.ABs,vA.Dmy] at Lg
      clear * - Lg cJ K2
      omega
     exact uADfOldcapcommon076.ONT q hq hsz BMN LR hmarks (by linarith only [RU.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OC uncapped) mX DEj (OC hG) (Int.natCast_nonneg _) (OC ACs) hX0 hX1 hX2 hX3 hB0 hB1 hF0 hF1
   exact uADfOldcapcommon076.uzB hq f ACs ALl height den red Kw BSf (OC h01)
    S P Az native O1 (uADfOldcapcommon076.uzX hq f ACs height Kw den red KX)
  .have common:vA.SK.RA IC2 4330437 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (VF f)
    (uhD f).card (uh6 f).card:=by
    have sub:J.card<=(umK f).card:=Finset.card_le_card (Finset.filter_subset _ _)
    have sel:=u2x (f:=f)
    simp only[ite_eq_left sm] at b1 b2
    have aux:=raw (uhD f).card (OE b1 sel sub) (OE b1 sel sub)
    simp only[vA.SK.RA,IC2,vA.un9] at aux ⊢
    exact OD b2 aux
   have A4y:uADO.Aek f den.natDegree false:=
    uADO.uxc q hq (OD ACs ALl) (OD ACs ALl)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OD ACs Sk)
     (by rw[<-LC];exact_mod_cast FRc) Bjp (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (OF ACs C6K LC BSf) (OF ACs C6K LC BSf)
     (OD ACs DAY) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card)
     (by
       have N8:(uh6 f).card≤count f.k 1:=by
         apply Finset.card_le_card
         intro i hi
         have hh:i∈Ccd f:=(Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).1
         exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp hh).1⟩
       exact_mod_cast N8) common
   exact uADO.uzB hq f ACs ALl height den red Kw BSf (OC h01) S P Az native O1
    (uADO.uzX hq f ACs height Kw den red A4y)
 .have On:(count f.k 3:ℤ)<=96471:=by
   clear * - BSf LC
   omega
  rcases Q3 (Int.natCast_nonneg _) (Int.natCast_nonneg _) On (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) raw with ⟨HXd,raw⟩|raw
  .have common:vA.SK.RA vA.Avx 4096637 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (VF f)
    (uhD f).card (uh6 f).card:=by
    clear * - raw b1 b2 sm
    simp only[vA.SK.RA,vA.Avx,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have A4y:uADd.Aek f den.natDegree false:=
    uADd.uxc q hq (OD ACs ALl) (OD ACs ALl)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OD ACs Sk)
     (by rw[<-LC];exact_mod_cast FRc) Bjp (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (OF ACs C6K LC BSf) (OF ACs C6K LC BSf)
     (OD ACs DAY) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card) HXd common
   exact uADd.uzB hq f ACs ALl height den red Kw BSf (OC h01) S P Az native O1
    (uADd.uzX hq f ACs height Kw den red A4y)
  .have both:vA.SK.RA vA.uka 4115628 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (VF f)
    (uhD f).card (uh6 f).card \/
    vA.SK.RA vA.DEp 4116870 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (VF f)
    (uhD f).card (uh6 f).card:=by
    clear * - raw b1 b2 sm
    simp only[vA.SK.RA,vA.uka,vA.DEp,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   by_cases common:vA.SK.RA vA.uka 4115628 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (VF f)
    (uhD f).card (uh6 f).card
   .have A4y:uARX.Aek f den.natDegree false:=
     uARX.uxc q hq (OD ACs ALl) (OD ACs ALl)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OD ACs Sk)
      (by rw[<-LC];exact_mod_cast FRc) Bjp (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (OF ACs C6K LC BSf) (OF ACs C6K LC BSf)
      (OD ACs DAY) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card) common
    exact uARX.uzB hq f ACs ALl height den red Kw BSf (OC h01) S P Az native O1
     (uARX.uzX hq f ACs height Kw den red A4y)
   have AP9:=both.resolve_left common
   have Nt:1000000*((f.WF:ℤ)-5242874)+2284487*count f.k 0+1142110*count f.k 1-
      1125920*count f.k 3-108072*den.natDegree<=285001999999:=by
     unfold vA.other at no
     rw[hwt,Lx,M5,M8,ASX] at no
     clear * - no
     omega
   simp only [vA.SK.RA,vA.uka] at common
   have A4y:BetaSteep78.Aek f den.natDegree false:=
    BetaSteep78.O2j q hq (OD ACs ALl) (OD ACs ALl)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OD ACs Sk)
     (by rw[<-LC];exact_mod_cast BSf) Bjp (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left))
     (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card)
     (OF ACs C6K LC BSf) Nt
     (by exact_mod_cast LD5 f) (by exact_mod_cast LFQ d)
     (by linarith only[RU.1]) (by linarith only[RU.2]) (OD ACs DAY)
     AP9 (lt_of_not_ge common)
   exact BetaSteep78.uzB hq f ACs ALl height den red Kw BSf (OC h01)
    S P Az native O1 (BetaSteep78.uzX hq f ACs height Kw den red A4y)
end ProximityPrize.SubmissionBinaryLower.ufn
end
end UnitBetaClose62
end ProofsBetaClose62
