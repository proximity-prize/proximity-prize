import ProximityPrize.SubmissionBinaryLower.BlockZ50Capture
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
set_option Elab.async false
set_option linter.all false
section UnitExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udR ubi ueS udC
open ucZ ucb ubQ
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000
structure Profile where
 wf:ℤ
 MW:ℤ
 n0:ℤ
 n1:ℤ
 n3:ℤ
 e2:ℤ
 e1:ℤ
def Profile.AET (a:Profile):Fin 6->ℤ:=
 ![a.n0,a.n1-a.e1,a.e1,2097152-a.n0-a.n1-a.n3-a.e2,a.e2,a.n3]
noncomputable def A88 {Kc Kl:BinaryIRSProfile.Index->BinaryIRSProfile.Field} {q:ℕ} {f:Model Kc Kl q}
  {z:BinaryIRSProfile.Field} {P:BinaryIRSProfile.Field[X]} {Az:Finset BinaryIRSProfile.Index}
  (d:yK f z P Az) (MW:ℕ):Profile:=
 ⟨d.D.Mg,MW,d.D.n0,d.D.n1,d.D.n3,ucu.sK d.D,(uui d.D).card⟩
def BBm (M:Fin 8->ℕ) (W T q h MW a:ℤ):ℤ:=
 (W+a)*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
  MW*((T+1)*M 2-q*M 6-h*M 7)
def umU (M:Fin 8->ℕ) (T q h:ℤ):ℤ:=
 (T+1)*M 0-q*M 1-h*M 2
end ProximityPrize.SubmissionBinaryLower.uoj
end UnitExteriorPlanDefs6412
section UnitZ45ExteriorCommon49
namespace ProximityPrize.SubmissionBinaryLower.u9Q
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (VJ)
open ubY ubY.Mt ubY.Ra
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (AOD)
open udj (regular three)
open ucg (count ueQ)
open ucB (KT iV)
open ubx (Tg udz)
open udo (AQc)
open uzs
open ueX (ACO)
open BetaKernel.Table.DzU (tax yY BW8 u0L)
open ucV ucT.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Qc Sv
theorem GAC (M:Fin 8->ℕ) (q H h W T MW a k:ℤ):
  37*q*BBm M W (T-k*H) q h MW a=
   (42*q-H)*BBm M W (T-k*(5*q)) q 0 MW a+
   (H-5*q-h)*BBm M W (T-k*(42*q)) q 0 MW a+
   h*BBm M W (T-k*(42*q)) q (37*q) MW a:=by
 unfold BBm
 ring
private theorem K7 {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (mid:(f.F.coeff 1).coeff 2=0) (i:I) (hi:i∈DY6 f):
  ∃ L:AEG K,L≠0/\Bounds L 0 (CLs f i) H/\
   (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=
    (X:AEG K)^(FEy f i)*L:=by
 obtain ⟨ord,ex⟩:=(Finset.mem_filter.mp hi).2
 rcases ord with one | two
 .obtain ⟨L,n,Kw,eq⟩:=ukE f height i ex
  have h1:5-(2*f.k i-1)=CLs f i:=by simp[CLs,one]
  have h2:2*f.k i-1=FEy f i:=by simp[FEy,one]
  rw[h1] at Kw
  rw[h2] at eq
  exact ⟨L,n,Kw,eq⟩
 .obtain ⟨L,n,Kw,eq⟩:=SCF f height mid i two ex
  have h1:1=CLs f i:=by unfold CLs;rw[ite_eq_right (fun h=>by omega)]
  have h2:4=FEy f i:=by unfold FEy;rw[ite_eq_right (fun h=>by omega)]
  rw[h1] at Kw
  rw[h2] at eq
  exact ⟨L,n,Kw,eq⟩
private theorem K6 {Kc Kl:I->K} {q:ℕ} (p:Yf) (hr:p.r=0)
  (f:Model Kc Kl q) (T H:ℕ):
  (∑ r:↥(regular f),Fintype.card (ubo.ARz (ABd p f r.val) p.s p.b p.J q (T+p.s*H)))=
   (∑ i:↥(AZg f),Fintype.card (ubo.ARz (DZQ p f i.val) p.s (ATl p f i.val) p.J q (T+p.s*H))):=by
 classical
 rw[Finset.sum_coe_sort (regular f) (fun i:I=>Fintype.card (ubo.ARz (ABd p f i) p.s p.b p.J q (T+p.s*H)))]
 rw[Finset.sum_coe_sort (AZg f) (fun i:I=>Fintype.card (ubo.ARz (DZQ p f i) p.s (ATl p f i) p.J q (T+p.s*H)))]
 have sub:regular f ⊆ AZg f:=fun i hi=>by
  obtain ⟨_,hk,BLY⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hk,BLY⟩
 calc
  _=∑ i∈regular f,Fintype.card (ubo.ARz (DZQ p f i) p.s (ATl p f i) p.J q (T+p.s*H)):=by
   apply Finset.sum_congr rfl
   intro i hi
   obtain ⟨_,hk,BLY⟩:=Finset.mem_filter.mp hi
   simp[DZQ,ATl,hk,BLY]
  _=_:=by
   apply Finset.sum_subset sub
   intro i hi hnot
   obtain ⟨_,UJ,BLY⟩:=Finset.mem_filter.mp hi
   rcases UJ with h1 | h2
   .have hm:ATl p f i=0:=by simp[ATl,h1,BLY,hr]
    rw[hm];simp[ubo.ARz,ubo.Slice]
   .exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,BLY⟩)).elim
theorem JpX {Kc Kl:I->K} {q:ℕ}
  (p:Yf) (hr:p.r=0) (hs:1<=p.s) (vK:4<=p.J+p.s) (yL depthE:ℕ)
  (f:Model Kc Kl q)
  (mid:(f.F.coeff 1).coeff 2=0) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (hH:UT q f.F<=q*p.AAq) (wf:wY-1<=f.WF)
  (rho:K[X]) (pn:rho≠0) (away:∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (FEm:∀ u:Ajn K wY (yL+2*depthE*rho.natDegree) p.s q (q*p.AAq),
   (BAr (A3Q d) (source q (q*p.AAq) u)).natDegree<=p.J ->
   u0J f.F rho depthE p.J (q*p.AAq+p.s*UT q f.F) u=0 ->
   umZ (rho^(2*depthE))∣resultant f.F (source q (q*p.AAq) u) 1 p.s)
  (test:
   (∑ i,Fintype.card (sS (ABd p f i) p.s q (q*p.AAq)))+
    (∑ i:↥(AZg f),Fintype.card (ubo.ARz (DZQ p f i.val) p.s (ATl p f i.val) p.J q (q*p.AAq+p.s*UT q f.F)))+
    Fintype.card (ud2 (↥(DY6 f)) p.s (p.J+p.s) (q*p.AAq) (UT q f.F) (fun e=>ATl p f e.val))+
    Fintype.card (uwS depthE p.J p.s (q*p.AAq+p.s*UT q f.F) rho.natDegree)+
    Fintype.card (AJh wY (yL+2*depthE*rho.natDegree-f.WF) (p.s-1) q (q*p.AAq-UT q f.F) (p.J-4) d.natDegree (AND d))<
   Fintype.card (AJh wY (yL+2*depthE*rho.natDegree) p.s q (q*p.AAq) p.J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (ABd p f i-f.k i) (p.s-1) q (q*p.AAq-UT q f.F)))+
    Fintype.card (ud7 (↥(DY6 f)) p.s (p.J+p.s) (q*p.AAq) (UT q f.F) (fun e=>ATl p f e.val) (fun e=>CLs f e.val))):
  ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=p.J+4*p.s/\
   E.card<=2097152*UT q f.F/\
   (∀ j a,((Q.coeff j).coeff a).natDegree<=q*p.AAq+p.s*UT q f.F)/\
   Vi Q wY+2*p.b*(regular f).card<=
    yL+p.s*(f.WF-(wY-1))/\
   (∀ i,ALw (ABd p f i) (f.k i) p.s<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 2*p.b else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=wY->ABm (ZG f.F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
    IsCoprime rho (((ZG f.F z).coeff 1).eval P) ->
    yL<(∑ i,if i∈AGy then 2*ABd p f i else 2*ATl p f i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 classical
 let R:=↥(regular f)
 let E:=↥(DY6 f)
 let reg:R->I:=Subtype.val
 let ex:E->I:=Subtype.val
 choose L Ln Lb Lf using fun e:E=>K7 f le_rfl mid e.val e.property
 have cover (i:I) (hi:i∈regular f):∃ r:R,reg r=i/\p.b=p.b:=⟨⟨i,hi⟩,rfl,rfl⟩
 have Ya (i:I) (n:ATl p f i≠0):
   (∃ r:R,reg r=i/\p.b=ATl p f i) \/
    (∃ e:E,ex e=i/\ATl p f (ex e)=ATl p f i):=by
  rcases SQJ p f i n with r | e
  .obtain ⟨_,UJ,BLY⟩:=Finset.mem_filter.mp r
   rcases UJ with h1 | h2
   .exact (n (by simp[ATl,h1,BLY,hr])).elim
   .have hm:ATl p f i=p.b:=by simp[ATl,h2,BLY]
    exact Or.inl ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,BLY⟩⟩,rfl,hm.symm⟩
  .exact Or.inr ⟨⟨i,e⟩,rfl,rfl⟩
 have budget:(∑ i,Fintype.card (sS (ABd p f i) p.s q (q*p.AAq)))+
   (∑ r:R,Fintype.card (ubo.ARz (ABd p f r.val) p.s p.b p.J q (q*p.AAq+p.s*UT q f.F)))+
   Fintype.card (ud2 E p.s (p.J+p.s) (q*p.AAq) (UT q f.F) (fun e=>ATl p f e.val))+
   Fintype.card (uwS depthE p.J p.s (q*p.AAq+p.s*UT q f.F) rho.natDegree)+
   Fintype.card (AJh wY (yL+2*depthE*rho.natDegree-AAE wY f.F) (p.s-1) q (q*p.AAq-UT q f.F) (p.J-4) d.natDegree (AND d))<
  Fintype.card (AJh wY (yL+2*depthE*rho.natDegree) p.s q (q*p.AAq) p.J d.natDegree (AND d))+
   (∑ i,Fintype.card (sS (ABd p f i-f.k i) (p.s-1) q (q*p.AAq-UT q f.F)))+
   Fintype.card (ud7 E p.s (p.J+p.s) (q*p.AAq) (UT q f.F) (fun e=>ATl p f e.val) (fun e=>CLs f e.val)):=by
  rw[K6 p hr f (q*p.AAq) (UT q f.F),f.fw]
  exact test
 have Kw:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 obtain ⟨Q,drop,qn,qd,XC,AAq,wt,ord,Bx1⟩:=M8B
  (w:=wY) (W:=yL+2*depthE*rho.natDegree) (WF:=f.WF) (s:=p.s) (T:=q*p.AAq)
  (H:=UT q f.F) (J:=p.J) (JB:=p.J+p.s) (by decide) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (Tg Kc Kl q) reg ex
  (regular f) p.b f.k (ABd p f) (ATl p f) (fun _=>p.b) (fun e=>ATl p f e.val)
  (fun e=>FEy f e.val) cover Ya f.fc f.F f.eq le_rfl f.irreducible
  f.slope f.invariant f.fw.le wf f.Uu f.ord f.degree f.BCh f.ATb
  (ubx.ugF Kc Kl q) d red.1 red.2.1 Kw
  (fun r=>(Finset.mem_filter.mp r.property).2.1) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  L (fun e=>CLs f e.val)
  (fun e=>(show CLs f e.val<=4 by unfold CLs;split_ifs<;>decide).trans vK)
  Ln (fun e=>by unfold FEy;split_ifs<;>decide) Lb Lf rho pn away depthE yL
  rfl FEm (fun e=>(Finset.mem_filter.mp e.property).2.2) budget
 have card:Fintype.card R<=2097152:=by
  rw[Fintype.card_coe]
  exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.AsL)
 exact ⟨Q,drop,qn,qd,XC.trans (Nat.mul_le_mul_right _ card),AAq,wt,ord,Bx1⟩
theorem MqB {J:Type} [Fintype J] [DecidableEq J] (k m:J->ℕ) (Az:Finset J)
  (b extra A:ℕ) (AQ2:(Finset.univ.filter fun i=>k i=3) ⊆ Az) (ATm:0<b*A) (BAu:A<=Az.card):
  2*(b*A+(∑ i,m i)+extra*(Finset.univ.filter fun i=>k i=3).card)-1<
  ∑ i,if i∈Az then 2*(b+m i+(if k i=3 then extra else 0)) else 2*m i:=by
 have A4x (i:J):
   (if i∈Az then 2*(b+m i+(if k i=3 then extra else 0)) else 2*m i)=
   (if i∈Az then 2*b else 0)+2*m i+
    (if i∈(Finset.univ.filter fun i=>k i=3) then 2*extra else 0):=by
  by_cases hf:i∈Az
  .have h3:(k i=3)↔i∈(Finset.univ.filter fun i=>k i=3):=by simp
   simp only[hf,ite_true,h3]
   split_ifs<;>ring
  .have n3:i ∉ (Finset.univ.filter fun i=>k i=3):=fun h=>hf (AQ2 h)
   simp[hf,n3]
 simp only[A4x,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 have hmul:=Nat.mul_le_mul_left b BAu
 rw[<-Finset.mul_sum,Nat.mul_left_comm Az.card 2 b,Nat.mul_comm Az.card b,
  Nat.mul_left_comm (Finset.univ.filter fun i=>k i=3).card 2 extra,
  Nat.mul_comm (Finset.univ.filter fun i=>k i=3).card extra]
 omega
theorem M63 (p:Yf) (hb:1<=p.base*ACO) {J:Type} [Fintype J] (m:J->ℕ) (jJ:J->Fin 6)
  (cnt:Fin 6->ℕ) (e:Finset J)
  (K2:∀ i,Bud p (jJ i)=m i)
  (ACa:(∑ i,Bud p (jJ i))=∑ c,(Nat.cast (cnt c):ℕ)*Bud p c)
  (h3:e.card=cnt 5):
  ((2*(p.base*ACO+(∑ i,m i)+
   (p.b+p.Ov)*e.card)-1:ℕ):ℤ)=2*((p.base:ℤ)*ACO+
   (∑ c,(cnt c:ℤ)*Bud p c)+((p.b:ℤ)+p.Ov)*cnt 5)-1:=by
 simp only[Nat.cast_id] at ACa
 have Bfi:(∑ i,m i)=∑ c,cnt c*Bud p c:=
  (Finset.sum_congr rfl (fun i _=>(K2 i).symm)).trans ACa
 have AGG:1<=2*(p.base*ACO+(∑ i,m i)+
   (p.b+p.Ov)*e.card):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left hb _) _))
 rw[Nat.cast_sub AGG,Bfi,h3]
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_one]
private theorem K4 {α:Type} [Fintype α] (k:α->ℕ) (p:α->Prop) [DecidablePred p]:
  (Finset.univ.filter (fun i=>k i=2/\¬ p i)).card<=(Finset.univ.filter fun i=>k i=2).card:=by
 exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩)
private theorem K5 (cnt:Fin 6->ℕ) (n0 n1 n2 n3 e1 e2 reg:ℕ)
  (all:n0+n1+n2+n3=2097152) (fin:e1<=n1) (regular:reg<=n2)
  (ex:n2-reg=e2) (c0:cnt 0=n0) (c1:cnt 1=n1-e1)
  (c2:cnt 2=e1) (c3:cnt 3=reg) (c4:cnt 4=e2) (c5:cnt 5=n3):
  (fun c=>(cnt c:ℤ))=![(n0:ℤ),(n1:ℤ)-e1,(e1:ℤ),2097152-(n0:ℤ)-n1-n3-e2,(e2:ℤ),(n3:ℤ)]:=by
 funext c
 fin_cases c
 .change (cnt 0:ℤ)=(n0:ℤ);omega
 .change (cnt 1:ℤ)=(n1:ℤ)-e1;omega
 .change (cnt 2:ℤ)=(e1:ℤ);omega
 .change (cnt 3:ℤ)=2097152-(n0:ℤ)-n1-n3-e2;omega
 .change (cnt 4:ℤ)=(e2:ℤ);omega
 .change (cnt 5:ℤ)=(n3:ℤ);omega
theorem F9X {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (Kw:∀ i,f.k i<=3) (MW:ℕ):
  (fun c=>(CLp f c:ℤ))=(A88 d MW).AET:=by
 obtain ⟨XY,jS,jO,AGk⟩:=ueQ d Kw
 obtain ⟨AF5,c₁,c₂,AtV,BgG,c₅⟩:=IA1 f Kw
 have D6D:=c₁.trans (uqb.Sip f)
 have fin:(uld.BW8 f).card=(uui d.D).card:=by
  have b:uld.BW8 f=
    (Finset.univ.filter fun i=>f.k i=1/\ueK.yY f i):=by
   simp only[uld.BW8,ite_true]
  exact congrArg Finset.card (b.trans (ICr d).1.symm)
 have ZJ:=ucu.uss d
 have K3:(regular f).card<=count f.k 2:=by
  exact K4 f.k (ueK.yY f)
 exact K5 (CLp f) d.D.n0 d.D.n1 d.D.n2 d.D.n3 (uui d.D).card
  (ucu.sK d.D) (regular f).card d.D.BMA (u0L d.D)
  (K3.trans (le_of_eq jO.symm)) ((congrArg (fun n:ℕ=>n-(regular f).card) jO).trans ZJ)
  (AF5.trans XY.symm) (D6D.trans (congrArg₂ Nat.sub jS.symm fin)) (c₂.trans fin) AtV
  (BgG.trans ZJ) (c₅.trans AGk.symm)
end ProximityPrize.SubmissionBinaryLower.u9Q
end UnitZ45ExteriorCommon49
section UnitZTilt64
namespace ProximityPrize.SubmissionBinaryLower.u9Q
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (VJ)
open ubY ubY.Mt ubY.Ra
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (AOD)
open udj (regular three)
open ucg (count ueQ)
open ucB (KT iV)
open ubx (Tg udz)
open udo (AQc)
open uzs
open ueX (ACO)
open BetaKernel.Table.DzU (tax yY BW8 u0L)
open ucV ucT.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Qc Sv
theorem SOn {Kc Kl:I->K} {q:ℕ} (p:Yf) (Ov:p.Ov=0)
  {f:Model Kc Kl q} {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az)
  (Kw:∀ i,f.k i<=3) (BAu:ACO<=Az.card) (g W:ℕ)
  (low:(p.Aap:ℤ)*g<=(p.Aap:ℤ)*VJ f.WF f.k Az)
  (width:(W:ℤ)=2*(((p.base:ℤ)+3*p.Aap)*ACO+(∑ i,(ATl p f i:ℤ))+
    ((p.b:ℤ)+2*p.Aap)*(three f).card+(p.Aap:ℤ)*((g:ℤ)+1048574-f.WF))-1):
  W<∑ i,if i∈Az then 2*ABd p f i else 2*ATl p f i:=by
 have charge:=uld.uz9 d Kw
 rw[charge] at low
 let k:ℤ:=p.Aap
 let a:ℤ:=(p.base:ℤ)+3*k
 let b:ℤ:=(p.b:ℤ)+2*k
 have split (i:I):
    ((if i∈Az then 2*ABd p f i else 2*ATl p f i:ℕ):ℤ)=
    2*(ATl p f i:ℤ)+(if i∈Az then 2*a-2*k*(2*(f.k i:ℤ)-1) else 0)+
    (if i∈three f then 2*b else 0):=by
  by_cases h:i∈Az
  . have ht:i∈three f↔f.k i=3:=by simp[three]
    have hi:=Kw i
    simp only [ht]
    unfold uoj.ABd a b k
    interval_cases v:f.k i<;>norm_num[h,Ov]<;>ring
  have neg:i∉three f:=fun e=>h (uld.upI d e)
  simp[h,neg]
 have eq:((∑ i,if i∈Az then 2*ABd p f i else 2*ATl p f i:ℕ):ℤ)=
    2*(∑ i,(ATl p f i:ℤ))+
     ((Az.card:ℤ)*(2*a)-2*k*(∑ i∈Az,(2*(f.k i:ℤ)-1)))+(three f).card*(2*b):=by
  rw[Nat.cast_sum]
  simp only [split,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum]
 have agree:((ACO:ℤ)*a)<=(Az.card:ℤ)*a:=
  mul_le_mul_of_nonneg_right (by exact_mod_cast BAu) (by unfold a k;positivity)
 suffices h:(W:ℤ)<((∑ i,if i∈Az then 2*ABd p f i else 2*ATl p f i:ℕ):ℤ) by exact_mod_cast h
 rw[eq,width]
 dsimp only [a,b,k] at agree ⊢
 linarith only [low,agree]
end ProximityPrize.SubmissionBinaryLower.u9Q
end UnitZTilt64
