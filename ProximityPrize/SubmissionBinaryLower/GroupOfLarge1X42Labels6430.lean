import ProximityPrize.SubmissionBinaryLower.Ultra1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucK ucz uck udC
open udD (VJ)
open ubx (Tg)
open udH uda
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem uo3 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure EXR {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (Q:Nd (Polynomial K)) (E:Finset K):Prop where
 BO0:E.card<=63210000*q
 nonzero:Q≠0
 degree:Q.natDegree<=16899
 AAq:∀ j a,((Q.coeff j).coeff a).natDegree<=35260136*q
 BfU:Vi Q wY<=
  AWV (f.WF-5242874) (ACq f.k 3)+1734*(f.WF-(wY-1))
 order:∀ i,ALw (depth (f.k i)) (f.k i) 1734<=
  YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)
 roots:∀ (z:K),z∉E->∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY ->
  ABm (ZG f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
  1476660<=Az.card->(∀ i,f.k i=3→i∈Az) ->
  82995<=VJ f.WF f.k Az->triEval Q z P=0
theorem Bx1 {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (LN:Cw6 f.WF f.k)
  (height:UT q f.F<=42*q) (charge:uc1.charge f<289413)
  (Ask:318675+2*ACq f.k 3<=
   f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1):
  ∃ Q E,EXR f Q E:=by
 let H:=UT q f.F
 let T:=35187308*q
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have low:ACq f.k 0+ACq f.k 1<=302740+2*ACq f.k 3:=by
  have short:=LN.2
  change (uc1.BO0 f).card+3*ACq f.k 3<289413 at charge
  omega
 obtain ⟨R,sub,size⟩:=upB.Mvk f charge low
 have reg (i:I) (hi:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub hi)).2.1
 have AKg:=Low35.u24 q H f.WF hq height lo f.k (uo3 f) LN.2 Ask R size reg
 obtain ⟨Q,E,nonzero,degree,Doa,AAq,BfU,order,root⟩:=
  upB.M4G f R sub size depth 1734 182 9963 T
   (AWV (f.WF-5242874) (ACq f.k 3)) (by decide) hT (by decide) AKg
 have AYG:T+1734*H<=35260136*q:=by
  calc
   T+1734*H<=T+1734*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1734 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,E,?_⟩
 constructor
 .omega
 .exact nonzero
 .exact degree.trans (by decide)
 .exact fun j a=>(AAq j a).trans AYG
 .exact BfU
 .exact order
 .intro z hz P Az pd van agree many ACC O1
  exact root z hz P Az pd van agree (CxD f.WF lo hi f.k (uo3 f) Az many ACC O1)
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
open udo (AQc)
def BL9 (q:ℕ):AQc:=⟨true,519,1994045706,570,282,427803,5662824316,(if q=1 then 7654772870 else 12479216031),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 5957 16899 17759681621 143913329 q
   (35260136*q) (199900000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ)
open ubx (A ufs Tg udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ABT {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (height:UT q f.F<=42*q) (charge:uc1.charge f<289413)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (KG:∀ z∈S,ufs Kc Kl (Az z))
  (hl:5242874<=f.WF) (hu:Cw6 f.WF f.k)
  (EG5:f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1<428600)
  (O1:∀ z∈S,82995<=VJ f.WF f.k (Az z)):
  S.card<=200000000000000000*q:=by
 by_cases nonempty:S.Nonempty
 .obtain ⟨AF7,BIn⟩:=nonempty
  let d (z:K) (hz:z∈S):yK f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.Azg
  have onF (z:K) (hz:z∈S):ABm (ZG f.F z) (P z)=0:=by
   rw[<-(d z hz).message,<-(d z hz).AV0]
   unfold ubY.Mt.F
   exact (d z hz).D.A1m
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).ARs ▸ (d z hz).D.A5a
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i:=by
   rw[<-(d z hz).ARs,(d z hz).BR9,(d z hz).message,(d z hz).Atw]
  have ACC (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<-(d z hz).ARs]
   exact (d z hz).BO1 i ((d z hz).orders ▸ h)
  have hv:ACq f.k 3<=96471:=by
   change (uc1.BO0 f).card+3*ACq f.k 3<289413 at charge
   omega
  have Kw:=uo3 f
  have Ask:=u2k f.WF lo f.k Kw (Az AF7) (many AF7 BIn) (ACC AF7 BIn) (O1 AF7 BIn)
  obtain ⟨Q,E,cert⟩:=Bx1 hq f lo hi hl hu height charge Ask
  have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=>by rw[udz];exact agree z hz i) (many z hz) (ACC z hz) (O1 z hz)
  have defBound (z:K) (hz:z∈S):
    (Vi Q wY:ℤ) -
     (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
     2*(5957:ℤ)*((Az z).card-(A:ℤ))<=143913329:=
   AsM f.WF _ lo hi f.k (Az z) _ cert.BfU
    (O1 z hz) (EWN f.k Kw (Az z) (ACC z hz) _ cert.order)
  have AOE:AaN Kc Kl q (S\E) P Az (199900000000000000*q):=
   .lineOrder Q 5957 16899 (35260136*q) 17759681621 143913329 (BL9 q)
    (u1f q hq) cert.nonzero cert.degree cert.AAq
    (EWB f.WF _ _ hi hv cert.BfU) van (fun z hz=>defBound z (back z hz))
  have good:=AOE.card_le hq (fun z hz=>deg z (back z hz)) (fun z hz=>many z (back z hz))
   (fun z hz=>agree z (back z hz)) (fun z hz=>KG z (back z hz))
  have total:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have ZJ:=cert.BO0
  omega
 .rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz ueS ubt
open udH udR
open ucF (MG)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 5029 else if k=1 then 4269 else if k=2 then 3509 else 3778
def AWV (t v:ℕ):ℕ:=10612920679+2058*v-760*t
noncomputable def ACq (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
theorem uoZ (t v:ℕ) (ht:t<=629145):
  (AWV t v:ℤ)=10612920679-760*(t:ℤ)+2058*(v:ℤ):=by
 unfold AWV
 rw[Nat.cast_sub (by omega)]
 push_cast
 ring
private theorem uj1 (w s n:ℕ):
  AiE w s n=
   (PU w s n n 0,PU w s n n 1,
    PU w s n n 3,PU w s n n 4):=by
 have Axc:∀ d∈Finset.range n,
   Bch w s d=
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have C1N:MG n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:BTe s n d=CCi s d:=by
   simp[BTe,CCi,C1N]
  have hch:uqr w s n d=Cws w s d:=by
   simp[uqr,usn,Cws,C1N,hdw,CCi,
    Nat.mul_comm]
  simp[Bch,ukP,hdw,hch]
 have h1:(AiE w s n).1=PU w s n n 0:=by
  unfold AiE PU
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h2:(AiE w s n).2.1=PU w s n n 1:=by
  unfold AiE PU
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h3:(AiE w s n).2.2.1=PU w s n n 3:=by
  unfold AiE PU
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h4:(AiE w s n).2.2.2=PU w s n n 4:=by
  unfold AiE PU
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 ext<;>assumption
private theorem uut:
  Qc 5029 1524=33309538415/\Sv 5029 1524=129495346243355:=
 O3 (by decide+kernel)
private theorem uuu:
  Qc 4269 1524=23418689035/\Sv 4269 1524=79299953487195:=
 O3 (by decide+kernel)
private theorem uuv:
  Qc 3509 1524=15288942055/\Sv 3509 1524=44140853022235:=
 O3 (by decide+kernel)
private theorem uuw:
  Qc 3778 1524=17965090169/\Sv 3778 1524=55034089536767:=
 O3 (by decide+kernel)
private theorem uuH:
  Qc 5029 1523=33290746215/\Sv 5029 1523=129409958049395:=
 O3 (by decide+kernel)
private theorem uuI:
  Qc 4268 1523=23393958718/\Sv 4268 1523=79191973898305:=
 O3 (by decide+kernel)
private theorem uuJ:
  Qc 3507 1523=15261752908/\Sv 3507 1523=44036459027447:=
 O3 (by decide+kernel)
private theorem uuK:
  Qc 3775 1523=17924366274/\Sv 3775 1523=54867173372551:=
 O3 (by decide+kernel)
private def tW (q T H k:ℕ):ℤ:=
 (Qc (depth k) 1524:ℤ)*((T:ℤ)+1)-q*Sv (depth k) 1524 -
  ((Qc (depth k-k) 1523:ℤ)*((T:ℤ)-H+1) -
   q*Sv (depth k-k) 1523)
private def BrZ (q T H:ℕ) (n₀ LG v:ℤ):ℤ:=
 let c:=tW q T H 2
 2097152*c+n₀*(tW q T H 0-c)+LG*(tW q T H 1-c)+
  v*(tW q T H 3-c)
private theorem u2F (q T H:ℕ) (k:I->ℕ) (Kw:∀ i,k i<=3):
  (∑ i,tW q T H (k i))=
   BrZ q T H (ACq k 0) (ACq k 1) (ACq k 3):=by
 let c:=tW q T H 2
 have term (i:I):
   tW q T H (k i)=
   c+(if k i=0 then tW q T H 0-c else 0)+
    (if k i=1 then tW q T H 1-c else 0)+
    (if k i=3 then tW q T H 3-c else 0):=by
  have hk:=Kw i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  ACq,BrZ,c]
 rfl
namespace Low35
private theorem u3A:
  PU 1048575 1524 9884 1524=
   ![1162050,1179868100,0,1237179603023450,1413477696454291625,0,0,0]:=
 AGC (by decide+kernel)
private theorem u3B:
  PU 1048575 1524 9884 9884=
   ![13906870,73869946880,0,77458169251394270,513973011850078044905,0,0,0]:=AGB u3A (by decide+kernel)
private theorem ufc:
  AiE 1048575 1524 9884=
   (13906870,73869946880,77458169251394270,513973011850078044905):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  PU 1048575 1523 9879 1523=
   ![1160526,1177547048,0,1234745807083076,1409771025237102023,0,0,0]:=
 AGC (by decide+kernel)
private theorem u1o:
  PU 1048575 1523 9879 9879=
   ![13890892,73746996342,0,77329246409546964,512856941053620785589,0,0,0]:=AGB u1n (by decide+kernel)
private theorem ufa:
  AiE 1048575 1523 9879=
   (13890892,73746996342,77329246409546964,512856941053620785589):=by
 rw[uj1,u1o];rfl
private def Bxp (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*13906870-q*73869946880) -
  (((T:ℤ)+1)*77458169251394270-q*513973011850078044905)
private def Bxo (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*13890892-q*73746996342) -
  (((T:ℤ)-H+1)*77329246409546964-q*512856941053620785589)
private def Bc5 (q H:ℕ) (W WF n₀ LG v:ℤ):ℤ:=
 let T:=23245413*q
 Bxp q T W-Bxo q T H W WF-2*BrZ q T H n₀ LG v
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ LG v:ℕ) (DQm:t<=327109) (lower:0<=t) (O1:328580+2*v<=t+4*n₀+2*LG):
  0<Bc5 q ((if upper then 42 else 0)*q)
   (10612920679-760*(t:ℤ)+2058*(v:ℤ)) ((t:ℤ)+5242874) n₀ LG v:=by
 have BY0:(t:ℤ)<=327109:=by exact_mod_cast DQm
 have hl:(0:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:328580+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(LG:ℤ):=by
  exact_mod_cast O1
 have Cya:0<=(n₀:ℤ):=by positivity
 have DFi:0<=(LG:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[Bc5,Bxp,Bxo,BrZ,tW,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[hl,BY0,hg,Cya,DFi,hv]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ LG v:ℕ) (ht:t<=629145) (DQm:t<=327109) (lower:0<=t) (O1:328580+2*v<=t+4*n₀+2*LG):
  0<Bc5 q H (AWV t v) (t+5242874:ℕ) n₀ LG v:=by
 let M:=fun H=>Bc5 q H (AWV t v) (t+5242874:ℕ) n₀ LG v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ LG v DQm lower O1
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ LG v DQm lower O1
 have eq:(42*(q:ℤ))*M H=
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M Bc5 Bxp Bxo BrZ tW
  push_cast
  ring
 have h₀:0<=42*(q:ℤ)-H:=by omega
 have ACX:0<=(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  .exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  .exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg ACX p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem upv (W q T:ℕ) (hW:1048575*9883<=W) (r:q*9883<=T+1):
  (AUh 1048575 W 1524 q T 9883 1:ℤ)=Bxp q T W:=by
 have h:=ulF 1048575 W 1524 q T 9883 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold Bxp
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF<=W) (hT:H<=T)
  (hW:1048575*9878<=W-WF) (r:q*9878<=T-H+1):
  (AUh 1048575 (W-WF) 1523 q (T-H) 9878 2:ℤ)=
   Bxo q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1523 q (T-H) 9878 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold Bxo
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874<=WF) (hl:5242874<=WF) (hi:WF<5569984) (k:I->ℕ) (Kw:∀ i,k i<=3)
  (O1:328580+2*ACq k 3<=WF-5242874+4*ACq k 0+2*ACq k 1):
  let W:=AWV (WF-5242874) (ACq k 3)
  let T:=23245413*q
  (∑ i,Fintype.card (sS (depth (k i)) 1524 q T))+
    Fintype.card (AMF wY (W-WF) 1523 q (T-H) 9878)<
   Fintype.card (AMF wY W 1524 q T 9883)+
    ∑ i,Fintype.card (sS (depth (k i)-k i) 1523 q (T-H)):=by
 dsimp only
 let W:=AWV (WF-5242874) (ACq k 3)
 let T:=23245413*q
 change (∑ i,Fintype.card (sS (depth (k i)) 1524 q T))+
   Fintype.card (AMF wY (W-WF) 1523 q (T-H) 9878)<
  Fintype.card (AMF wY W 1524 q T 9883)+
   ∑ i,Fintype.card (sS (depth (k i)-k i) 1523 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*9883<=W:=by dsimp[W,AWV];omega
 have hcW:1048575*9878<=W-WF:=by dsimp[W,AWV];omega
 have hWF:WF<=W:=by omega
 have hsT:q*9883<=T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*9878<=T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have AxE (i:I):
   tW q T H (k i)=
    (Fintype.card (sS (depth (k i)) 1524 q T):ℤ) -
     Fintype.card (sS (depth (k i)-k i) 1523 q (T-H)):=by
  have hd:depth (k i)<=5029:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(1524+2*depth (k i))<=T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(1523+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold tW
  zify [hT] at a b
  linarith only[a,b]
 have low:=(uki 1048575 W 1524 q T 9883 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 1523 q (T-H) 9878 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (ACq k 0) (ACq k 1)
  (ACq k 3) (by omega) (by omega) (by omega) O1
 rw[Nat.sub_add_cancel lo] at hp
 change 0<Bc5 q H W WF (ACq k 0) (ACq k 1) (ACq k 3) at hp
 have ASi:(AUh 1048575 (W-WF) 1523 q (T-H) 9878 2:ℤ)+
   2*(∑ i,tW q T H (k i))<(AUh 1048575 W 1524 q T 9883 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,
   u2F q T H k Kw]
  unfold Bc5 at hp
  dsimp only[T]
  linarith only[hp]
 simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
 change (∑ i,Fintype.card (sS (depth (k i)) 1524 q T))+
   Fintype.card (AMF 1048575 (W-WF) 1523 q (T-H) 9878)<
  Fintype.card (AMF 1048575 W 1524 q T 9883)+
   ∑ i,Fintype.card (sS (depth (k i)-k i) 1523 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (VJ)
open ucU (charge)
open uda (ALw)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem uqT (k:I->ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=>k i=j).card:ℤ)*c:=by
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem urF (k:I->ℕ) (Az:Finset I) (ACC:∀ i,k i=3→i∈Az):
  Az.filter (fun i=>k i=3)=Finset.univ.filter (fun i=>k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=>⟨ACC i h,h⟩⟩
theorem upq (WF:ℕ) (k:I->ℕ) (Az:Finset I):
  VJ WF k Az=(WF:ℤ)-1048574 -∑ i∈Az,charge (k i):=by
 have ACa:(∑ i∈Az,charge (k i))=
   (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card+
    5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0)+
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold VJ
 rw[ACa,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem u2k (WF:ℕ) (lo:5242874<=WF) (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (many:1476660<=Az.card) (ACC:∀ i,k i=3→i∈Az)
  (O1:92900<=VJ WF k Az):
  328580+2*ACq k 3<=WF-5242874+4*ACq k 0+2*ACq k 1:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=Kw i
  interval_cases hki:k i<;>norm_num[charge]
 have ACa:(∑ i∈Az,charge (k i))=
   3*(Az.card:ℤ)-4*((Az.filter fun i=>k i=0).card:ℤ) -
    2*((Az.filter fun i=>k i=1).card:ℤ)+2*(ACq k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az ACC,ACq]
  ring
 have count_le (j:ℕ):(Az.filter fun i=>k i=j).card<=ACq k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have ACX:=count_le 1
 rw[upq,ACa] at O1
 omega
theorem Jq0 (WF:ℕ) (lo:5242874<=WF) (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (many:1476660<=Az.card) (ACC:∀ i,k i=3→i∈Az)
  (EG5:WF-5242874+4*ACq k 0+2*ACq k 1<428600):
  VJ WF k Az<=192919:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=Kw i
  interval_cases hki:k i<;>norm_num[charge]
 have ACa:(∑ i∈Az,charge (k i))=
   3*(Az.card:ℤ)-4*((Az.filter fun i=>k i=0).card:ℤ) -
    2*((Az.filter fun i=>k i=1).card:ℤ)+2*(ACq k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az ACC,ACq]
  ring
 have count_le (j:ℕ):(Az.filter fun i=>k i=j).card<=ACq k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have ACX:=count_le 1
 rw[upq,ACa]
 omega
theorem CxD (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (many:1476660<=Az.card) (ACC:∀ i,k i=3→i∈Az)
  (O1:92900<=VJ WF k Az):
  AWV (WF-5242874) (ACq k 3)<∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ)=
   9298-760*charge (k i)+(if k i=3 then 2058 else 0):=by
  have h:=Kw i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have ACa:((∑ i∈Az,2*depth (k i):ℕ):ℤ)=
   9298*(Az.card:ℤ)-760*(∑ i∈Az,charge (k i))+2058*(ACq k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum,uqT,urF k Az ACC,ACq]
  ring
 have hW:=uoZ (WF-5242874) (ACq k 3) (by omega)
 rw[upq] at O1
 omega
theorem EWN (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (ACC:∀ i,k i=3→i∈Az) (ord:I->ℕ)
  (AdN:∀ i,ALw (depth (k i)) (k i) 1524<=ord i):
  9298*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(ACq k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):9298+764*charge (k i)+(if k i=3 then 2058 else 0)<=
   (ord i:ℤ):=by
  have h:(ALw (depth (k i)) (k i) 1524:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast AdN i
  have hk:=Kw i
  interval_cases hki:k i<;>norm_num[charge,depth,ALw] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum,
  uqT,urF k Az ACC] at h
 rw[ACq,mul_comm 9298 (Az.card:ℤ),mul_comm 2058]
 exact h
theorem EWB (WF v W:ℕ) (hi:WF<5872020) (hv:v<=96471)
  (hW:W<=AWV (WF-5242874) v+1524*(WF-(wY-1))):
  W<=17684237977:=by
 change W<=AWV (WF-5242874) v+1524*(WF-1048574) at hW
 unfold AWV at hW
 omega
theorem AsM (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<=AWV (WF-5242874) (ACq k 3)+1524*(WF-(wY-1)))
  (bounded:VJ WF k Az<=192919)
  (AdN:9298*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(ACq k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(4649:ℤ)*((Az.card:ℤ)-1476660)<=
   217994115:=by
 have hg:=bounded
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (ACq k 3) (by omega)
 change W<=_+1524*(WF-1048574) at hW
 omega
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucK ucz uck udC
open udD (VJ)
open ubx (Tg)
open udH uda
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem uo3 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure EXR {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (Q:Nd (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=15980
 AAq:∀ j a,((Q.coeff j).coeff a).natDegree<=23309421*q
 BfU:Vi Q wY<=
  AWV (f.WF-5242874) (ACq f.k 3)+1524*(f.WF-(wY-1))
 order:∀ i,ALw (depth (f.k i)) (f.k i) 1524<=
  YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)
 roots:∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<=wY ->
  ABm (ZG f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
  1476660<=Az.card->(∀ i,f.k i=3→i∈Az) ->
  92900<=VJ f.WF f.k Az->triEval Q z P=0
theorem Bx1 {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (LN:f.WF<5569984)
  (height:UT q f.F<=42*q)
  (Ask:328580+2*ACq f.k 3<=
   f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1):
  ∃ Q,EXR f Q:=by
 let H:=UT q f.F
 let T:=23245413*q
 let W:=AWV (f.WF-5242874) (ACq f.k 3)
 let m:=fun i=>depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have AKg:=Low35.u24 q H f.WF hq height lo hl LN f.k (uo3 f) Ask
 change (∑ i,Fintype.card (sS (m i) 1524 q T))+
   Fintype.card (AMF wY (W-f.WF) 1523 q (T-H) 9878)<
  Fintype.card (AMF wY W 1524 q T 9883)+
   ∑ i,Fintype.card (sS (m i-f.k i) 1523 q (T-H)) at AKg
 have BmV:Fintype.card (Aua Empty 1524 JB T H Empty.elim)=0:=by
  simp only[Aua,Fintype.card_sigma,Fintype.sum_empty]
 have BmU:
   Fintype.card (AyE Empty 1524 JB T H Empty.elim Empty.elim)=0:=by
  simp only[AyE,Fintype.card_sigma,Fintype.sum_empty]
 have AN3:
   (∑ i,Fintype.card (sS (m i) 1524 q T))+
    (∑ r:Empty,Fintype.card (ubo.ATL (m (r.elim:I))
     1524 (r.elim:ℕ) 9883 (T+1524*H)))+
    Fintype.card (Aua Empty 1524 JB T H Empty.elim)+
    Fintype.card (AMF wY (W-AAE wY f.F) 1523 q (T-UT q f.F) 9878)<
   Fintype.card (AMF wY W 1524 q T 9883)+
    (∑ i,Fintype.card (sS (m i-f.k i) 1523 q (T-H)))+
    Fintype.card (AyE Empty 1524 JB T H Empty.elim Empty.elim):=by
  rw[BmV,BmU,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using AKg
 obtain ⟨u,v,proper,total,ABd,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=1524) (q:=q) (T:=T) (H:=H) (J:=9883) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (Tg Kc Kl q) (ubx.ugF Kc Kl q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.BCh
   (urD f.F f.slope (f.degree 0) f.Uu) f.degree f.ord f.ATb
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) AN3
 have FDU:=udj.uq4 f.F (source q T u) 1524 9883
  (f.degree 0) f.Uu.le total
 obtain ⟨Q,E,nonzero,degree,Doa,AAq,BfU,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1524) (q:=q) (T:=T) (H:=H)
   (J:=9883) (by decide) (by decide)
   BinaryIRSProfile.domain (Tg Kc Kl q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=>0) Empty.elim Empty.elim Empty.elim
   (fun _ h=>(Finset.notMem_empty _ h).elim) (fun _ h=>(h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.Uu f.ord
   (fun r=>r.elim) (fun r=>r.elim) u v proper FDU ABd regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 have he:E=∅:=by
  apply Finset.card_eq_zero.mp
  simpa only [Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using Doa
 have AYG:T+1524*H<=23309421*q:=by
  calc
   T+1524*H<=T+1524*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1524 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,?_⟩
 constructor
 .exact nonzero
 .exact degree.trans (by decide)
 .exact fun j a=>(AAq j a).trans AYG
 .simpa only [Nat.mul_zero,zero_mul,Nat.add_zero] using BfU
 .intro i
  simpa only [Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 .intro z P Az pd van agree many ACC O1
  have load:=CxD f.WF lo hi f.k (uo3 f) Az many ACC O1
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact load
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open udo (AQc)
def BL9 (q:ℕ):AQc:=⟨true,793,3493182073,324,179,427906,8565999727,(if q=1 then 12057084648 else 19832251739),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 4649 15980 17684237977 217994115 q
   (23309421*q) (200000000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ)
open ubx (A ufs Tg udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ABT {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (height:UT q f.F<=42*q) (charge:uc1.charge f<289413)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (KG:∀ z∈S,ufs Kc Kl (Az z))
  (hl:5242874<=f.WF) (hu:f.WF<5569984)
  (EG5:f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1<428600)
  (O1:∀ z∈S,92900<=VJ f.WF f.k (Az z)):
  S.card<=200000000000000000*q:=by
 by_cases nonempty:S.Nonempty
 .obtain ⟨AF7,BIn⟩:=nonempty
  let d (z:K) (hz:z∈S):yK f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.Azg
  have onF (z:K) (hz:z∈S):ABm (ZG f.F z) (P z)=0:=by
   rw[<-(d z hz).message,<-(d z hz).AV0]
   unfold ubY.Mt.F
   exact (d z hz).D.A1m
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).ARs ▸ (d z hz).D.A5a
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i:=by
   rw[<-(d z hz).ARs,(d z hz).BR9,(d z hz).message,(d z hz).Atw]
  have ACC (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<-(d z hz).ARs]
   exact (d z hz).BO1 i ((d z hz).orders ▸ h)
  have hv:ACq f.k 3<=96471:=by
   change (uc1.BO0 f).card+3*ACq f.k 3<289413 at charge
   omega
  have Kw:=uo3 f
  have Ask:=u2k f.WF lo f.k Kw (Az AF7) (many AF7 BIn) (ACC AF7 BIn) (O1 AF7 BIn)
  obtain ⟨Q,cert⟩:=Bx1 hq f lo hi hl hu height Ask
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=>by rw[udz];exact agree z hz i) (many z hz) (ACC z hz) (O1 z hz)
  have defBound (z:K) (hz:z∈S):
    (Vi Q wY:ℤ) -
     (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
     2*(4649:ℤ)*((Az z).card-(A:ℤ))<=217994115:=
   AsM f.WF _ lo hi f.k (Az z) _ cert.BfU
    (Jq0 f.WF lo f.k Kw (Az z) (many z hz) (ACC z hz) EG5) (EWN f.k Kw (Az z) (ACC z hz) _ cert.order)
  have AOE:AaN Kc Kl q S P Az (200000000000000000*q):=
   .lineOrder Q 4649 15980 (23309421*q) 17684237977 217994115 (BL9 q)
    (u1f q hq) cert.nonzero cert.degree cert.AAq
    (EWB f.WF _ _ hi hv cert.BfU) van defBound
  exact AOE.card_le hq deg many agree KG
 .rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
