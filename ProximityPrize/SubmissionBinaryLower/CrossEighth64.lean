import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u52
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 60000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem K8:PU 1048575 1832 11151 1833=![1680861,2052891568,0,2152609749469816,2958223948208894638,0,0,0]:=
 AGC (by decide+kernel)
private theorem K9:PU 1048575 1832 11151 11151=![18756096,112896781900,0,118380726417699100,887000950904020588930,0,0,0]:=AGB K8 (by decide+kernel)
private theorem Kj:PU 1048575 1832 11151 11152=![18757928,112917210532,0,118402147368821304,887239815929984285734,0,0,0]:=AG9 K9 (by decide+kernel)
theorem ufc:PU 1048575 1832 11151 12984=![20436040,132655443256,1025605812,139099162697855176,1131009649911920971248,12977416047879978842,12376241524864,939711115252]:=AI6 Kj (by decide+kernel)
private theorem K7:PU 1048575 1831 11147 1832=![1679028,2049533512,0,2149088577578644,2951773161304267534,0,0,0]:=
 AGC (by decide+kernel)
private theorem K2:PU 1048575 1831 11147 11148=![18741282,112775033174,0,118253063769431156,885802378727387150984,0,0,0]:=AGB K7 (by decide+kernel)
private theorem K5:PU 1048575 1831 11147 12978=![20417562,132484454034,1023927700,138919867701526536,1129126592867089087014,12951350708634735170,12351383653640,937661581740]:=AI6 K2 (by decide+kernel)
theorem ufa:PU 1048575 1831 11147 12979=![20417562,132484454034,1023927700,138919867701526536,1129126592867089087014,12951350708634735170,12351383653640,937661581740]:=AG9 K5 (by decide+kernel)
def BL9 (q:ℕ):AQc:=
 ⟨true,1844,10871635968,117,74,428011,18972655543,(if q=1 then 29842194359 else 50199147430),0,0⟩
theorem B1K (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 3742 18479 19874855759 506285296 q (312832773*q)
   (5936200000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem MqI:Qc 3742 1832=20408399725/\Sv 3742 1832=64487503741676:=
 ubt.O3 (by decide+kernel)
theorem MqG:Qc 3741 1831=20387541817/\Sv 3741 1831=64400262707426:=
 ubt.O3 (by decide+kernel)
theorem MqH:Qc 3742 1831=20399571567/\Sv 3742 1831=64451542069608:=
 ubt.O3 (by decide+kernel)
theorem MqP:Qc 4354 1832=28461539119/\Sv 4354 1832=101312690596832:=
 ubt.O3 (by decide+kernel)
theorem MqO:Qc 4352 1831=28420337432/\Sv 4352 1831=101117811900478:=
 ubt.O3 (by decide+kernel)
theorem MqW:Qc 4536 1832=31121237888/\Sv 4536 1832=114494032598478:=
 ubt.O3 (by decide+kernel)
theorem MqV:Qc 4534 1831=31077418131/\Sv 4534 1831=114280109988144:=
 ubt.O3 (by decide+kernel)
theorem MqY:Qc 4662 1832=33033683465/\Sv 4662 1832=124262083344036:=
 ubt.O3 (by decide+kernel)
theorem MqX:Qc 4659 1831=32972620006/\Sv 4659 1831=123954812710394:=
 ubt.O3 (by decide+kernel)
end
section
private theorem CWV (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (k i)=VJ wf k Az:=by
 classical
 have ACa:(∑ i∈Az,ucU.charge (k i))=
   (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card+
    5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0)+
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold VJ
 rw[ACa]
 ring
noncomputable def AH6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i:I=>f.k i=2/\yY f i
private theorem ue9 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (AH6 f).card=(uc1.BO0 f).card:=rfl
private theorem ud4 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (AH6 f).card=VF f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (yY f)
 have s:B.filter (fun i=>¬yY f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (yY f)=AH6 f:=by unfold B AH6;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:VF f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 612,((1832:ℤ)+2*i+1))=1495728:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 612,((1832:ℤ)+2*i+1)*(2*(i:ℤ)+12983+5*i+1))=22886570382:=by
 decide+kernel
noncomputable def upz {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if i∈oX f then 1 else 2
private theorem uoc {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):oX f ⊆ AH6 f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem G3E {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {z:K} {p:K[X]} {a:Finset I}
    (d:yK f z p a):ucl.urW d.D=oX f:=by
 ext i
 rw[ukj,ucl.urW,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,d.CiL i,d.Dmo i 3 (.inl rfl),d.Dmo i 5 (.inr rfl)]
theorem JsG {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
    ((oX f).card:ℤ)<=(VF f:ℤ):=by
 rw[<-ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uoc f))
private theorem Bcj {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(AH6 f) 1832 12983 T H (fun _=>612)):ℤ) -
   Fintype.card (ud7 ↥(AH6 f) 1832 12983 T H (fun _=>612) (fun i=>upz f i))<=
   (VF f:ℤ)*(2991456*((T:ℤ)+1)+22886570382*H) -
    ((oX f).card:ℤ)*1495728*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=1/\one=1\/db=2/\one=0):
   (∑ i:Fin 612,(((ugH 1832 12983 T H i.val).card:ℤ)-(ugN 1832 12983 T H db i.val).card))<=
    2991456*((T:ℤ)+1)+22886570382*H-1495728*(one*((T:ℤ)+1)):=by
  have ACa:(∑ i∈Finset.range 612,((1832:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12983+5*(i:ℤ)+1)*H))=
    2991456*((T:ℤ)+1)+22886570382*H:=by
   have A4x:(∑ i∈Finset.range 612,((1832:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12983+5*(i:ℤ)+1)*H))=
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 612,((1832:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 612,((1832:ℤ)+2*i+1)*(2*(i:ℤ)+12983+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uf7];ring
  rw[<-ACa,<-ufr,<-Fin.sum_univ_eq_sum_range,<-Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,<-Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=12983+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1832:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0<=((1832:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>norm_num<;>nlinarith only[nn,nt]
 have jJ (i:↥(AH6 f)):
    (∑ j:Fin 612,(((ugH 1832 12983 T H j.val).card:ℤ)-(ugN 1832 12983 T H (upz f i) j.val).card))<=
    2991456*((T:ℤ)+1)+22886570382*H-1495728*((if i.val∈oX f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold upz
  split<;>simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>jJ i
 have cnt:(∑ i:↥(AH6 f),if i.val∈oX f then (1:ℤ) else 0)=((oX f).card:ℤ):=by
  have eq:(AH6 f).filter (·∈oX f)=oX f:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr (uoc f))
  rw[<-Finset.attach_eq_univ]
  simpa only[<-Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach (AH6 f) (fun i=>if i∈oX f then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,<-Finset.mul_sum,<-Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,ud4,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
   Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
noncomputable def weight {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 2*(3742*A+794*(regular f).card+920*(three f).card+612*(AH6 f).card)-1
noncomputable def lH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 3742+(if i∈regular f then 794 else 0)+(if i∈three f then 920 else 0)+(if i∈AH6 f then 612 else 0)
noncomputable def AOV {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 (if i∈regular f then 794 else 0)+(if i∈AH6 f then 612 else 0)
def AA7 (n₀ LG Lc E:ℤ):ℤ:=
 (14381600815:ℤ)-1588*(n₀+LG)+252*Lc-364*E
def tW (q T H m k:ℕ):ℤ:=
 (Qc m 1832:ℤ)*(T+1)-q*(Sv m 1832) -
  ((Qc (m-k) 1831:ℤ)*((T:ℤ)-H+1)-q*(Sv (m-k) 1831))
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=312755829*q
 (W+1)*((T+1)*20436040-q*132655443256-h*1025605812) -
  (T+1)*139099162697855176+q*1131009649911920971248+h*12977416047879978842 -
  MW*((T+1)*1025605812-q*12376241524864-h*939711115252)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=312755829*q
 (W-WF+2)*((T-H+1)*20417562-q*132484454034-h*1023927700) -
  (T-H+1)*138919867701526536+q*1129126592867089087014+h*12951350708634735170 -
  MW*((T-H+1)*1023927700-q*12351383653640-h*937661581740)
def Baw (q H:ℕ) (n₀ LG Lc ABk nX:ℤ):ℤ:=
 let T:ℕ:=312755829*q
 n₀*tW q T H 3742 0+
 LG*tW q T H 3742 1+
 nX*tW q T H 4354 2+
 ABk*tW q T H 4536 2+
 Lc*tW q T H 4662 3+
 ABk*(AEF 4536 1832 794 11151)*((T:ℤ)+1832*H+1)+
 nX*(2991456*((T:ℤ)+1)+22886570382*H)
def ACW (q H h:ℕ) (t n₀ LG Lc E MW N:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*(Baw q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E-N*1495728*((312755829:ℤ)*q+1))
def udx (q:ℕ) (t n₀ LG Lc E MW N:ℤ):Prop:=
 1048575*(11151+1832)+1832*MW<=AA7 n₀ LG Lc E/\
 1048575*(11151+1832-5)+1831*MW<=AA7 n₀ LG Lc E-(t+5242874)/\
 0<ACW q (5*q) 0 t n₀ LG Lc E MW N/\
 0<ACW q (42*q) 0 t n₀ LG Lc E MW N/\
 0<ACW q (42*q) (37*q) t n₀ LG Lc E MW N
attribute [local irreducible] Qc Sv in
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (small:0<=N) (sub:N<=E)
  (row:292537*1000000<=1000000*t+2355321*n₀+1177491*LG-1093916*Lc-82106*MW+146691*N):
  udx q t n₀ LG Lc E MW N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7
  linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk,small,sub,row]
 .unfold AA7
  linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk,small,sub,row]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[ACW,AA7,AgX,AgV,Baw,
    tW,AEF,uf4.Epj,
    MqI.1,MqI.2,
    MqG.1,MqG.2,
    MqH.1,MqH.2,
    MqP.1,MqP.2,
    MqO.1,MqO.2,
    MqW.1,MqW.2,
    MqV.1,MqV.2,
    MqY.1,MqY.2,
    MqX.1,MqX.2]<;>
   linarith only[small,sub,row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N:ℤ) (pass:udx q t n₀ LG Lc E MW N):
  0<ACW q H h t n₀ LG Lc E MW N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<ACW q (5*q) 0 t n₀ LG Lc E MW N:=c0
 have p1:0<ACW q (42*q) 0 t n₀ LG Lc E MW N:=c1
 have p2:0<ACW q (42*q) (37*q) t n₀ LG Lc E MW N:=c2
 have eq:37*(q:ℤ)*ACW q H h t n₀ LG Lc E MW N=
   (42*(q:ℤ)-H)*ACW q (5*q) 0 t n₀ LG Lc E MW N+
   ((H:ℤ)-5*q-h)*ACW q (42*q) 0 t n₀ LG Lc E MW N+
   (h:ℤ)*ACW q (42*q) (37*q) t n₀ LG Lc E MW N:=by
  unfold ACW AgX AgV Baw tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ LG Lc E:ℕ) (part:n₀+LG+Lc+nr+E=2097152):
  ((2*(3742*1476660+794*nr+920*Lc+612*E)-1:ℕ):ℤ)=
   AA7 n₀ LG Lc E:=by
 have pos:1<=2*(3742*1476660+794*nr+920*Lc+612*E):=by omega
 zify [pos];unfold AA7;omega
private theorem ugs {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Az:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az):
  weight f<∑ i:I,if i∈Az then 2*lH f i else 2*AOV f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*lH f i else 2*AOV f i)=
    (if i∈Az then 2*3742 else 0)+
    (if i∈regular f then 2*794 else 0)+
    (if i∈three f then 2*920 else 0)+
    (if i∈AH6 f then 2*612 else 0):=by
  by_cases hA:i∈Az
  .by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈AH6 f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,lH]
  .have nt:i ∉ three f:=fun ht=>hA (ACC ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈AH6 f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,AOV]
 have ACa (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,ACa]
 unfold weight;have hA:A=1476660:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476660<=a)=>
  (by omega:2*(3742*1476660+794*r+920*t+612*e)-1<
   a*(2*3742)+r*(2*794)+t*(2*920)+e*(2*612)))
  Az.card (regular f).card (three f).card (AH6 f).card many
private theorem BfO (k r t e l:ℕ) (hk:k<=3)
  (eq:ALw (3742+r+t+e) k 1832<=l+2*r):
  (2*3742:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1832*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[ALw] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5671550) (h2:ne+3*nt<=289412)
  (h3:w+2*794*nr<=2*(3742*1476660+794*nr+920*nt+612*ne)-1+1832*(wf-1048574)):
  w<=19874855759:=by
 have up:wf-1048574<=4622976:=Nat.sub_le_sub_right h1 1048574
 have aux:∀ (y v z:ℕ),0<z->y<=z-1+v->y+1<=z+v:=by intros;omega
 have step:=aux _ _ (2*(3742*1476660+794*nr+920*nt+612*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,up,Nat.zero_le nt]
private theorem ufw {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  (hi:f.WF<=5671550) (charge:(AH6 f).card+3*(three f).card<=289412)
  (wt:Vi Q wY+2*794*(regular f).card<=weight f+1832*(f.WF-(wY-1))):
  Vi Q wY<=19874855759:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az) (BBB:(AH6 f).card<=289412)
  (wt:Vi Q wY+2*794*(regular f).card<=weight f+1832*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 1832<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 1588 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(3742:ℤ)*((Az.card:ℤ)-(A:ℤ))<=506285296:=by
 classical
 have site (i:I):
   (7484:ℤ)+(if i∈three f then (1840:ℤ) else 0)+(if i∈AH6 f then (1224:ℤ) else 0)+1832*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 794 else 0) (if i∈three f then 920 else 0)
   (if i∈AH6 f then 612 else 0)
   (YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) (US i)
   (by simpa only [lH,mul_ite,mul_zero] using A0b i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have A0e:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ACC,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A0e
 simp only[nsmul_eq_mul] at A0e
 have cg:VJ f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (f.k i):=
  (CWV f.WF f.k Az).symm
 have B6E:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (US i)]
 rw[B6E] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(Vi Q wY:ℤ)+1588*((regular f).card:ℤ)<=
   2*(3742*1476660+794*((regular f).card:ℤ)+920*((three f).card:ℤ)+612*((AH6 f).card:ℤ))-1+1832*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(3742*1476660+794*(regular f).card+920*(three f).card+612*(AH6 f).card):=
   (fun r t e=>(by omega:1<=2*(3742*1476660+794*r+920*t+612*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3742*1476660+794*((regular f).card:ℤ)+920*((three f).card:ℤ)+612*((AH6 f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:((AH6 f).card:ℤ)<=289412:=by exact_mod_cast BBB
 have Bx5:(0:ℤ)<=((Az ∩ AH6 f).card:ℤ):=by positivity
 change _-_+2*(3742:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(506285296:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
private theorem ugm {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  (∑ i:I,tW q T H (lH f i) (f.k i))=
   (count f.k 0:ℤ)*tW q T H 3742 0+
   (count f.k 1:ℤ)*tW q T H 3742 1+
   (VF f:ℤ)*tW q T H 4354 2+
   ((regular f).card:ℤ)*tW q T H 4536 2+
   (count f.k 3:ℤ)*tW q T H 4662 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=AH6 f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   tW q T H (lH f i) (f.k i)=
   (if i∈s0 then tW q T H 3742 0 else 0)+
   (if i∈s1 then tW q T H 3742 1 else 0)+
   (if i∈s2e then tW q T H 4354 2 else 0)+
   (if i∈s2r then tW q T H 4536 2 else 0)+
   (if i∈s3 then tW q T H 4662 3 else 0):=by
  intro i;have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ AH6 f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,lH]
  .have nt:=notthree (by decide)
   by_cases hex:yY f i
   .have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈AH6 f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,lH]
   .have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ AH6 f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,lH]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈regular f):f.k i=2/\
  yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\lH f i=4536/\AOV f i=794:=by
 have AQS:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (AQS.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ AH6 f:=fun he=>AQS.2 (Finset.mem_filter.mp he).2.2
 refine ⟨AQS.1,AQS.2,?_,?_⟩
 .simp[lH,h,nt,ne]
 .simp[AOV,h,ne]
private theorem BK2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈AH6 f):f.k i=2/\yY f i/\AOV f i=612:=by
 have AQS:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 AQS.2
 exact ⟨AQS.1,AQS.2,by simp[AOV,nr,h]⟩
private theorem EWg {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (i:I) (hi:i∈AH6 f):
  ∃ L:AEG K,L≠0/\Bounds L 0 2 H/\
   (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=(Polynomial.X:AEG K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=BK2 f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem B09 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  lH f i<=6068:=by
 unfold lH;split_ifs<;>omega
private theorem ugn {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (US:∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+VF f=2097152/\
  (three f).card=count f.k 3:=by
 classical
 have Bzs:=ucg.Cib (Finset.univ:Finset I) f.k US (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.AsL,mul_one] at Bzs
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at Bzs
 have Ctr:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:VF f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ Bzs Ctr hec
private theorem B89 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] AH6 regular three count VF
private theorem DPz {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=312755829*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5671550):
  wf<=2*(3742*1476660+794*r+920*t+612*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(11151+1832)+h*1832<=312755829*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(11151+1832-5)+h*1831<=312755829*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem CiO {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=6068):
  q*(1832+2*pd)<=312755829*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=6068):
  q*(1831+2*(pd-k))<=312755829*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=312755829*q+1832*H):d<=312832773*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {AT4 B1v:ℕ} (h:AT4=B1v) (w s q T J d h₀:ℕ):
  Fintype.card (AJh w AT4 s q T J d h₀)=
  Fintype.card (AJh w B1v s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J T:ℕ)
  (oY:∀j,a j=b):
  (∑j,Fintype.card (ubo.ATL (a j) s v J T))=
  n*Fintype.card (ubo.ATL b s v J T):=by
 simp only[oY,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=312755829*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=DPz hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 have BBB:(AH6 f).card<=289412:=by
  have hc:=Wv.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain ⟨part,h3⟩:=ugn f US
 have A1n:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f):=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have BXQ:1048575*(11151+1832)+1832*d.natDegree<=weight f:=by
  have:=pass.1;rw[<-A1n] at this;exact_mod_cast this
 have BSF:f.WF<=weight f:=by
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have Bfk:1048575*(11151+1832-5)+1831*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<-A1n] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[this]
 have sr:q*(11151+1832)+h*1832<=T+1:=ugw hq height AYG
 have cr:q*(11151+1832-5)+h*1831<=T-H+1:=ugv hq height AYG
 have A15:AhM 1048575 (weight f) 1832 q T 11151 d.natDegree h 1<=
   2*(Fintype.card (AJh wY (weight f) 1832 q T 11151 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 1832 q T 11151 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
 have ByK:2*(Fintype.card (AJh wY (weight f-f.WF) 1831 q (T-H) 11147 d.natDegree h):ℤ)<=
   AhM 1048575 (weight f-f.WF) 1831 q (T-H) 11147 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 1831 q (T-H) 11147 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
 have se:AhM 1048575 (weight f) 1832 q T 11151 d.natDegree h 1=AgX q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[AgX,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:AhM 1048575 (weight f-f.WF) 1831 q (T-H) 11147 d.natDegree h 2=AgV q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub BSF,Nat.cast_sub hT]
  dsimp only[AgV,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height AYG _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 1832 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 1831 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(1832+2*lH f i)<=T+1:=ugp hq hd
  have r2:q*(1831+2*(lH f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (lH f i) 1832 q T r1
  have b:=udb (lH f i-f.k i) 1831 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:AhM 1048575 (weight f-f.WF) 1831 q (T-H) 11147 d.natDegree h 2+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((regular f).card:ℤ)*(AEF 4536 1832 794 11151)*((T:ℤ)+1832*H+1)+
    (VF f:ℤ)*(2991456*((T:ℤ)+1)+22886570382*H)-
    ((oX f).card:ℤ)*1495728*((T:ℤ)+1))<
   AhM 1048575 (weight f) 1832 q T 11151 d.natDegree h 1:=by
  rw[se,ce,ugm f T H US]
  unfold ACW Baw at pos;rw[<-A1n,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ATL 4536 1832 794 11151 (T+1832*H)):ℤ)=
   (AEF 4536 1832 794 11151:ℤ)*((T:ℤ)+1832*H+1):=by
  rw[ubo.CRD 4536 1832 794 11151 _ (by decide) (by decide)]
  norm_num[uf4.Epj,AEF]
 have td:=Bcj f T H hT
 have Bco:
   (∑ i,Fintype.card (sS (lH f i) 1832 q T))+
    (regular f).card*Fintype.card (ubo.ATL 4536 1832 794 11151 (T+1832*H))+
    Fintype.card (ud2 ↥(AH6 f) 1832 12983 T H (fun _=>612))+
    Fintype.card (AJh wY (weight f-f.WF) 1831 q (T-H) 11147 d.natDegree h)<
   Fintype.card (AJh wY (weight f) 1832 q T 11151 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 1831 q (T-H)))+
    Fintype.card (ud7 ↥(AH6 f) 1832 12983 T H (fun _=>612) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[A15,ByK,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(AH6 f)->I:=Subtype.val
 have emem (i:↥(AH6 f)):e i∈AH6 f:=i.property
 have eonto (i:I) (hi:i∈AH6 f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(AH6 f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 (upz f (e i)) H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  unfold upz
  split
  .rename_i hi
   exact uxN f le_rfl _ hi
  exact ⟨3,by decide,EWg f le_rfl (e i) (emem i)⟩
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have Bcn:
   (∑ i,Fintype.card (sS (lH f i) 1832 q T))+
    (∑ j,Fintype.card (ubo.ATL (lH f (r j)) 1832 794 11151 (T+1832*H)))+
    Fintype.card (ud2 ↥(AH6 f) 1832 12983 T H (fun _=>612))+
    Fintype.card (AJh wY (weight f-AAE wY f.F) 1831 q (T-UT q f.F) 11147 d.natDegree h)<
   Fintype.card (AJh wY (weight f) 1832 q T 11151 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 1831 q (T-H)))+
    Fintype.card (ud7 ↥(AH6 f) 1832 12983 T H (fun _=>612) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (ubo.ATL (lH f (r j)) 1832 794 11151 (T+1832*H)))=
    (regular f).card*Fintype.card (ubo.ATL 4536 1832 794 11151 (T+1832*H)):=by
   exact ugx (fun j=>lH f (r j)) _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (AJh wY (weight f-AAE wY f.F) 1831 q (T-UT q f.F) 11147 d.natDegree h)=
    Fintype.card (AJh wY (weight f-f.WF) 1831 q (T-H) 11147 d.natDegree h):=
   ugk (congrArg (weight f -·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\(794:ℕ)=794:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,r j=i/\794=AOV f i)\/(∃ j,e j=i/\612=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈AH6 f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  .simp[AOV,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=uti
  (J:=11151) (JB:=12983) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) 794 f.k (lH f) (AOV f)
  (fun _=>794) (fun _=>612) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun i=>upz f (e i)) (fun i=>by unfold upz;split<;>decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1) Bcn
 have ByS:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 rw[Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=312832773*q:=fun j a=>
  ugt hq height (sc j a)
 have Bc0:(AH6 f).card+3*(three f).card<=289412:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.ACC f).card:=by unfold count uc1.ACC;rfl
  rw[he]
  have ch:=Wv.charge
  unfold uc1.charge at ch
  omega
 have qw:Vi Q wY<=19874855759:=ufw hi Bc0 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root SP
   (ugs f (Az z) many (ACC z hzS))
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(3742:ℤ)*((Az z).card-(A:ℤ))<=506285296:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv US (ACC z hzS) BBB wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 3742 18479 (312832773*q) 19874855759 506285296
   (BL9 q) (B1K q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
end
end ProximityPrize.SubmissionBinaryLower.u52
namespace ProximityPrize.SubmissionBinaryLower.uAC4
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 60000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem L7:PU 1048575 1652 11309 1653=![1367031,1505556808,0,1578688477170196,1956389695333165393,0,0,0]:=
 AGC (by decide+kernel)
private theorem L5:PU 1048575 1652 11309 11309=![17323571,104911916692,0,110007999116421384,834634988973298148449,0,0,0]:=AGB L7 (by decide+kernel)
private theorem L6:PU 1048575 1652 11309 11310=![17325223,104930599160,0,110027589083940758,834856531915974749015,0,0,0]:=AG9 L5 (by decide+kernel)
theorem ufc:PU 1048575 1652 11309 12962=![18689775,121114413030,752095302,126997530209849130,1036339796955392856810,9570200846520328847,9126864342820,621418572502]:=AI6 L6 (by decide+kernel)
private theorem K6:PU 1048575 1651 11305 1652=![1365378,1502826052,0,1575825076062874,1951659356703869449,0,0,0]:=
 AGC (by decide+kernel)
private theorem K3:PU 1048575 1651 11305 11306=![17308959,104793317974,0,109883639485732597,833466901823938704541,0,0,0]:=AGB K6 (by decide+kernel)
private theorem K4:PU 1048575 1651 11305 12956=![18671859,120951633224,750730750,126826843398902747,1034559116980991495266,9549294918664244975,9106926875200,619915746450]:=AI6 K3 (by decide+kernel)
theorem ufa:PU 1048575 1651 11305 12957=![18671859,120951633224,750730750,126826843398902747,1034559116980991495266,9549294918664244975,9106926875200,619915746450]:=AG9 K4 (by decide+kernel)
def BL9 (q:ℕ):AQc:=
 ⟨true,1995,10857085817,113,69,428016,20515133143,(if q=1 then 31370121808 else 52483762183),0,0⟩
theorem B1K (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 3766 17917 19169745687 547492304 q (289310529*q)
   (5936200000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem MqL:Qc 3766 1652=19052627083/\Sv 3766 1652=59157601175323:=
 ubt.O3 (by decide+kernel)
theorem MqJ:Qc 3765 1651=19032222895/\Sv 3765 1651=59074402166675:=
 ubt.O3 (by decide+kernel)
theorem MqK:Qc 3766 1651=19043298267/\Sv 3766 1651=59121236734371:=
 ubt.O3 (by decide+kernel)
theorem MqS:Qc 4475 1652=27741086726/\Sv 4475 1652=99041559858775:=
 ubt.O3 (by decide+kernel)
theorem MqR:Qc 4473 1651=27700254505/\Sv 4473 1651=98848826416067:=
 ubt.O3 (by decide+kernel)
theorem MqU:Qc 4510 1652=28213026271/\Sv 4510 1652=101376236611155:=
 ubt.O3 (by decide+kernel)
theorem MqT:Qc 4508 1651=28171706150/\Sv 4508 1651=101180013365137:=
 ubt.O3 (by decide+kernel)
theorem MqD:Qc 4831 1652=32730227188/\Sv 4831 1652=124527910015943:=
 ubt.O3 (by decide+kernel)
theorem MqC:Qc 4828 1651=32669731590/\Sv 4828 1651=124220863956177:=
 ubt.O3 (by decide+kernel)
end
section
private theorem CWV (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (k i)=VJ wf k Az:=by
 classical
 have ACa:(∑ i∈Az,ucU.charge (k i))=
   (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card+
    5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0)+
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold VJ
 rw[ACa]
 ring
noncomputable def AH6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i:I=>f.k i=2/\yY f i
private theorem ue9 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (AH6 f).card=(uc1.BO0 f).card:=rfl
private theorem ud4 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (AH6 f).card=VF f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (yY f)
 have s:B.filter (fun i=>¬yY f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (yY f)=AH6 f:=by unfold B AH6;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:VF f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 709,((1652:ℤ)+2*i+1))=1673949:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 709,((1652:ℤ)+2*i+1)*(2*(i:ℤ)+12961+5*i+1))=26261572700:=by
 decide+kernel
noncomputable def upz {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if i∈oX f then 1 else 2
private theorem uoc {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):oX f ⊆ AH6 f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem G3E {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {z:K} {p:K[X]} {a:Finset I}
    (d:yK f z p a):ucl.urW d.D=oX f:=by
 ext i
 rw[ukj,ucl.urW,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,d.CiL i,d.Dmo i 3 (.inl rfl),d.Dmo i 5 (.inr rfl)]
theorem JsG {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
    ((oX f).card:ℤ)<=(VF f:ℤ):=by
 rw[<-ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uoc f))
private theorem Bcj {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(AH6 f) 1652 12961 T H (fun _=>709)):ℤ) -
   Fintype.card (ud7 ↥(AH6 f) 1652 12961 T H (fun _=>709) (fun i=>upz f i))<=
   (VF f:ℤ)*(3347898*((T:ℤ)+1)+26261572700*H) -
    ((oX f).card:ℤ)*1673949*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=1/\one=1\/db=2/\one=0):
   (∑ i:Fin 709,(((ugH 1652 12961 T H i.val).card:ℤ)-(ugN 1652 12961 T H db i.val).card))<=
    3347898*((T:ℤ)+1)+26261572700*H-1673949*(one*((T:ℤ)+1)):=by
  have ACa:(∑ i∈Finset.range 709,((1652:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12961+5*(i:ℤ)+1)*H))=
    3347898*((T:ℤ)+1)+26261572700*H:=by
   have A4x:(∑ i∈Finset.range 709,((1652:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12961+5*(i:ℤ)+1)*H))=
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 709,((1652:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 709,((1652:ℤ)+2*i+1)*(2*(i:ℤ)+12961+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uf7];ring
  rw[<-ACa,<-ufr,<-Fin.sum_univ_eq_sum_range,<-Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,<-Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=12961+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1652:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0<=((1652:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>norm_num<;>nlinarith only[nn,nt]
 have jJ (i:↥(AH6 f)):
    (∑ j:Fin 709,(((ugH 1652 12961 T H j.val).card:ℤ)-(ugN 1652 12961 T H (upz f i) j.val).card))<=
    3347898*((T:ℤ)+1)+26261572700*H-1673949*((if i.val∈oX f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold upz
  split<;>simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>jJ i
 have cnt:(∑ i:↥(AH6 f),if i.val∈oX f then (1:ℤ) else 0)=((oX f).card:ℤ):=by
  have eq:(AH6 f).filter (·∈oX f)=oX f:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr (uoc f))
  rw[<-Finset.attach_eq_univ]
  simpa only[<-Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach (AH6 f) (fun i=>if i∈oX f then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,<-Finset.mul_sum,<-Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,ud4,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
   Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
noncomputable def weight {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 2*(3766*A+744*(regular f).card+1065*(three f).card+709*(AH6 f).card)-1
noncomputable def lH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 3766+(if i∈regular f then 744 else 0)+(if i∈three f then 1065 else 0)+(if i∈AH6 f then 709 else 0)
noncomputable def AOV {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 (if i∈regular f then 744 else 0)+(if i∈AH6 f then 709 else 0)
def AA7 (n₀ LG Lc E:ℤ):ℤ:=
 (14242765295:ℤ)-1488*(n₀+LG)+642*Lc-70*E
def tW (q T H m k:ℕ):ℤ:=
 (Qc m 1652:ℤ)*(T+1)-q*(Sv m 1652) -
  ((Qc (m-k) 1651:ℤ)*((T:ℤ)-H+1)-q*(Sv (m-k) 1651))
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=289241145*q
 (W+1)*((T+1)*18689775-q*121114413030-h*752095302) -
  (T+1)*126997530209849130+q*1036339796955392856810+h*9570200846520328847 -
  MW*((T+1)*752095302-q*9126864342820-h*621418572502)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=289241145*q
 (W-WF+2)*((T-H+1)*18671859-q*120951633224-h*750730750) -
  (T-H+1)*126826843398902747+q*1034559116980991495266+h*9549294918664244975 -
  MW*((T-H+1)*750730750-q*9106926875200-h*619915746450)
def Baw (q H:ℕ) (n₀ LG Lc ABk nX:ℤ):ℤ:=
 let T:ℕ:=289241145*q
 n₀*tW q T H 3766 0+
 LG*tW q T H 3766 1+
 nX*tW q T H 4475 2+
 ABk*tW q T H 4510 2+
 Lc*tW q T H 4831 3+
 ABk*(AEF 4510 1652 744 11309)*((T:ℤ)+1652*H+1)+
 nX*(3347898*((T:ℤ)+1)+26261572700*H)
def ACW (q H h:ℕ) (t n₀ LG Lc E MW N:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*(Baw q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E-N*1673949*((289241145:ℤ)*q+1))
def udx (q:ℕ) (t n₀ LG Lc E MW N:ℤ):Prop:=
 1048575*(11309+1652)+1652*MW<=AA7 n₀ LG Lc E/\
 1048575*(11309+1652-5)+1651*MW<=AA7 n₀ LG Lc E-(t+5242874)/\
 0<ACW q (5*q) 0 t n₀ LG Lc E MW N/\
 0<ACW q (42*q) 0 t n₀ LG Lc E MW N/\
 0<ACW q (42*q) (37*q) t n₀ LG Lc E MW N
attribute [local irreducible] Qc Sv in
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (small:0<=N) (sub:N<=E)
  (row:297454*1000000<=1000000*t+2370798*n₀+1185232*LG-1062815*Lc-72994*MW+179412*N):
  udx q t n₀ LG Lc E MW N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7
  linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk,small,sub,row]
 .unfold AA7
  linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk,small,sub,row]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[ACW,AA7,AgX,AgV,Baw,
    tW,AEF,uf4.Epj,
    MqL.1,MqL.2,
    MqJ.1,MqJ.2,
    MqK.1,MqK.2,
    MqS.1,MqS.2,
    MqR.1,MqR.2,
    MqU.1,MqU.2,
    MqT.1,MqT.2,
    MqD.1,MqD.2,
    MqC.1,MqC.2]<;>
   linarith only[small,sub,row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N:ℤ) (pass:udx q t n₀ LG Lc E MW N):
  0<ACW q H h t n₀ LG Lc E MW N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<ACW q (5*q) 0 t n₀ LG Lc E MW N:=c0
 have p1:0<ACW q (42*q) 0 t n₀ LG Lc E MW N:=c1
 have p2:0<ACW q (42*q) (37*q) t n₀ LG Lc E MW N:=c2
 have eq:37*(q:ℤ)*ACW q H h t n₀ LG Lc E MW N=
   (42*(q:ℤ)-H)*ACW q (5*q) 0 t n₀ LG Lc E MW N+
   ((H:ℤ)-5*q-h)*ACW q (42*q) 0 t n₀ LG Lc E MW N+
   (h:ℤ)*ACW q (42*q) (37*q) t n₀ LG Lc E MW N:=by
  unfold ACW AgX AgV Baw tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ LG Lc E:ℕ) (part:n₀+LG+Lc+nr+E=2097152):
  ((2*(3766*1476660+744*nr+1065*Lc+709*E)-1:ℕ):ℤ)=
   AA7 n₀ LG Lc E:=by
 have pos:1<=2*(3766*1476660+744*nr+1065*Lc+709*E):=by omega
 zify [pos];unfold AA7;omega
private theorem ugs {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Az:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az):
  weight f<∑ i:I,if i∈Az then 2*lH f i else 2*AOV f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*lH f i else 2*AOV f i)=
    (if i∈Az then 2*3766 else 0)+
    (if i∈regular f then 2*744 else 0)+
    (if i∈three f then 2*1065 else 0)+
    (if i∈AH6 f then 2*709 else 0):=by
  by_cases hA:i∈Az
  .by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈AH6 f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,lH]
  .have nt:i ∉ three f:=fun ht=>hA (ACC ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈AH6 f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,AOV]
 have ACa (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,ACa]
 unfold weight;have hA:A=1476660:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476660<=a)=>
  (by omega:2*(3766*1476660+744*r+1065*t+709*e)-1<
   a*(2*3766)+r*(2*744)+t*(2*1065)+e*(2*709)))
  Az.card (regular f).card (three f).card (AH6 f).card many
private theorem BfO (k r t e l:ℕ) (hk:k<=3)
  (eq:ALw (3766+r+t+e) k 1652<=l+2*r):
  (2*3766:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1652*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[ALw] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5671550) (h2:ne+3*nt<=289412)
  (h3:w+2*744*nr<=2*(3766*1476660+744*nr+1065*nt+709*ne)-1+1652*(wf-1048574)):
  w<=19169745687:=by
 have up:wf-1048574<=4622976:=Nat.sub_le_sub_right h1 1048574
 have aux:∀ (y v z:ℕ),0<z->y<=z-1+v->y+1<=z+v:=by intros;omega
 have step:=aux _ _ (2*(3766*1476660+744*nr+1065*nt+709*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,up,Nat.zero_le nt]
private theorem ufw {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  (hi:f.WF<=5671550) (charge:(AH6 f).card+3*(three f).card<=289412)
  (wt:Vi Q wY+2*744*(regular f).card<=weight f+1652*(f.WF-(wY-1))):
  Vi Q wY<=19169745687:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az) (BBB:(AH6 f).card<=289412)
  (wt:Vi Q wY+2*744*(regular f).card<=weight f+1652*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 1652<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 1488 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(3766:ℤ)*((Az.card:ℤ)-(A:ℤ))<=547492304:=by
 classical
 have site (i:I):
   (7532:ℤ)+(if i∈three f then (2130:ℤ) else 0)+(if i∈AH6 f then (1418:ℤ) else 0)+1652*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 744 else 0) (if i∈three f then 1065 else 0)
   (if i∈AH6 f then 709 else 0)
   (YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) (US i)
   (by simpa only [lH,mul_ite,mul_zero] using A0b i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have A0e:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ACC,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A0e
 simp only[nsmul_eq_mul] at A0e
 have cg:VJ f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (f.k i):=
  (CWV f.WF f.k Az).symm
 have B6E:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (US i)]
 rw[B6E] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(Vi Q wY:ℤ)+1488*((regular f).card:ℤ)<=
   2*(3766*1476660+744*((regular f).card:ℤ)+1065*((three f).card:ℤ)+709*((AH6 f).card:ℤ))-1+1652*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(3766*1476660+744*(regular f).card+1065*(three f).card+709*(AH6 f).card):=
   (fun r t e=>(by omega:1<=2*(3766*1476660+744*r+1065*t+709*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3766*1476660+744*((regular f).card:ℤ)+1065*((three f).card:ℤ)+709*((AH6 f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:((AH6 f).card:ℤ)<=289412:=by exact_mod_cast BBB
 have Bx5:(0:ℤ)<=((Az ∩ AH6 f).card:ℤ):=by positivity
 change _-_+2*(3766:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(547492304:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
private theorem ugm {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  (∑ i:I,tW q T H (lH f i) (f.k i))=
   (count f.k 0:ℤ)*tW q T H 3766 0+
   (count f.k 1:ℤ)*tW q T H 3766 1+
   (VF f:ℤ)*tW q T H 4475 2+
   ((regular f).card:ℤ)*tW q T H 4510 2+
   (count f.k 3:ℤ)*tW q T H 4831 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=AH6 f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   tW q T H (lH f i) (f.k i)=
   (if i∈s0 then tW q T H 3766 0 else 0)+
   (if i∈s1 then tW q T H 3766 1 else 0)+
   (if i∈s2e then tW q T H 4475 2 else 0)+
   (if i∈s2r then tW q T H 4510 2 else 0)+
   (if i∈s3 then tW q T H 4831 3 else 0):=by
  intro i;have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ AH6 f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,lH]
  .have nt:=notthree (by decide)
   by_cases hex:yY f i
   .have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈AH6 f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,lH]
   .have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ AH6 f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,lH]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈regular f):f.k i=2/\
  yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\lH f i=4510/\AOV f i=744:=by
 have AQS:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (AQS.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ AH6 f:=fun he=>AQS.2 (Finset.mem_filter.mp he).2.2
 refine ⟨AQS.1,AQS.2,?_,?_⟩
 .simp[lH,h,nt,ne]
 .simp[AOV,h,ne]
private theorem BK2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈AH6 f):f.k i=2/\yY f i/\AOV f i=709:=by
 have AQS:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 AQS.2
 exact ⟨AQS.1,AQS.2,by simp[AOV,nr,h]⟩
private theorem EWg {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (i:I) (hi:i∈AH6 f):
  ∃ L:AEG K,L≠0/\Bounds L 0 2 H/\
   (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=(Polynomial.X:AEG K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=BK2 f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem B09 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  lH f i<=6284:=by
 unfold lH;split_ifs<;>omega
private theorem ugn {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (US:∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+VF f=2097152/\
  (three f).card=count f.k 3:=by
 classical
 have Bzs:=ucg.Cib (Finset.univ:Finset I) f.k US (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.AsL,mul_one] at Bzs
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at Bzs
 have Ctr:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:VF f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ Bzs Ctr hec
private theorem B89 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] AH6 regular three count VF
private theorem DPz {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=289241145*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5671550):
  wf<=2*(3766*1476660+744*r+1065*t+709*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(11309+1652)+h*1652<=289241145*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(11309+1652-5)+h*1651<=289241145*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem CiO {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=6284):
  q*(1652+2*pd)<=289241145*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=6284):
  q*(1651+2*(pd-k))<=289241145*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=289241145*q+1652*H):d<=289310529*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {AT4 B1v:ℕ} (h:AT4=B1v) (w s q T J d h₀:ℕ):
  Fintype.card (AJh w AT4 s q T J d h₀)=
  Fintype.card (AJh w B1v s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J T:ℕ)
  (oY:∀j,a j=b):
  (∑j,Fintype.card (ubo.ATL (a j) s v J T))=
  n*Fintype.card (ubo.ATL b s v J T):=by
 simp only[oY,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=289241145*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=DPz hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 have BBB:(AH6 f).card<=289412:=by
  have hc:=Wv.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain ⟨part,h3⟩:=ugn f US
 have A1n:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f):=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have BXQ:1048575*(11309+1652)+1652*d.natDegree<=weight f:=by
  have:=pass.1;rw[<-A1n] at this;exact_mod_cast this
 have BSF:f.WF<=weight f:=by
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have Bfk:1048575*(11309+1652-5)+1651*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<-A1n] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[this]
 have sr:q*(11309+1652)+h*1652<=T+1:=ugw hq height AYG
 have cr:q*(11309+1652-5)+h*1651<=T-H+1:=ugv hq height AYG
 have A15:AhM 1048575 (weight f) 1652 q T 11309 d.natDegree h 1<=
   2*(Fintype.card (AJh wY (weight f) 1652 q T 11309 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 1652 q T 11309 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
 have ByK:2*(Fintype.card (AJh wY (weight f-f.WF) 1651 q (T-H) 11305 d.natDegree h):ℤ)<=
   AhM 1048575 (weight f-f.WF) 1651 q (T-H) 11305 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 1651 q (T-H) 11305 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
 have se:AhM 1048575 (weight f) 1652 q T 11309 d.natDegree h 1=AgX q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[AgX,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:AhM 1048575 (weight f-f.WF) 1651 q (T-H) 11305 d.natDegree h 2=AgV q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub BSF,Nat.cast_sub hT]
  dsimp only[AgV,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height AYG _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 1652 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 1651 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(1652+2*lH f i)<=T+1:=ugp hq hd
  have r2:q*(1651+2*(lH f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (lH f i) 1652 q T r1
  have b:=udb (lH f i-f.k i) 1651 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:AhM 1048575 (weight f-f.WF) 1651 q (T-H) 11305 d.natDegree h 2+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((regular f).card:ℤ)*(AEF 4510 1652 744 11309)*((T:ℤ)+1652*H+1)+
    (VF f:ℤ)*(3347898*((T:ℤ)+1)+26261572700*H)-
    ((oX f).card:ℤ)*1673949*((T:ℤ)+1))<
   AhM 1048575 (weight f) 1652 q T 11309 d.natDegree h 1:=by
  rw[se,ce,ugm f T H US]
  unfold ACW Baw at pos;rw[<-A1n,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ATL 4510 1652 744 11309 (T+1652*H)):ℤ)=
   (AEF 4510 1652 744 11309:ℤ)*((T:ℤ)+1652*H+1):=by
  rw[ubo.CRD 4510 1652 744 11309 _ (by decide) (by decide)]
  norm_num[uf4.Epj,AEF]
 have td:=Bcj f T H hT
 have Bco:
   (∑ i,Fintype.card (sS (lH f i) 1652 q T))+
    (regular f).card*Fintype.card (ubo.ATL 4510 1652 744 11309 (T+1652*H))+
    Fintype.card (ud2 ↥(AH6 f) 1652 12961 T H (fun _=>709))+
    Fintype.card (AJh wY (weight f-f.WF) 1651 q (T-H) 11305 d.natDegree h)<
   Fintype.card (AJh wY (weight f) 1652 q T 11309 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 1651 q (T-H)))+
    Fintype.card (ud7 ↥(AH6 f) 1652 12961 T H (fun _=>709) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[A15,ByK,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(AH6 f)->I:=Subtype.val
 have emem (i:↥(AH6 f)):e i∈AH6 f:=i.property
 have eonto (i:I) (hi:i∈AH6 f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(AH6 f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 (upz f (e i)) H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  unfold upz
  split
  .rename_i hi
   exact uxN f le_rfl _ hi
  exact ⟨3,by decide,EWg f le_rfl (e i) (emem i)⟩
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have Bcn:
   (∑ i,Fintype.card (sS (lH f i) 1652 q T))+
    (∑ j,Fintype.card (ubo.ATL (lH f (r j)) 1652 744 11309 (T+1652*H)))+
    Fintype.card (ud2 ↥(AH6 f) 1652 12961 T H (fun _=>709))+
    Fintype.card (AJh wY (weight f-AAE wY f.F) 1651 q (T-UT q f.F) 11305 d.natDegree h)<
   Fintype.card (AJh wY (weight f) 1652 q T 11309 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 1651 q (T-H)))+
    Fintype.card (ud7 ↥(AH6 f) 1652 12961 T H (fun _=>709) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (ubo.ATL (lH f (r j)) 1652 744 11309 (T+1652*H)))=
    (regular f).card*Fintype.card (ubo.ATL 4510 1652 744 11309 (T+1652*H)):=by
   exact ugx (fun j=>lH f (r j)) _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (AJh wY (weight f-AAE wY f.F) 1651 q (T-UT q f.F) 11305 d.natDegree h)=
    Fintype.card (AJh wY (weight f-f.WF) 1651 q (T-H) 11305 d.natDegree h):=
   ugk (congrArg (weight f -·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\(744:ℕ)=744:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,r j=i/\744=AOV f i)\/(∃ j,e j=i/\709=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈AH6 f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  .simp[AOV,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=uti
  (J:=11309) (JB:=12961) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) 744 f.k (lH f) (AOV f)
  (fun _=>744) (fun _=>709) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun i=>upz f (e i)) (fun i=>by unfold upz;split<;>decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1) Bcn
 have ByS:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 rw[Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=289310529*q:=fun j a=>
  ugt hq height (sc j a)
 have Bc0:(AH6 f).card+3*(three f).card<=289412:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.ACC f).card:=by unfold count uc1.ACC;rfl
  rw[he]
  have ch:=Wv.charge
  unfold uc1.charge at ch
  omega
 have qw:Vi Q wY<=19169745687:=ufw hi Bc0 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root SP
   (ugs f (Az z) many (ACC z hzS))
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(3766:ℤ)*((Az z).card-(A:ℤ))<=547492304:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv US (ACC z hzS) BBB wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 3766 17917 (289310529*q) 19169745687 547492304
   (BL9 q) (B1K q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
end
end ProximityPrize.SubmissionBinaryLower.uAC4
