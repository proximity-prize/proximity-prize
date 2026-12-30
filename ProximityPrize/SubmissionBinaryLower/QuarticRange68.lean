import ProximityPrize.SubmissionBinaryLower.Tower67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8800
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64→+*F)
local notation "Low" => (linear η ZN)
local notation "High" => (linear η AHY)
local notation "Whole" => (linear η Ai1)
private theorem small (w:List BF64) {p:F[X]} (hp:p.natDegree<64):
 AUS η 6 w p=0:=by
 rw[<-B4v η 6 w]
 apply B88
 intro j hj _
 rw[coeff_zero]
 apply coeff_eq_zero_of_natDegree_lt
 exact hp.trans_le (show (2:ℕ)^6<=2^j from Nat.pow_le_pow_right (by decide) hj)
private theorem silent (w:List BF64) (hw:w.length=8) (p:F[X]) (n:ℕ) (hn:14<=n):
 AUS η 6 w (p^(2^n))=0:=by
 rw[<-B4v η 6 w]
 apply B88
 intro j _ hj
 rw[coeff_zero]
 exact Cwx p n _ (Nat.not_dvd_of_pos_of_lt (by positivity)
   (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (by omega)))
private theorem BN9 (w:List BF64) (hw:w.length=8) {p Q:F[X]}
 (eq:Q=Low+p^128) (n:ℕ) (hn:7<=n):
 AUS η 6 w (Q^(2^n))=η (dot 6 w (shift n ZN)):=by
 rw[eq,add_pow_char_pow _ _ 2 n,BSA,ujc,ui0,
   <-pow_mul,show 128*2^n=2^(7+n) by rw[pow_add];rfl,silent η w hw p _ (by omega),add_zero]
private theorem measure (w:List BF64) (hw:w.length=8) {p Q:F[X]} {d c a:F}
 (eq:Q=Low+p^128)
 (rel:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512) (j:ℕ):
 AUS η 6 w (Q^(2^j))=η (dot 6 w (shift j Ai1))+
   (d^128)^(2^j)*η (dot 6 w (shift (7+j) ZN))+
   (c^128)^(2^j)*η (dot 6 w (shift (8+j) ZN))+
   (a^128)^(2^j)*η (dot 6 w (shift (9+j) ZN)):=by
 have e:=congrArg (fun x:F[X]=>AUS η 6 w (x^(2^j))) rel
 rw[e]
 simp only [add_pow_char_pow _ _ 2 j,mul_pow,<-map_pow,BSA,BQg]
 rw[ujc,ui0,<-pow_mul Q 128 (2^j),<-pow_mul Q 256 (2^j),<-pow_mul Q 512 (2^j),
   show 128*2^j=2^(7+j) by rw[pow_add];rfl,
   show 256*2^j=2^(8+j) by rw[pow_add];rfl,
   show 512*2^j=2^(9+j) by rw[pow_add];rfl,
   BN9 η w hw eq _ (by omega),BN9 η w hw eq _ (by omega),BN9 η w hw eq _ (by omega)]
private def L9:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923]
private theorem N7:ucw.sq ZN=L9:=by decide+kernel
private theorem Mp:shift 1 ZN=L9:=by
 rw[shift,shift,N7]
private def LI:List BF64:=[0,0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912]
private theorem NL:ucw.sq L9=LI:=by decide+kernel
private theorem Mr:shift 2 ZN=LI:=by
 rw[shift,Mp,NL]
private def LL:List BF64:=[0,0,0,HE 8090118790907838002,HE 4959244458758202839,HE 8853641157121574737,HE 12242529151800618435,HE 1728827783438920413,HE 4512669367666593824,HE 13240499667915595434]
private theorem Nn:ucw.sq LI=LL:=by decide+kernel
private theorem Mx:shift 3 ZN=LL:=by
 rw[shift,Mr,Nn]
private def LP:List BF64:=[0,0,0,0,HE 15421980679815327348,HE 11593156244546491913,HE 15127147055285575873,HE 13514467798652784003,HE 6616145302695307258,HE 7303409578921105435,HE 16394756586811552425]
private theorem Nr:ucw.sq LL=LP:=by decide+kernel
private theorem N0:shift 4 ZN=LP:=by
 rw[shift,Mx,Nr]
private def LR:List BF64:=[0,0,0,0,0,HE 7754372533180802193,HE 13264873530831956743,HE 3101026369605225883,HE 13021247369752489007,HE 13592192480479955076,HE 15684627645196249669,HE 6369380413215208448]
private theorem Nt:ucw.sq LP=LR:=by decide+kernel
private theorem N1:shift 5 ZN=LR:=by
 rw[shift,N0,Nt]
private def Lg:List BF64:=[0,0,0,0,0,0,HE 15776615452011589994,HE 13079965823420167971,HE 3162111720077805102,HE 12007431837923591187,HE 16458379890823481085,HE 7825478973355827276,HE 13655157781928194160]
private theorem Nz:ucw.sq LR=Lg:=by decide+kernel
private theorem N2:shift 6 ZN=Lg:=by
 rw[shift,N1,Nz]
private def Ln:List BF64:=[0,0,0,0,0,0,0,HE 9006642936794939049,HE 17485441863809030196,HE 7756620742453914083,HE 13315640513145187624,HE 645572570188276247,HE 14656641305371851495,HE 17309731772907239581]
private theorem O0:ucw.sq Lg=Ln:=by decide+kernel
private theorem L5:shift 7 ZN=Ln:=by
 rw[shift,N2,O0]
private def Lo:List BF64:=[0,0,0,0,0,0,0,0,HE 14155681268398310042,HE 4768093570961159398,HE 15777439607717336542,HE 11588649885549773853,HE 469314416085789630,HE 2514096946056628260,HE 234580357044431820]
private theorem O2:ucw.sq Ln=Lo:=by decide+kernel
private theorem L6:shift 8 ZN=Lo:=by
 rw[shift,L5,O2]
private def Lq:List BF64:=[0,0,0,0,0,0,0,0,0,HE 8115916673970560366,HE 13000836206234189512,HE 7831200048784138402,HE 17893692436099738556,HE 4674332290050835599,HE 7506195669718952380,HE 4640647560743651991]
private theorem On:ucw.sq Lo=Lq:=by decide+kernel
private theorem L7:shift 9 ZN=Lq:=by
 rw[shift,L6,On]
private def LC:List BF64:=[0,0,0,0,0,0,0,0,0,0,HE 14358293961445368456,HE 16349367852615466417,HE 10265668705890026344,HE 329038158298121174,HE 17677522778796951353,HE 16037440210277642832,HE 17311988268001520914]
private theorem N8:ucw.sq Lq=LC:=by decide+kernel
private theorem Kj:shift 10 ZN=LC:=by
 rw[shift,L7,N8]
private def M5:List BF64:=[0,0,0,0,0,0,0,0,0,0,0,HE 2361840582613399233,HE 682872207203336768,HE 15424215875157468010,HE 424058851133265864,HE 6264413031208301084,HE 2979939594631318685,HE 1608036956376980722]
private theorem N9:ucw.sq LC=M5:=by decide+kernel
private theorem M8:shift 11 ZN=M5:=by
 rw[shift,Kj,N9]
private def Ls:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592,HE 3017810787958839846,HE 12666161745327777090,HE 21287126141302165,HE 7182709371767623448,HE 13966579699688875611,HE 6719361696195628519,HE 10572093429410684425,HE 7504744695415444694,HE 1050218970197810201,HE 15385967976559133563,HE 6229057405042230164,HE 16943789308495292369,HE 1]
private theorem P5:ucw.sq Ai1=Ls:=by decide+kernel
private theorem L8:shift 1 Ai1=Ls:=by
 rw[shift,shift,P5]
private def MM:List BF64:=[0,0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967,HE 16851890254278694235,HE 7964994287021530980,HE 18104793562557845593,HE 1158801357668843734,HE 15663706472983108935,HE 8163178342325444975,HE 16730434207273269374,HE 10262198064031663792,HE 10290840101055207380,HE 6291488441990831005,HE 8065332002137880755,HE 18418815623785084859,HE 6824705927330893036,HE 1]
private theorem P6:ucw.sq Ls=MM:=by decide+kernel
private theorem M9:shift 2 Ai1=MM:=by
 rw[shift,L8,P6]
private def K2:List BF64:=[HE 437826268999877881,HE 10131901632101555149,HE 7558228326851412661,HE 16133185933433129622,HE 1361254046464523967,HE 17296244074525965697,HE 13201516417899025056,HE 2043269809716740363]
private theorem P8:dot 6 K2 AHY=HE 17685385225006127765:=by decide+kernel
private theorem P9:dot 6 K2 (shift 0 Ai1)=1:=by decide+kernel
private theorem Pe:dot 6 K2 (shift 1 Ai1)=0:=by rw[L8];decide+kernel
private theorem Pn:dot 6 K2 (shift 2 Ai1)=0:=by rw[M9];decide+kernel
private theorem Po:dot 6 K2 (shift 7 ZN)=0:=by rw[L5];decide+kernel
private theorem Pq:dot 6 K2 (shift 8 ZN)=0:=by rw[L6];decide+kernel
private theorem Py:dot 6 K2 (shift 9 ZN)=0:=by rw[L7];decide+kernel
private theorem PL:dot 6 K2 (shift 10 ZN)=0:=by rw[Kj];decide+kernel
private theorem PR:dot 6 K2 (shift 11 ZN)=0:=by rw[M8];decide+kernel
private theorem N5 {p Q:F[X]} {d c a:F}
 (hp:p.natDegree<64) (eq:Q=Low+p^128)
 (rel:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)
 (K4:p=High+C d*Q+C c*Q^2+C a*Q^4):
 d=η (HE 17685385225006127765):=by
 have h:=congrArg (AUS η 6 K2) K4
 have h0:=measure η K2 (by decide) eq rel 0
 have h1:=measure η K2 (by decide) eq rel 1
 have h2:=measure η K2 (by decide) eq rel 2
 rw[small η K2 hp,BSA,BSA,BSA,ui0,BQg,
  BQg,BQg,P8] at h
 simp only [Nat.reduceAdd,P9,Pe,Pn,
   Po,Pq,Py,PL,PR,
   map_zero,map_one,mul_zero,zero_add,add_zero,mul_one,pow_zero,pow_one] at h0 h1 h2
 change AUS η 6 K2 (Q^2)=0 at h1
 change AUS η 6 K2 (Q^4)=0 at h2
 rw[h0,h1,h2] at h
 simp only [mul_zero,add_zero,mul_one,add_zero] at h
 exact (eq_neg_of_add_eq_zero_right h.symm).trans (CharTwo.neg_eq _)
private def K3:List BF64:=[HE 14647833281996309465,HE 13637436326907355984,HE 5723503958131797450,HE 205227659386765983,HE 16262360758149674829,HE 3253758894469931964,HE 15991592443534063666,HE 10167333256749493305]
private theorem Q0:dot 6 K3 AHY=HE 15897984185250001353:=by decide+kernel
private theorem Q1:dot 6 K3 (shift 0 Ai1)=0:=by decide+kernel
private theorem Q6:dot 6 K3 (shift 1 Ai1)=0:=by rw[L8];decide+kernel
private theorem Q7:dot 6 K3 (shift 2 Ai1)=0:=by rw[M9];decide+kernel
private theorem Q8:dot 6 K3 (shift 7 ZN)=1:=by rw[L5];decide+kernel
private theorem Q9:dot 6 K3 (shift 8 ZN)=0:=by rw[L6];decide+kernel
private theorem QL:dot 6 K3 (shift 9 ZN)=0:=by rw[L7];decide+kernel
private theorem Q3:dot 6 K3 (shift 10 ZN)=0:=by rw[Kj];decide+kernel
private theorem Q4:dot 6 K3 (shift 11 ZN)=0:=by rw[M8];decide+kernel
private theorem N6 {p Q:F[X]} {d c a:F}
 (hp:p.natDegree<64) (eq:Q=Low+p^128)
 (rel:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)
 (K4:p=High+C d*Q+C c*Q^2+C a*Q^4):
 d*d^128=η (HE 15897984185250001353):=by
 have h:=congrArg (AUS η 6 K3) K4
 have h0:=measure η K3 (by decide) eq rel 0
 have h1:=measure η K3 (by decide) eq rel 1
 have h2:=measure η K3 (by decide) eq rel 2
 rw[small η K3 hp,BSA,BSA,BSA,ui0,BQg,
  BQg,BQg,Q0] at h
 simp only [Nat.reduceAdd,Q1,Q6,Q7,
   Q8,Q9,QL,Q3,Q4,
   map_zero,map_one,mul_zero,zero_add,add_zero,mul_one,pow_zero,pow_one] at h0 h1 h2
 change AUS η 6 K3 (Q^2)=0 at h1
 change AUS η 6 K3 (Q^4)=0 at h2
 rw[h0,h1,h2] at h
 simp only [mul_zero,add_zero,mul_one,add_zero] at h
 exact (eq_neg_of_add_eq_zero_right h.symm).trans (CharTwo.neg_eq _)
private theorem Md:HE 17685385225006127765^128=HE 12398107660840131982:=by
 have a0:HE 17685385225006127765^2=HE 268755084734901131:=by decide+kernel
 rw[show (128:ℕ)=2*64 by decide,pow_mul,a0]
 have a1:HE 268755084734901131^2=HE 1234185015085230898:=by decide+kernel
 rw[show (64:ℕ)=2*32 by decide,pow_mul,a1]
 have a2:HE 1234185015085230898^2=HE 1017386921966679219:=by decide+kernel
 rw[show (32:ℕ)=2*16 by decide,pow_mul,a2]
 have a3:HE 1017386921966679219^2=HE 5987616074254796146:=by decide+kernel
 rw[show (16:ℕ)=2*8 by decide,pow_mul,a3]
 have a4:HE 5987616074254796146^2=HE 16962255773869148383:=by decide+kernel
 rw[show (8:ℕ)=2*4 by decide,pow_mul,a4]
 have a5:HE 16962255773869148383^2=HE 6819168469877793039:=by decide+kernel
 rw[show (4:ℕ)=2*2 by decide,pow_mul,a5]
 have a6:HE 6819168469877793039^2=HE 12398107660840131982:=by decide+kernel
 exact a6
private theorem N4 (L H q:F[X]) (d c a:F):
 L+(H+C d*q+C c*q^2+C a*q^4)^(2^7)=
   L+H^128+C (d^128)*q^128+C (c^128)*q^256+C (a^128)*q^512:=by
 rw[add_pow_char_pow _ _ 2 7,add_pow_char_pow _ _ 2 7,add_pow_char_pow _ _ 2 7]
 rw[mul_pow,mul_pow,mul_pow,<-map_pow,<-map_pow,<-map_pow,<-pow_mul q 2,<-pow_mul q 4]
 simp only [<-add_assoc]
 <;>rfl
private theorem Qn {L H W p q:F[X]} {d c a:F}
 (eq:q=L+p^128) (K4:p=H+C d*q+C c*q^2+C a*q^4) (row:W=L+H^128):
 q=W+C (d^128)*q^128+C (c^128)*q^256+C (a^128)*q^512:=by
 rw[row]
 exact eq.trans ((congrArg (fun u:F[X]=>L+u^128) K4).trans (N4 L H q d c a))
theorem OOT {p Q:F[X]} {d c a:F}
 (hp:p.natDegree<64) (eq:Q=Low+p^128)
 (K4:p=High+C d*Q+C c*Q^2+C a*Q^4):False:=by
 have row:Whole=Low+High^128:=by
  have hh:Ai1=plus ZN (shift 7 AHY):=by decide+kernel
  rw[show (128:ℕ)=2^7 by decide,ujc,hh]
  unfold linear
  rw[Agc]
 have rel:=Qn eq K4 row
 have g:=N5 η hp eq rel K4
 have o:=N6 η hp eq rel K4
 rw[g,<-map_pow,<-map_mul] at o
 rw[Md] at o
 exact (by decide+kernel:HE 17685385225006127765*HE 12398107660840131982≠HE 15897984185250001353)
   (η.injective o)
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def H9J:List BF64:=[HE 3456905769171672044,HE 1531480381847689226,HE 10246111719990825576,HE 1511156941459607787]
def CaB:List BF64:=[HE 15508660032222829559,HE 15979179497964146737,HE 704623647607385206]
private theorem MN:ucw.sq FWL=plus (plus H9J
 (ucw.scale (HE 12671596527674706097) FWK))
 (ucw.scale (HE 15132176832805074155) FWL):=by decide+kernel
private theorem GZI:Dgg=plus CaB (ucw.scale (HE 14095088968956176627) H9J):=by decide+kernel
structure HmF {l y:F[X]} (s:Basis l y) where
 w:F[X]
 t:F[X]
 a:F
 b:F
 c:F
 dw:w.natDegree=8
 dt:t.natDegree=4
 mid:s.v^2=w+C a*s.u+C b*s.v
 top:s.z=t+C c*w
def tail (η:BF64→+*F):HmF (basis η) where
 w:=linear η H9J
 t:=linear η CaB
 a:=η (HE 12671596527674706097)
 b:=η (HE 15132176832805074155)
 c:=η (HE 14095088968956176627)
 dw:=udv η H9J 3 (by decide) (by decide+kernel)
 dt:=udv η CaB 2 (by decide) (by decide+kernel)
 mid:=by
  change (linear η FWL)^2=_
  unfold linear
  rw[<-lsq,MN,Agc,Agc,A4J,A4J]
  rfl
 top:=by
  change linear η Dgg=_
  unfold linear
  rw[GZI,Agc,A4J]
  rfl
def mX (a b c d e x z:F[X]):F[X]:=
 a*x^4+b*x^3*z+c*x^2*z^2+d*x*z^3+e*z^4
variable {l y:F[X]} (s:Basis l y)
def Small (n:F[X]):Prop:=∃a b:F[X],L2 s a/\ Flat b/\ n=a+b*s.v
theorem GZE {n:F[X]} (hn:Small s n):L3 s n:=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 exact ⟨a,b,ha,(Daw l).lift (Bcf.lift hb l) s.u,rfl⟩
variable [PerfectRing F 2]
theorem Lpx:l^4=s.v+C s.b*l+C s.c*s.u+(C s.a)^2*l^2+(s.q^128)^2:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,s.low,
  add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,s.mid,s.low]
 <;>ring
theorem HSZ {a b c d e:F[X]}
 (ha:Flat a) (hb:Flat b) (hc:Flat c) (hd:Flat d) (he:Flat e):
 Small s (mX a b c d e l 1):=by
 have h1:=Daw l
 have h2:=DE0 s
 have p:L2 s (a*l):=HZs s (Bcf.lift ha l)
 have q:L2 s (a*s.u):=h1.times (Bcf.lift ha l) s.u
 have r:L2 s (a*l^2):=Ia9 s (Bcf.lift ha l)
 have k:L2 s (a*(s.q^128)^2):=h1.lift
  (Bcf.lift (Bcf.sc ha ⟨s.q^2,by rw[<-pow_mul,<-pow_mul]⟩) l) s.u
 have g:=h2.add (h2.add (h2.add (h2.add (h2.scale p s.b) (h2.scale q s.c))
  (h2.scale r (s.a^2))) k) (Ic2 s hb hc hd he)
 refine ⟨_,a,g,ha,?_⟩
 unfold mX AMB
 rw[Lpx s,map_pow]
 ring
variable (r:HmF s)
abbrev L4 {l y:F[X]} {s:Basis l y} (r:HmF s):F[X]->Prop:=BmZ (L3 s) r.w
theorem Fok:EXx (L4 r):=(DE1 s).Ow r.w
theorem M5Q:DPr (L4 r) 8:=DPr.down (d:=8) (by decide) (IDv s) r.w r.dw
theorem Im2 {n:F[X]} (hn:Small s n):L3 s (n*l):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 rw[add_mul,mul_right_comm b s.v l]
 exact (DE1 s).add (HXa s ha) ((DE0 s).times
   ((Daw l).lift (Bcf.times hb l) s.u) s.v)
theorem LYj {n:F[X]} (hn:Small s n):L3 s (n*s.u):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 rw[add_mul,mul_right_comm b s.v s.u]
 exact (DE1 s).add (FG4 s ha) ((DE0 s).times
   ((Daw l).times (Bcf.lift hb l) s.u) s.v)
theorem O4p {n:F[X]} (hn:Small s n):L4 r (n*s.v):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 have h2:=DE0 s
 have h3:=DE1 s
 have h4:=Fok s r
 have fb:L2 s b:=(Daw l).lift (Bcf.lift hb l) s.u
 rw[add_mul,mul_assoc,<-_root_.sq,r.mid,mul_add,mul_add,mul_left_comm b (C r.a),mul_left_comm b (C r.b)]
 exact h4.add (h3.lift (h2.times ha s.v) r.w)
  (h4.add (h4.add (h3.times (h2.lift fb s.v) r.w)
   (h3.lift (h3.scale (FG4 s fb) r.a) r.w))
   (h3.lift (h3.scale (h2.times fb s.v) r.b) r.w))
theorem Sk8 {n u:F[X]} (hn:Small s n) (hu:Small s u):
 ∃b:F[X],L4 r b/\ y*n+u=r.t*n+b:=by
 have h3:=DE1 s
 have h4:=Fok s r
 refine ⟨_,h4.add (h4.add (h4.add (h4.add
  (h3.lift (h3.scale (Im2 s hn) s.d) r.w)
  (h3.lift (h3.scale (LYj s hn) s.e) r.w))
  (h4.scale (O4p s r hn) s.g))
  (h4.scale (h3.times (GZE s hn) r.w) r.c))
  (h3.lift (GZE s hu) r.w),?_⟩
 linear_combination n*s.top+n*r.top
include r in
theorem Pco {n u p e:F[X]} (hn:Small s n) (hu:Small s u)
 (nn:n≠0) (en:e≠0) (eq:p*n=e*(y*n+u)):
 ∃i:ℕ,p.natDegree=e.natDegree+4*i/\ 0< i:=by
 obtain ⟨b,hb,ee⟩:=Sk8 s r hn hu
 have tn:r.t≠0:=by intro z;have:=r.dt;rw[z,natDegree_zero] at this;omega
 have dt:(r.t*n).natDegree=4+n.natDegree:=by rw[natDegree_mul tn nn,r.dt]
 have dn:16∣n.natDegree:=IDv s (GZE s hn)
 have db:8∣b.natDegree:=M5Q s r hb
 have ne:(r.t*n).natDegree≠b.natDegree:=by omega
 have step:4∣(r.t*n+b).natDegree/\ 4+n.natDegree<=(r.t*n+b).natDegree:=by
  rcases lt_or_gt_of_ne ne with lt|gt
  .rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
  rw[natDegree_add_eq_left_of_natDegree_lt gt];omega
 have AMp:r.t*n+b≠0:=by intro z;rw[z,natDegree_zero] at step;omega
 rw[ee] at eq
 have pn:p≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero en AMp)
 have h:=congrArg Polynomial.natDegree eq
 rw[natDegree_mul pn nn,natDegree_mul en AMp] at h
 exact ⟨(p.natDegree-e.natDegree)/4,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {l y:F[X]}
private theorem block {a b:F[X]} (fa:Flat a) (db:b.natDegree<128)
 {m i:ℕ} (hm:128∣m) (hi:i<128):
 (a*b).coeff (m+i)=a.coeff m*b.coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (m,i)]
 .rintro ⟨u,v⟩ mem ne
  have eq:u+v=m+i:=Finset.mem_antidiagonal.mp mem
  change a.coeff u*b.coeff v=0
  by_cases nc:a.coeff u=0
  .rw[nc,zero_mul]
  by_cases nd:b.coeff v=0
  .rw[nd,mul_zero]
  have dv:=le_natDegree_of_ne_zero nd
  obtain ⟨q,rfl⟩:=fa
  obtain ⟨j,hj,_⟩:=uiL q 7 u nc
  norm_num at hj
  apply False.elim
  apply ne
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)
 .intro AUr
  exact False.elim (AUr (Finset.mem_antidiagonal.mpr rfl))
private theorem slice {N x a b c d e r s t u v:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fe:Flat e)
 (hx:x.natDegree<128) (hr:r.natDegree<128) (hs:s.natDegree<128)
 (ht:t.natDegree<128) (hu:u.natDegree<128) (hv:v.natDegree<128)
 (rel:N*x=a*r+b*s+c*t+d*u+e*v) {m:ℕ} (hm:128∣m):
 C (N.coeff m)*x=C (a.coeff m)*r+C (b.coeff m)*s+C (c.coeff m)*t+
   C (d.coeff m)*u+C (e.coeff m)*v:=by
 ext i
 simp only [coeff_add,coeff_C_mul]
 by_cases hi:i<128
 .have h:=congrArg (fun z:F[X]=>z.coeff (m+i)) rel
  rw[block fN hx hm hi,coeff_add,coeff_add,coeff_add,coeff_add,
    block fa hr hm hi,block fb hs hm hi,block fc ht hm hi,block fd hu hm hi,block fe hv hm hi] at h
  exact h
 rw[coeff_eq_zero_of_natDegree_lt (by omega:x.natDegree< i),
  coeff_eq_zero_of_natDegree_lt (by omega:r.natDegree< i),
  coeff_eq_zero_of_natDegree_lt (by omega:s.natDegree< i),
  coeff_eq_zero_of_natDegree_lt (by omega:t.natDegree< i),
  coeff_eq_zero_of_natDegree_lt (by omega:u.natDegree< i),
  coeff_eq_zero_of_natDegree_lt (by omega:v.natDegree< i)]
 ring
def DD4 (s:Basis l y) (a b c d e:F[X]):=
 a*s.v+b*(l*s.u)+c*s.u+d*l+e
variable (s:Basis l y)
theorem OTP {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (dy:y.natDegree=64) (pd:p.natDegree<=33) (ed:e.natDegree<=1)
 (rel:p*N=e*(y*N+DD4 s a b c d g)):
 ∃A B D E G:F,p=e*(y+DD4 s (C A) (C B) (C D) (C E) (C G)):=by
 have dl:=s.dl
 have du:=s.du
 have dv:=s.dv
 have hh:N*(p-e*y)=a*(e*s.v)+b*(e*(l*s.u))+c*(e*s.u)+d*(e*l)+g*e:=by
  unfold DD4 at rel
  linear_combination rel
 have dg:(l*s.u).natDegree<=96:=natDegree_mul_le.trans (by omega)
 have de:(e*y).natDegree<=65:=natDegree_mul_le.trans (by omega)
 have dx:(p-e*y).natDegree<128:=(natDegree_sub_le p (e*y)).trans_lt (by omega)
 have dv1:(e*s.v).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have dv2:(e*(l*s.u)).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have Qv:(e*s.u).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have dv4:(e*l).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 let m:=N.natDegree
 let z:=N.coeff m
 have zn:z≠0:=leadingCoeff_ne_zero.mpr nn
 have step:=slice fN fa fb fc fd fg
  dx dv1 dv2 Qv dv4 (by omega) hh (GSw fN)
 refine ⟨z⁻¹*a.coeff m,z⁻¹*b.coeff m,z⁻¹*c.coeff m,z⁻¹*d.coeff m,z⁻¹*g.coeff m,?_⟩
 have nz:C z⁻¹*C z=(1:F[X]):=by rw[<-map_mul,inv_mul_cancel₀ zn,map_one]
 change C z*(p-e*y)=C (a.coeff m)*(e*s.v)+C (b.coeff m)*(e*(l*s.u))+
   C (c.coeff m)*(e*s.u)+C (d.coeff m)*(e*l)+C (g.coeff m)*e at step
 unfold DD4
 simp only [map_mul]
 linear_combination C z⁻¹*step-(p-e*y)*nz
private theorem K7 {P:F[X]->Prop} {k:ℕ} (hk:0<k) (hp:DPr P (2*k))
 {r u v:F[X]} (du:u.natDegree=k) (hr:P r) (hv:P v)
 (eq:r+v*u=0):r=0/\ v=0:=by
 by_cases z:v=0
 .exact ⟨by simpa [z] using eq,z⟩
 have un:u≠0:=by intro hz;rw[hz,natDegree_zero]at du;omega
 have h:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left eq)
 rw[natDegree_neg,natDegree_mul z un,du] at h
 obtain ⟨x,hx⟩:=hp hr
 obtain ⟨y,hy⟩:=hp hv
 have e:k*(2*x)=k*(2*y+1):=by
  rw[hx,hy] at h
  linear_combination h
 have:=Nat.eq_of_mul_eq_mul_left hk e
 omega
theorem OgO {a b c d e:F[X]}
 (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fe:Flat e)
 (eq:DD4 s a b c d e=0):a=0/\ b=0/\ c=0/\ d=0/\ e=0:=by
 have h1:=Daw l
 have sz:DPr (L1 l) 64:=DPr.down (d:=64) (by decide) GSw l s.dl
 have u:L1 l (e+d*l):=⟨_,_,fe,fd,rfl⟩
 have v:L1 l (c+b*l):=⟨_,_,fc,fb,rfl⟩
 have w:L2 s (e+d*l+(c+b*l)*s.u):=⟨_,_,u,v,rfl⟩
 have z:L2 s a:=h1.lift (Bcf.lift fa l) s.u
 have h:e+d*l+(c+b*l)*s.u+a*s.v=0:=by
  unfold DD4 at eq
  linear_combination eq
 obtain ⟨m,za⟩:=K7 (k:=16) (by decide) (Jry s) s.dv w z h
 obtain ⟨i,j⟩:=K7 (k:=32) (by decide) sz s.du u v m
 obtain ⟨ze,zd⟩:=K7 (k:=64) (by decide) GSw s.dl fe fd i
 obtain ⟨zc,zb⟩:=K7 (k:=64) (by decide) GSw s.dl fc fb j
 exact ⟨za,zb,zc,zd,ze⟩
variable [PerfectRing F 2]
private theorem K6 {x z:F[X]} (fx:Flat x) (fz:Flat z) (c:F):Flat (x-C c*z):=by
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 exact Bcf.add fx (Bcf.scale fz c)
theorem Oip {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (en:e≠0) (dy:y.natDegree=64) (pd:p.natDegree<=33) (ed:e.natDegree<=1)
 (rel:p*N=e*(y*N+DD4 s a b c d g)):
 ∃A D E G:F,a=C A*N/\ b=0/\ c=C D*N/\ d=C E*N/\ g=C G*N/\
  p=e*(y+DD4 s (C A) 0 (C D) (C E) (C G)):=by
 obtain ⟨A,B,D,E,G,h⟩:=OTP s fN fa fb fc fd fg nn dy pd ed rel
 have u:DD4 s a b c d g=DD4 s (C A) (C B) (C D) (C E) (C G)*N:=by
  apply mul_left_cancel₀ en
  linear_combination N*h-rel
 have w:DD4 s (a-C A*N) (b-C B*N) (c-C D*N) (d-C E*N) (g-C G*N)=0:=by
  unfold DD4 at u ⊢
  linear_combination u
 obtain ⟨z1,z2,z3,z4,z5⟩:=OgO s (K6 fa fN A) (K6 fb fN B)
  (K6 fc fN D) (K6 fd fN E) (K6 fg fN G) w
 have bz:B=0:=by
  by_contra nb
  have ln:l≠0:=by intro ne;have:=s.dl;rw[ne,natDegree_zero] at this;omega
  have un:s.u≠0:=by intro ne;have:=s.du;rw[ne,natDegree_zero] at this;omega
  let r:=y+C A*s.v+C D*s.u+C E*l+C G
  have dr:r.natDegree<=64:=by
   unfold r
   apply (natDegree_add_le _ _).trans
   refine max_le ?_ (by simp)
   apply (natDegree_add_le _ _).trans
   refine max_le ?_ ((natDegree_C_mul_le _ _).trans s.dl.le)
   apply (natDegree_add_le _ _).trans
   refine max_le ?_ ((natDegree_C_mul_le _ _).trans (by rw[s.du];decide))
   exact (natDegree_add_le _ _).trans (max_le dy.le ((natDegree_C_mul_le _ _).trans (by rw[s.dv];decide)))
  have br:(C B*(l*s.u)).natDegree=96:=by
   rw[natDegree_mul (C_ne_zero.mpr nb) (mul_ne_zero ln un),natDegree_C,
    natDegree_mul ln un,s.dl,s.du]
  have bound:(r+C B*(l*s.u)).natDegree=96:=
   (natDegree_add_eq_right_of_natDegree_lt (by omega)).trans br
  have pos:r+C B*(l*s.u)≠0:=by intro j;rw[j,natDegree_zero] at bound;omega
  have hh:p=e*(r+C B*(l*s.u)):=by
   unfold r
   unfold DD4 at h
   linear_combination h
  rw[hh,natDegree_mul en pos,bound] at pd
  omega
 rw[bz,map_zero] at h z2
 rw[zero_mul,sub_zero] at z2
 exact ⟨A,D,E,G,sub_eq_zero.mp z1,z2,sub_eq_zero.mp z3,sub_eq_zero.mp z4,sub_eq_zero.mp z5,h⟩
private def k2 (a b c:F[X]):F[X]:=c+b*C s.a+a*(C s.a)^2
private def k1 (a b c d:F[X]):F[X]:=d+a*C s.b+b*s.q^128+k2 s a b c*C s.a
private def k0 (a b c g:F[X]):F[X]:=g+a*(s.q^128)^2+k2 s a b c*s.q^128
theorem OTY (a b c d g:F[X]):
 mX a b c d g l 1=
  DD4 s a b (k2 s a b c+a*C s.c) (k1 s a b c d) (k0 s a b c g):=by
 unfold mX DD4 k1 k0 k2
 linear_combination a*Lpx s+(b*l+c+b*C s.a+a*(C s.a)^2)*s.low
private theorem K5 {a:F[X]} (ha:Flat a) (b:F):Flat (a*C b):=by
 rw[mul_comm]
 exact Bcf.scale ha b
include s in
theorem OV8 {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (en:e≠0) (dy:y.natDegree=64) (pd:p.natDegree<=33) (ed:e.natDegree<=1)
 (rel:p*N=e*(y*N+mX a b c d g l 1)):
 ∃A D E:F,a=C A*N/\ b=0/\ c=C D*N/\ d=C E*N/\ ∃P:F[X],p=e*P:=by
 rw[OTY s] at rel
 have fq:Flat (s.q^128):=⟨_,rfl⟩
 have fw:Flat (k2 s a b c):=by
  unfold k2
  rw[<-map_pow]
  exact Bcf.add (Bcf.add fc (K5 fb s.a)) (K5 fa (s.a^2))
 have MZ:=Bcf.add fw (K5 fa s.c)
 have MT:Flat (k1 s a b c d):=Bcf.add
  (Bcf.add (Bcf.add fd (K5 fa s.b)) (Bcf.sc fb fq)) (K5 fw s.a)
 have MP:Flat (k0 s a b c g):=by
  unfold k0
  rw[_root_.sq]
  exact Bcf.add (Bcf.add fg (Bcf.sc fa (Bcf.sc fq fq)))
    (Bcf.sc fw fq)
 obtain ⟨A,D,E,G,za,zb,zc,zd,_,jp⟩:=
  Oip s fN fa fb MZ MT MP nn en dy pd ed rel
 refine ⟨A,D-A*s.c-A*s.a^2,E-A*s.b-(D-A*s.c)*s.a,za,zb,?_,?_,_,jp⟩
 .unfold k2 at zc
  simp only [map_sub,map_mul,map_pow]
  linear_combination zc-(C s.c+(C s.a)^2)*za-C s.a*zb
 .unfold k1 at zd
  simp only [map_sub,map_mul]
  linear_combination zd-C s.a*zc-(C s.b-C s.c*C s.a)*za-s.q^128*zb
theorem STV (η:BF64→+*F) {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (en:e≠0) (pd:p.natDegree<=33) (ed:e.natDegree<=1)
 (link:p*N=e*(linear η APu*N+mX a b c d g (linear η ZN) 1))
 (top:N*(e^128)^4*(linear η ARO)^128+mX a b c d g (p^128) (e^128)=0):
 False:=by
 let l:=linear η ZN
 let y:=linear η APu
 let h:=linear η ARO
 obtain ⟨A,D,E,za,zb,zc,zd,P,jp⟩:=
  OV8 (basis η) fN fa fb fc fd fg nn en
   (udv η APu 6 (by decide) (by decide+kernel)) pd ed link
 have small:P.natDegree<64:=by
  by_cases z:P=0
  .rw[z,natDegree_zero];decide
  rw[jp,natDegree_mul en z] at pd
  omega
 have z1:P*N=y*N+mX a b c d g l 1:=by
  apply mul_left_cancel₀ en
  rw[<-mul_assoc,<-jp]
  exact link
 have z2:N*h^128+mX a b c d g (P^128) 1=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 128 en))
  rw[jp,mul_pow] at top
  rw[mul_zero]
  unfold h mX
  unfold mX at top
  linear_combination top
 refine OOT η (Q:=l+P^128) (d:=E) (c:=D) (a:=A) small rfl ?_
 rw[ukN.split]
 change P=y+h^128+C E*(l+P^128)+C D*(l+P^128)^2+C A*(l+P^128)^4
 have zz:N*h^128=mX a b c d g (P^128) 1:=
  (eq_neg_of_add_eq_zero_left z2).trans (CharTwo.neg_eq _)
 rw[za,zb,zc,zd] at z1 zz
 have ex2:(l+P^128)^2=l^2+(P^128)^2:=add_pow_char_pow _ _ 2 1
 have RK:(l+P^128)^4=l^4+(P^128)^4:=add_pow_char_pow _ _ 2 2
 rw[ex2,RK]
 apply mul_left_cancel₀ nn
 unfold mX at z1 zz
 linear_combination z1-zz-(C E*P^128+C D*(P^128)^2+C A*(P^128)^4)*CharTwo.add_self_eq_zero N
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private theorem single {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:1600<y.natDegree) (da:a.natDegree<=1600) (k:ℕ) (e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩
private theorem C6L {b0 b1 b2 b3 b4 b5 b6 b7 b8 x y:F[X]} (cp:IsCoprime y x) (dy:1600<y.natDegree)
 (db0:b0.natDegree<=1600)
 (db1:b1.natDegree<=1600)
 (db2:b2.natDegree<=1600)
 (db3:b3.natDegree<=1600)
 (db4:b4.natDegree<=1600)
 (db5:b5.natDegree<=1600)
 (db6:b6.natDegree<=1600)
 (db7:b7.natDegree<=1600)
 (db8:b8.natDegree<=1600)
 (eq:b0*x^8+b1*x^7*y+b2*x^6*y^2+b3*x^5*y^3+b4*x^4*y^4+b5*x^3*y^5+b6*x^2*y^6+b7*x*y^7+b8*y^8=0):
 b0=0/\b1=0/\b2=0/\b3=0/\b4=0/\b5=0/\b6=0/\b7=0/\b8=0:=by
 obtain ⟨zb0,z⟩:=single (r:=b1*x^7+b2*x^6*y+b3*x^5*y^2+b4*x^4*y^3+b5*x^3*y^4+b6*x^2*y^5+b7*x*y^6+b8*y^7) cp dy db0 8 (by linear_combination eq)
 obtain ⟨zb1,z⟩:=single (r:=b2*x^6+b3*x^5*y+b4*x^4*y^2+b5*x^3*y^3+b6*x^2*y^4+b7*x*y^5+b8*y^6) cp dy db1 7 (by linear_combination z)
 obtain ⟨zb2,z⟩:=single (r:=b3*x^5+b4*x^4*y+b5*x^3*y^2+b6*x^2*y^3+b7*x*y^4+b8*y^5) cp dy db2 6 (by linear_combination z)
 obtain ⟨zb3,z⟩:=single (r:=b4*x^4+b5*x^3*y+b6*x^2*y^2+b7*x*y^3+b8*y^4) cp dy db3 5 (by linear_combination z)
 obtain ⟨zb4,z⟩:=single (r:=b5*x^3+b6*x^2*y+b7*x*y^2+b8*y^3) cp dy db4 4 (by linear_combination z)
 obtain ⟨zb5,z⟩:=single (r:=b6*x^2+b7*x*y+b8*y^2) cp dy db5 3 (by linear_combination z)
 obtain ⟨zb6,z⟩:=single (r:=b7*x+b8*y) cp dy db6 2 (by linear_combination z)
 obtain ⟨zb7,z⟩:=single (r:=b8) cp dy db7 1 (by linear_combination z)
 exact ⟨zb0,zb1,zb2,zb3,zb4,zb5,zb6,zb7,z⟩
theorem Sxt {A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 x y:F[X]} (cp:IsCoprime y x) (high:1600<max x.natDegree y.natDegree)
 (dA0:A0.natDegree<=800)
 (dA1:A1.natDegree<=800)
 (dA2:A2.natDegree<=800)
 (dA3:A3.natDegree<=800)
 (dA4:A4.natDegree<=800)
 (dB0:B0.natDegree<=800)
 (dB1:B1.natDegree<=800)
 (dB2:B2.natDegree<=800)
 (dB3:B3.natDegree<=800)
 (dB4:B4.natDegree<=800)
 (da0:a0.natDegree<=800)
 (da1:a1.natDegree<=800)
 (da2:a2.natDegree<=800)
 (da3:a3.natDegree<=800)
 (da4:a4.natDegree<=800)
 (db0:b0.natDegree<=800)
 (db1:b1.natDegree<=800)
 (db2:b2.natDegree<=800)
 (db3:b3.natDegree<=800)
 (db4:b4.natDegree<=800)
 (eq:mX A0 A1 A2 A3 A4 x y*mX b0 b1 b2 b3 b4 x y=mX B0 B1 B2 B3 B4 x y*mX a0 a1 a2 a3 a4 x y) (l:F[X]):
 mX A0 A1 A2 A3 A4 l 1*mX b0 b1 b2 b3 b4 l 1=mX B0 B1 B2 B3 B4 l 1*mX a0 a1 a2 a3 a4 l 1:=by
 unfold mX at*
 let q0:=(A0*b0)-(B0*a0)
 have h0:q0.natDegree<=1600:=by
  unfold q0
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db0)) (natDegree_mul_le.trans (Nat.add_le_add dB0 da0)))
 let q1:=(A0*b1+A1*b0)-(B0*a1+B1*a0)
 have h1:q1.natDegree<=1600:=by
  unfold q1
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db1)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db0)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da1)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da0)))))
 let q2:=(A0*b2+A1*b1+A2*b0)-(B0*a2+B1*a1+B2*a0)
 have h2:q2.natDegree<=1600:=by
  unfold q2
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db2)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da2)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da0)))))
 let q3:=(A0*b3+A1*b2+A2*b1+A3*b0)-(B0*a3+B1*a2+B2*a1+B3*a0)
 have h3:q3.natDegree<=1600:=by
  unfold q3
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db3)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da3)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da0)))))
 let q4:=(A0*b4+A1*b3+A2*b2+A3*b1+A4*b0)-(B0*a4+B1*a3+B2*a2+B3*a1+B4*a0)
 have h4:q4.natDegree<=1600:=by
  unfold q4
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da0)))))
 let q5:=(A1*b4+A2*b3+A3*b2+A4*b1)-(B1*a4+B2*a3+B3*a2+B4*a1)
 have h5:q5.natDegree<=1600:=by
  unfold q5
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA1 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA2 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db1)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB1 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB2 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da1)))))
 let q6:=(A2*b4+A3*b3+A4*b2)-(B2*a4+B3*a3+B4*a2)
 have h6:q6.natDegree<=1600:=by
  unfold q6
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA2 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA3 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db2)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB2 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB3 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da2)))))
 let q7:=(A3*b4+A4*b3)-(B3*a4+B4*a3)
 have h7:q7.natDegree<=1600:=by
  unfold q7
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA3 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA4 db3)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB3 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB4 da3)))))
 let q8:=(A4*b4)-(B4*a4)
 have h8:q8.natDegree<=1600:=by
  unfold q8
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA4 db4)) (natDegree_mul_le.trans (Nat.add_le_add dB4 da4)))
 have z:q0=0/\q1=0/\q2=0/\q3=0/\q4=0/\q5=0/\q6=0/\q7=0/\q8=0:=by
  rcases lt_max_iff.mp high with u|u
  .obtain ⟨z8,z7,z6,z5,z4,z3,z2,z1,z0⟩:=C6L cp.symm u h8 h7 h6 h5 h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4 q5 q6 q7 q8
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩
  apply C6L cp u h0 h1 h2 h3 h4 h5 h6 h7 h8
  unfold q0 q1 q2 q3 q4 q5 q6 q7 q8
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 unfold q5 at z5
 unfold q6 at z6
 unfold q7 at z7
 unfold q8 at z8
 linear_combination l^8*z0+l^7*z1+l^6*z2+l^5*z3+l^4*z4+l^3*z5+l^2*z6+l*z7+z8
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
theorem upO (i:ℕ) (p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[AVl,coeff_mul,coeff_mul]
 split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v z
  norm_num at hk
  rw[AVl,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 7 v z
 norm_num at hk
 rw[AVl,ite_eq_right (show u%128≠i by omega),zero_mul]
private theorem Cxq [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[BGy,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases eq:n%128=i
  .have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[AVl,eq]
    simp[AVl,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[AVl,eq]
  simp[AVl,coeff_monomial,k]
theorem uoY [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=Cxq i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 .simp[zero]
 have bound:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[AVl,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
theorem M3P (p:F[X]):(∑i∈Finset.range 128,residue 128 i p)=p:=by
 ext k
 rw[finsetSum_coeff]
 simp only[AVl]
 rw[Finset.sum_ite_eq]
 exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
private theorem FEs {a0 a1 a2 a3 a4 l:F[X]} (AMp:mX a0 a1 a2 a3 a4 l 1≠0):
 ∃i:ℕ,mX (residue 128 i a0) (residue 128 i a1) (residue 128 i a2) (residue 128 i a3) (residue 128 i a4) l 1≠0:=by
 by_contra! h
 apply AMp
 have eq:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold mX at eq ⊢
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,M3P] at eq
 exact eq
private theorem project {A0 A1 A2 A3 A4 a0 a1 a2 a3 a4:F[X]} {i:ℕ} (p e:F[X])
 (ea0:residue 128 i A0=Polynomial.X^i*a0^128)
 (ea1:residue 128 i A1=Polynomial.X^i*a1^128)
 (ea2:residue 128 i A2=Polynomial.X^i*a2^128)
 (ea3:residue 128 i A3=Polynomial.X^i*a3^128)
 (ea4:residue 128 i A4=Polynomial.X^i*a4^128):
 residue 128 i (mX A0 A1 A2 A3 A4 (p^128) (e^128))=
  Polynomial.X^i*mX (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (p^128) (e^128):=by
 have t2 (u:F[X]):(u^128)^2=(u^2)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have t3 (u:F[X]):(u^128)^3=(u^3)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have t4 (u:F[X]):(u^128)^4=(u^4)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 unfold mX
 rw[BGy,BGy,BGy,BGy,t2 p,t2 e,t3 p,t3 e,t4 p,t4 e,upO,upO,upO,upO,upO,upO,upO,upO,ea0,ea1,ea2,ea3,ea4]
 ring
theorem Sfm [PerfectRing F 2] (η:BF64→+*F) {A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 p e:F[X]}
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (dA0:A0.natDegree<=800)
 (dA1:A1.natDegree<=800)
 (dA2:A2.natDegree<=800)
 (dA3:A3.natDegree<=800)
 (dA4:A4.natDegree<=800)
 (dB0:B0.natDegree<=800)
 (dB1:B1.natDegree<=800)
 (dB2:B2.natDegree<=800)
 (dB3:B3.natDegree<=800)
 (dB4:B4.natDegree<=800)
 (AMp:mX A0 A1 A2 A3 A4 (linear η ZN) 1≠0)
 (eq:mX A0 A1 A2 A3 A4 (p^128) (e^128)*(linear η ARO)^128+
  mX B0 B1 B2 B3 B4 (p^128) (e^128)=0)
 (mix:p*mX A0 A1 A2 A3 A4 (linear η ZN) 1=e*(linear η APu*mX A0 A1 A2 A3 A4 (linear η ZN) 1+
  mX B0 B1 B2 B3 B4 (linear η ZN) 1)):
 (∃i:ℕ,p.natDegree=e.natDegree+4*i/\ 0< i)/\
 (p.natDegree<=33 ->e.natDegree<=1 ->A0=0 ->A1=0 ->A2=0 ->A3=0 ->False):=by
 let l:=linear η ZN
 let y:=linear η APu
 let h:=linear η ARO
 obtain ⟨i,hi⟩:=FEs AMp
 obtain ⟨a0,ea0,da0⟩:=uoY i A0
 obtain ⟨a1,ea1,da1⟩:=uoY i A1
 obtain ⟨a2,ea2,da2⟩:=uoY i A2
 obtain ⟨a3,ea3,da3⟩:=uoY i A3
 obtain ⟨a4,ea4,da4⟩:=uoY i A4
 obtain ⟨b0,eb0,db0⟩:=uoY i B0
 obtain ⟨b1,eb1,db1⟩:=uoY i B1
 obtain ⟨b2,eb2,db2⟩:=uoY i B2
 obtain ⟨b3,eb3,db3⟩:=uoY i B3
 obtain ⟨b4,eb4,db4⟩:=uoY i B4
 let M:=mX (a0^128) (a1^128) (a2^128) (a3^128) (a4^128)
 let T:=mX (b0^128) (b1^128) (b2^128) (b3^128) (b4^128)
 have mn:M l 1 ≠ 0:=by
  rw[ea0,ea1,ea2,ea3,ea4] at hi
  intro hz
  apply hi
  unfold M mX at hz
  unfold mX
  unfold l at hz
  linear_combination Polynomial.X^i*hz
 have up:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) eq
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[AVl]
  rw[BGy,upO,project _ _ ea0 ea1 ea2 ea3 ea4,project _ _ eb0 eb1 eb2 eb3 eb4,
    rz,mul_assoc,<-mul_add] at q
  exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have pe:mX A0 A1 A2 A3 A4 l 1*T l 1=mX B0 B1 B2 B3 B4 l 1*M l 1:=by
  unfold M T
  apply Sxt cp top dA0 dA1 dA2 dA3 dA4 dB0 dB1 dB2 dB3 dB4
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
  unfold M T h at up
  linear_combination mX A0 A1 A2 A3 A4 (p^128) (e^128)*up-
    mX (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (p^128) (e^128)*eq
 have link:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ AMp
  change mX A0 A1 A2 A3 A4 l 1*_=mX A0 A1 A2 A3 A4 l 1*_
  unfold l at pe ⊢
  unfold y
  linear_combination M (linear η ZN) 1*mix-e*pe
 refine ⟨Pco (basis η) (tail η) (HSZ (basis η) ⟨a0,rfl⟩ ⟨a1,rfl⟩ ⟨a2,rfl⟩ ⟨a3,rfl⟩ ⟨a4,rfl⟩)
  (HSZ (basis η) ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩) mn en link,?_⟩
 intro pd ed z0 z1 z2 z3
 have t0:a0^128=0:=by
  rw[z0] at ea0
  have az:residue 128 i (0:F[X])=0:=by ext;simp[AVl]
  rw[az] at ea0
  exact (mul_eq_zero.mp ea0.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t1:a1^128=0:=by
  rw[z1] at ea1
  have az:residue 128 i (0:F[X])=0:=by ext;simp[AVl]
  rw[az] at ea1
  exact (mul_eq_zero.mp ea1.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t2:a2^128=0:=by
  rw[z2] at ea2
  have az:residue 128 i (0:F[X])=0:=by ext;simp[AVl]
  rw[az] at ea2
  exact (mul_eq_zero.mp ea2.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t3:a3^128=0:=by
  rw[z3] at ea3
  have az:residue 128 i (0:F[X])=0:=by ext;simp[AVl]
  rw[az] at ea3
  exact (mul_eq_zero.mp ea3.symm).resolve_left (pow_ne_zero i X_ne_zero)
 unfold M mX at mn
 unfold M at link up
 have Adi (x y:F[X]):mX (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) x y=a4^128*y^4:=by
  unfold mX;rw[t0,t1,t2,t3];ring
 rw[Adi,one_pow,mul_one] at link
 rw[Adi] at up
 rw[t0,t1,t2,t3] at mn
 have n4:a4^128≠0:=by intro z;apply mn;rw[z];ring
 exact STV η ⟨a4,rfl⟩ ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩ n4 en pd ed link up
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 6500000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem K8 (a b c d g l x z:F[X]):
 mX a b c d g (l*z+x) z=
 mX a b (b*l+c) (b*l^2+d) (mX a b c d g l 1) x z:=by
 have sq:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 have qq:(l*z+x)^4=(l*z)^4+x^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,sq,CharTwo.add_sq,pow_mul,pow_mul]
 unfold mX
 rw[qq,pow_succ (l*z+x) 2,sq]
 ring
private theorem K9 (a b c d g l:F[X]):
 mX a b (b*l+c) (b*l^2+d) (mX a b c d g l 1) l 1=g:=by
 have s:=K8 a b c d g l l 1
 rw[mul_one,CharTwo.add_self_eq_zero] at s
 simpa only [mX,zero_pow (by decide:(4:ℕ)≠0),zero_pow (by decide:(3:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_mul,zero_add,one_pow,mul_one] using s.symm
private theorem Lw (a b c d g u v w r t x z y:F[X]):
 mX (y*a+u) (y*b+v) (y*c+w) (y*d+r) (y*g+t) x z=
 y*mX a b c d g x z+mX u v w r t x z:=by
 unfold mX
 ring
private theorem Lx {a b c d g l:F[X]} (dl:l.natDegree=64)
 (da:a.natDegree<=297) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (dd:d.natDegree<=297) (dg:g.natDegree<=297):
 a.natDegree<=553/\ b.natDegree<=553/\ (b*l+c).natDegree<=553/\
 (b*l^2+d).natDegree<=553/\ (mX a b c d g l 1).natDegree<=553:=by
 have dl2:(l^2).natDegree=128:=by rw[natDegree_pow,dl]
 have dl3:(l^3).natDegree=192:=by rw[natDegree_pow,dl]
 have dl4:(l^4).natDegree=256:=by rw[natDegree_pow,dl]
 refine ⟨by omega,by omega,?_,?_,?_⟩
 .exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 .exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 simp only[mX,one_pow,mul_one]
 apply (natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega
theorem S24 [PerfectRing F 2] (η:BF64→+*F)
 {a b c d g u v w r t p e:F[X]}
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (da:a.natDegree<=297) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (dd:d.natDegree<=297) (dg:g.natDegree<=297)
 (du:u.natDegree<=297) (dv:v.natDegree<=297) (dw:w.natDegree<=297)
 (dr:r.natDegree<=297) (dt:t.natDegree<=297)
 (AMp:g≠0)
 (eq:linear η AHY*mX a b c d g (linear η ZN*e^128+p^128) (e^128)+
  mX u v w r t (linear η ZN*e^128+p^128) (e^128)=0)
 (mix:p*g=e*t):
 (∃i:ℕ,p.natDegree=e.natDegree+4*i/\ 0< i)/\
 (p.natDegree<=33 ->e.natDegree<=1 ->a=0 ->b=0 ->c=0 ->d=0 ->False):=by
 let l:=linear η ZN
 let y:=linear η APu
 let s:=basis η
 have d1:=Lx s.dl da db dc dd dg
 have d2:=Lx s.dl du dv dw dr dt
 have bound {m n:F[X]} (hm:m.natDegree<=553) (hn:n.natDegree<=553):
   (y*m+n).natDegree<=800:=by
  have dy:y.natDegree=64:=udv η APu 6 (by decide) (by decide+kernel)
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have Mc:mX a b (b*l+c) (b*l^2+d) (mX a b c d g l 1) l 1≠0:=by rwa[K9]
 have aux:=Sfm η en cp top
   (d1.1.trans (by decide)) (d1.2.1.trans (by decide)) (d1.2.2.1.trans (by decide))
   (d1.2.2.2.1.trans (by decide)) (d1.2.2.2.2.trans (by decide))
   (bound d1.1 d2.1) (bound d1.2.1 d2.2.1) (bound d1.2.2.1 d2.2.2.1)
   (bound d1.2.2.2.1 d2.2.2.2.1) (bound d1.2.2.2.2 d2.2.2.2.2) Mc
 specialize aux (by
  rw[ukN.split η,K8,K8 u v w r t] at eq
  rw[Lw]
  unfold y
  linear_combination eq) (by
  rw[Lw,K9,K9]
  unfold y
  rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
  exact mix)
 refine ⟨aux.1,?_⟩
 intro pd ed za zb zc zd
 exact aux.2 pd ed za zb (by simp[zb,zc]) (by simp[zb,zd])
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial R67
noncomputable section
variable {F:Type} [Field F]
private def LN (d s n:ℕ) (x:F[X]):Prop:=
 x=0 \/∃i c:ℕ,i<=n/\ c<=297/\ x.natDegree=d+i*s+c
private theorem top {d s n:ℕ} (hs:297<s) {a b:F[X]}
 (ha:a=0\/∃c:ℕ,c<=297/\a.natDegree=d+(n+1)*s+c)
 (hb:LN d s n b):LN d s (n+1) (a+b):=by
 rcases ha with eq|⟨c,hc,ea⟩
 .rw[eq,zero_add]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  .exact .inl h
  exact .inr ⟨i,v,by omega,hv,eb⟩
 have lt:b.natDegree<a.natDegree:=by
  rw[ea,Nat.succ_mul]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  .rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s hi
  omega
 exact .inr ⟨n+1,c,le_rfl,hc,(natDegree_add_eq_left_of_natDegree_lt lt).trans ea⟩
open J65
private theorem D13 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:297<u.natDegree) (db:b.natDegree<=297) (e:a*u+b*v=0):a=0/\b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩
private theorem u1A {a b c u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:297<u.natDegree) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (eq:ALx a b c u v=0):a=0/\b=0/\c=0:=by
 unfold ALx at eq
 have div:u∣c:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination eq⟩
 have cz:c=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dc)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un
  rw[cz] at eq
  linear_combination eq
 obtain ⟨aa,bb⟩:=D13 un cp du db e
 exact ⟨aa,bb,cz⟩
theorem GAe {a b c d u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:297<u.natDegree) (db:b.natDegree<=297) (dc:c.natDegree<=297) (dd:d.natDegree<=297)
 (eq:AMB a b c d u v=0):a=0/\b=0/\c=0/\d=0:=by
 unfold AMB at eq
 have div:u∣d:=(cp.pow_right (n:=3)).dvd_of_dvd_mul_right
  ⟨-(a*u^2+b*u*v+c*v^2),by linear_combination eq⟩
 have dz:d=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dd)
 have e:ALx a b c u v=0:=by
  apply mul_right_cancel₀ un
  unfold ALx
  rw[dz] at eq
  linear_combination eq
 obtain ⟨aa,bb,cc⟩:=u1A un cp du db dc e
 exact ⟨aa,bb,cc,dz⟩
private theorem sizes {a b c d g u v:F[X]} {s:ℕ} (hs:297<s) (un:u≠0) (vn:v≠0)
 (du:u.natDegree=v.natDegree+s)
 (da:a.natDegree<=297) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (dd:d.natDegree<=297) (dg:g.natDegree<=297):
 LN (4*v.natDegree) s 4 (mX a b c d g u v):=by
 unfold mX
 rw[add_assoc,add_assoc,add_assoc]
 apply top (n:=3) hs
 .by_cases z:a=0
  .left;rw[z,zero_mul]
  right;refine ⟨_,da,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=2) hs
 .by_cases z:b=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) vn,
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=1) hs
 .by_cases z:c=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,dc,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) (pow_ne_zero _ vn),
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow,natDegree_pow];omega
 apply top (n:=0) hs
 .by_cases z:d=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,dd,?_⟩
  rw[natDegree_mul (mul_ne_zero z un) (pow_ne_zero _ vn),natDegree_mul z un,natDegree_pow];omega
 by_cases z:g=0
 .left;rw[z,zero_mul]
 right;refine ⟨0,_,le_rfl,dg,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ vn),natDegree_pow];omega
private theorem Gbk {i m n d a b:ℕ} (hi:1<=i) (ui:i<=8) (hm:m<=4) (hn:n<=4)
 (ha:a<=297) (hb:b<=297)
 (eq:16384+(d+m*(512*i)+a)=d+n*(512*i)+b):i=8/\m=0:=by
 interval_cases i<;>omega
theorem OyE {a b c d g A B XP D G u v h:F[X]}
 (un:u≠0) (vn:v≠0) (cp:IsCoprime u v) (dh:h.natDegree=16384)
 (du:u.natDegree<=4224) (Qm:297<u.natDegree)
 (da:a.natDegree<=297) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (dd:d.natDegree<=297) (dg:g.natDegree<=297)
 (dA:A.natDegree<=297) (dB:B.natDegree<=297) (dC:XP.natDegree<=297)
 (dD:D.natDegree<=297) (dG:G.natDegree<=297)
 (AMp:g≠0)
 (eq:h*mX a b c d g u v+mX A B XP D G u v=0)
 (C2U:∃i:ℕ,u.natDegree=v.natDegree+512*i/\0< i)
 (yY:v.natDegree<=128 ->a=0 ->b=0 ->c=0 ->d=0 ->False):False:=by
 obtain ⟨i,di,pos⟩:=C2U
 have hz:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have nn:mX a b c d g u v≠0:=by
  intro z
  unfold mX at z
  have dvd:u∣g:=(cp.pow_right (n:=4)).dvd_of_dvd_mul_right
    ⟨-(a*u^3+b*u^2*v+c*u*v^2+d*v^3),by linear_combination z⟩
  exact (not_le.mpr Qm) ((natDegree_le_of_dvd dvd AMp).trans dg)
 have zz:mX A B XP D G u v≠0:=by
  intro z
  rw[z,add_zero] at eq
  exact mul_ne_zero hz nn eq
 obtain ⟨m,aa,hm,ha,ta⟩:=(sizes (by omega:297<512*i) un vn di da db dc dd dg).resolve_left nn
 obtain ⟨n,bb,hn,hb,tb⟩:=(sizes (by omega:297<512*i) un vn di dA dB dC dD dG).resolve_left zz
 have rel:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left eq)
 rw[natDegree_mul hz nn,natDegree_neg,dh,ta,tb] at rel
 obtain ⟨hi,hm0⟩:=Gbk pos (by omega) hm hn ha hb rel
 rw[hm0,zero_mul,add_zero] at ta
 have sm:(u*AMB a b c d u v).natDegree<=4*v.natDegree+297:=by
  rw[show u*AMB a b c d u v=mX a b c d g u v-g*v^4 by unfold mX AMB;ring]
  have t:(g*v^4).natDegree<=4*v.natDegree+297:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  exact (natDegree_sub_le _ _).trans (max_le (by omega) t)
 have z:AMB a b c d u v=0:=by
  by_contra nz
  rw[natDegree_mul un nz] at sm
  omega
 obtain ⟨za,zb,zc,zd⟩:=GAe un cp Qm db dc dd z
 exact yY (by omega) za zb zc zd
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 5600000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem Mo {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree<=16383)
 (eq:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩
theorem STM [PerfectRing F 2] (η:BF64→+*F) {S:Source F}
 {p a b c d g A B XP D G:F[X]} (f:Frame S 128 16384 (linear η AHY) (linear η ZN) p)
 (lo:4032<=S.U.natDegree) (hi:S.U.natDegree<=4224)
 (da:a.natDegree<=297) (db:b.natDegree<=297) (dc:c.natDegree<=297)
 (dd:d.natDegree<=297) (dg:g.natDegree<=297)
 (dA:A.natDegree<=297) (dB:B.natDegree<=297) (dC:XP.natDegree<=297)
 (dD:D.natDegree<=297) (dG:G.natDegree<=297)
 (eq:linear η AHY*mX a b c d g S.U (S.e^S.ℓ)+mX A B XP D G S.U (S.e^S.ℓ)=0)
 (mix:p*g=S.e*G):
 a=0/\b=0/\c=0/\d=0/\g=0/\A=0/\B=0/\XP=0/\D=0/\G=0:=by
 let h:=linear η AHY
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have dh:h.natDegree=16384:=udv η AHY 14 uhw.1 uhw.2
 change h*mX a b c d g u v+mX A B XP D G u v=0 at eq
 by_cases z:g=0
 .have zG:G=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*AMB a b c d u v+AMB A B XP D u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold mX at eq
   unfold AMB
   rw[z,zG] at eq
   linear_combination eq
  have Kw:(AMB A B XP D u v).natDegree<=16383:=by
   have su:u.natDegree<=4224:=hi
   have sv:v.natDegree<=4224:=by omega
   unfold AMB
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_
   .apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   .apply natDegree_mul_le.trans
    have hh:(B*u^2).natDegree<=B.natDegree+(u^2).natDegree:=natDegree_mul_le
    rw[natDegree_pow] at hh
    omega
   .apply natDegree_mul_le.trans
    have hh:(XP*u).natDegree<=XP.natDegree+u.natDegree:=natDegree_mul_le
    rw[natDegree_pow]
    omega
   .apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain ⟨ab,de⟩:=Mo dh Kw rel
  obtain ⟨aa,bb,cc,dd'⟩:=GAe f.un f.AsZ (by omega) db dc dd ab
  obtain ⟨xx,yy,zz,ww⟩:=GAe f.un f.AsZ (by omega) dB dC dD de
  exact ⟨aa,bb,cc,dd',z,xx,yy,zz,ww,zG⟩
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.AsZ.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have tr:linear η AHY*mX a b c d g (linear η ZN*S.e^128+p^128) (S.e^128)+
   mX A B XP D G (linear η ZN*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at eq
  rwa[f.eu,f.len] at eq
 obtain ⟨⟨i,di,pos⟩,small⟩:=S24 η f.en cp top da db dc dd dg dA dB dC dD dG z tr mix
 apply OyE f.un vn f.AsZ dh hi (by omega) da db dc dd dg dA dB dC dD dG z eq
 .exact ⟨i,by omega,pos⟩
 intro ev
 exact small (by omega) (by omega)
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
open ucw Q68
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK AHY
local notation "loK" => linear ηK ZN
private theorem P7 (f:Frame S 128 16384 hiK loK p)
 (lo:4032<=S.U.natDegree) (hi:S.U.natDegree<=4224)
 (cc:max S.e.natDegree p.natDegree<=33)
 {B:ℕ} (AQr:33+297<=B) (no:¬Witness S B)
 (w:Fin 5->Bool->K[X]) (dw:∀j i,(w j i).natDegree<=297)
 (eq:(∑j:Fin 5,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(4-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 5,(w j true+hiK*w j false)*v^j.val*S.U^(4-j.val))=0 at eq
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_four] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^4+
  (w 1 true+hiK*w 1 false)*v^1*S.U^3+(w 2 true+hiK*w 2 false)*v^2*S.U^2+
  (w 3 true+hiK*w 3 false)*v^3*S.U^1+(w 4 true+hiK*w 4 false)*v^4*S.U^0=0 at eq
 have div:S.U∣w 4 true+hiK*w 4 false:=by
  apply (f.AsZ.pow_right (n:=4)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U^3+(w 1 true+hiK*w 1 false)*v*S.U^2+
   (w 2 true+hiK*w 2 false)*v^2*S.U+(w 3 true+hiK*w 3 false)*v^3),?_⟩
  change _*v^4=_
  linear_combination eq
 have mix:p*w 4 false=S.e*w 4 true:=by
  let a:=w 4 true
  let b:=w 4 false
  have da:=dw 4 true
  have db:=dw 4 false
  change a.natDegree<=297 at da
  change b.natDegree<=297 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine ⟨1,by decide,_,ne,?_,?_⟩
   .rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans AQr))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans AQr))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain ⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp short).symm
 have rel:hiK*mX (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) S.U v+
   mX (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) S.U v=0:=by
  unfold mX
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9⟩:=STM ηK f lo hi
   (dw 0 false) (dw 1 false) (dw 2 false) (dw 3 false) (dw 4 false)
   (dw 0 true) (dw 1 true) (dw 2 true) (dw 3 true) (dw 4 true) rel mix
 intro j i
 fin_cases j<;>cases i
 .exact z0
 .exact z5
 .exact z1
 .exact z6
 .exact z2
 .exact z7
 .exact z3
 .exact z8
 .exact z4
 .exact z9
theorem Frame.uCGT (f:Frame S 128 16384 hiK loK p)
 (lo:4032<=S.U.natDegree) (hi:S.U.natDegree<=4224)
 (k n c r B:ℕ) (ek:k<=297) (ene:n=4) (ec:c<=33)
 (cc:max S.e.natDegree p.natDegree<=c)
 (AQr:33+297<=B) (pos:0<r) (low:r<=128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=udv ηK AHY 14 uhw.1 uhw.2
 by_contra no
 have e0:ABj S 1 0 c (1:K[X]):=by
  refine ⟨AFa S.e,(AiC S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,A5b,pow_one,pow_zero,mul_one,one_mul]
 have e1:ABj S 1 0 c hiK:=by
  refine ⟨AFa S.e*C hiK-AFa p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (AiC p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (AiC S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,A5b,BYq]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):ABj S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:ABj S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:ABj S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have inj (u:Fin (n+1) × I->K) (ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_+·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=P7 f lo hi (cc.trans ec) AQr no w
   (fun _ _=>(BYu _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=BhN S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
