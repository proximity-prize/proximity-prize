import ProximityPrize.SubmissionBinaryLower.Tower67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8800
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)
local notation "Low" => (linear η Cz)
local notation "High" => (linear η Kl)
local notation "Whole" => (linear η aou)
private lemma wj(w:List BF64){p:F[X]}(b:p.natDegree<64):
 acv η 6 w p=0:=by
 rw[<-aJP η 6 w]
 apply aLq
 intro j a _
 rw[coeff_zero]
 apply coeff_eq_zero_of_natDegree_lt
 exact b.trans_le (show (2:ℕ)^6<=2^j from Nat.pow_le_pow_right oQ a)
private lemma wR(w:List BF64)(c:w.length=8)(p:F[X])(n:ℕ)(b:14<=n):
 acv η 6 w (p^(2^n))=0:=by
 rw[<-aJP η 6 w]
 apply aLq
 intro j _ a
 rw[coeff_zero]
 exact a5k p n _ (Nat.not_dvd_of_pos_of_lt (by positivity)
   (Nat.pow_lt_pow_right (by decide:1 < (2:ℕ)) oT))
private lemma wn(w:List BF64)(b:w.length=8){p Q:F[X]}
 (a:Q=Low+p^128)(n:ℕ)(c:7<=n):
 acv η 6 w (Q^(2^n))=η (dot 6 w (shift n Cz)):=by
 rw[a,add_pow_char_pow _ _ 2 n,awk,ujc,ui0,
  <-pow_mul,show 128*2^n=2^(7+n) by rw[pow_add];rfl,wR η w b p _ oT,add_zero]
private lemma we(w:List BF64)(f:w.length=8){p Q:F[X]}{d c a:F}
 (b:Q=Low+p^128)
 (g:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)(j:ℕ):
 acv η 6 w (Q^(2^j))=η (dot 6 w (shift j aou))+
  (d^128)^(2^j)*η (dot 6 w (shift (7+j) Cz))+
  (c^128)^(2^j)*η (dot 6 w (shift (8+j) Cz))+
  (a^128)^(2^j)*η (dot 6 w (shift (9+j) Cz)):=by
 have e:=congrArg (fun x:F[X]=>acv η 6 w (x^(2^j))) g
 rw[e]
 simp only[add_pow_char_pow _ _ 2 j,mul_pow,<-map_pow,awk,auM]
 rw[ujc,ui0,<-pow_mul Q 128 (2^j),<-pow_mul Q 256 (2^j),<-pow_mul Q 512 (2^j),
  show 128*2^j=2^(7+j) by rw[pow_add];rfl,
  show 256*2^j=2^(8+j) by rw[pow_add];rfl,
  show 512*2^j=2^(9+j) by rw[pow_add];rfl,
  wn η w f b _ oT,wn η w f b _ oT,wn η w f b _ oT]
private def wt:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923]
private lemma w7:Fq.sq Cz=wt:=by decide+kernel
private lemma wY:shift 1 Cz=wt:=by
 rw[shift,shift,w7]
private def wv:List BF64:=[0,0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912]
private lemma ua:Fq.sq wt=wv:=by decide+kernel
private lemma wZ:shift 2 Cz=wv:=by
 rw[shift,wY,ua]
private def wx:List BF64:=[0,0,0,iU 8090118790907838002,iU 4959244458758202839,iU 8853641157121574737,iU 12242529151800618435,iU 1728827783438920413,iU 4512669367666593824,iU 13240499667915595434]
private lemma ub:Fq.sq wv=wx:=by decide+kernel
private lemma w0:shift 3 Cz=wx:=by
 rw[shift,wZ,ub]
private def wy:List BF64:=[0,0,0,0,iU 15421980679815327348,iU 11593156244546491913,iU 15127147055285575873,iU 13514467798652784003,iU 6616145302695307258,iU 7303409578921105435,iU 16394756586811552425]
private lemma uc:Fq.sq wx=wy:=by decide+kernel
private lemma w1:shift 4 Cz=wy:=by
 rw[shift,w0,uc]
private def wz:List BF64:=[0,0,0,0,0,iU 7754372533180802193,iU 13264873530831956743,iU 3101026369605225883,iU 13021247369752489007,iU 13592192480479955076,iU 15684627645196249669,iU 6369380413215208448]
private lemma ud:Fq.sq wy=wz:=by decide+kernel
private lemma w2:shift 5 Cz=wz:=by
 rw[shift,w1,ud]
private def wA:List BF64:=[0,0,0,0,0,0,iU 15776615452011589994,iU 13079965823420167971,iU 3162111720077805102,iU 12007431837923591187,iU 16458379890823481085,iU 7825478973355827276,iU 13655157781928194160]
private lemma ue:Fq.sq wz=wA:=by decide+kernel
private lemma w3:shift 6 Cz=wA:=by
 rw[shift,w2,ue]
private def wB:List BF64:=[0,0,0,0,0,0,0,iU 9006642936794939049,iU 17485441863809030196,iU 7756620742453914083,iU 13315640513145187624,iU 645572570188276247,iU 14656641305371851495,iU 17309731772907239581]
private lemma uf:Fq.sq wA=wB:=by decide+kernel
private lemma wp:shift 7 Cz=wB:=by
 rw[shift,w3,uf]
private def wC:List BF64:=[0,0,0,0,0,0,0,0,iU 14155681268398310042,iU 4768093570961159398,iU 15777439607717336542,iU 11588649885549773853,iU 469314416085789630,iU 2514096946056628260,iU 234580357044431820]
private lemma ug:Fq.sq wB=wC:=by decide+kernel
private lemma wq:shift 8 Cz=wC:=by
 rw[shift,wp,ug]
private def wD:List BF64:=[0,0,0,0,0,0,0,0,0,iU 8115916673970560366,iU 13000836206234189512,iU 7831200048784138402,iU 17893692436099738556,iU 4674332290050835599,iU 7506195669718952380,iU 4640647560743651991]
private lemma uh:Fq.sq wC=wD:=by decide+kernel
private lemma wr:shift 9 Cz=wD:=by
 rw[shift,wq,uh]
private def wu:List BF64:=[0,0,0,0,0,0,0,0,0,0,iU 14358293961445368456,iU 16349367852615466417,iU 10265668705890026344,iU 329038158298121174,iU 17677522778796951353,iU 16037440210277642832,iU 17311988268001520914]
private lemma w8:Fq.sq wD=wu:=by decide+kernel
private lemma wo:shift 10 Cz=wu:=by
 rw[shift,wr,w8]
private def wK:List BF64:=[0,0,0,0,0,0,0,0,0,0,0,iU 2361840582613399233,iU 682872207203336768,iU 15424215875157468010,iU 424058851133265864,iU 6264413031208301084,iU 2979939594631318685,iU 1608036956376980722]
private lemma w9:Fq.sq wu=wK:=by decide+kernel
private lemma wL:shift 11 Cz=wK:=by
 rw[shift,wo,w9]
private def wE:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592,iU 3017810787958839846,iU 12666161745327777090,iU 21287126141302165,iU 7182709371767623448,iU 13966579699688875611,iU 6719361696195628519,iU 10572093429410684425,iU 7504744695415444694,iU 1050218970197810201,iU 15385967976559133563,iU 6229057405042230164,iU 16943789308495292369,iU 1]
private lemma ui:Fq.sq aou=wE:=by decide+kernel
private lemma ws:shift 1 aou=wE:=by
 rw[shift,shift,ui]
private def wN:List BF64:=[0,0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967,iU 16851890254278694235,iU 7964994287021530980,iU 18104793562557845593,iU 1158801357668843734,iU 15663706472983108935,iU 8163178342325444975,iU 16730434207273269374,iU 10262198064031663792,iU 10290840101055207380,iU 6291488441990831005,iU 8065332002137880755,iU 18418815623785084859,iU 6824705927330893036,iU 1]
private lemma uj:Fq.sq wE=wN:=by decide+kernel
private lemma wM:shift 2 aou=wN:=by
 rw[shift,ws,uj]
private def wb:List BF64:=[iU 437826268999877881,iU 10131901632101555149,iU 7558228326851412661,iU 16133185933433129622,iU 1361254046464523967,iU 17296244074525965697,iU 13201516417899025056,iU 2043269809716740363]
private lemma ul:dot 6 wb Kl=iU 17685385225006127765:=by decide+kernel
private lemma um:dot 6 wb (shift 0 aou)=1:=by decide+kernel
private lemma uq:dot 6 wb (shift 1 aou)=0:=by rw[ws];decide+kernel
private lemma ur:dot 6 wb (shift 2 aou)=0:=by rw[wM];decide+kernel
private lemma us:dot 6 wb (shift 7 Cz)=0:=by rw[wp];decide+kernel
private lemma ut:dot 6 wb (shift 8 Cz)=0:=by rw[wq];decide+kernel
private lemma uu:dot 6 wb (shift 9 Cz)=0:=by rw[wr];decide+kernel
private lemma uo:dot 6 wb (shift 10 Cz)=0:=by rw[wo];decide+kernel
private lemma up:dot 6 wb (shift 11 Cz)=0:=by rw[wL];decide+kernel
private lemma w5{p Q:F[X]}{d c a:F}
 (l:p.natDegree<64)(e:Q=Low+p^128)
 (b:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)
 (j:p=High+C d*Q+C c*Q^2+C a*Q^4):
 d=η (iU 17685385225006127765):=by
 have h:=congrArg (acv η 6 wb) j
 have k:=we η wb oQ e b 0
 have f:=we η wb oQ e b 1
 have g:=we η wb oQ e b 2
 rw[wj η wb l,awk,awk,awk,ui0,auM,
  auM,auM,ul] at h
 simp only[Nat.reduceAdd,um,uq,ur,
   us,ut,uu,uo,up,
   map_zero,map_one,mul_zero,zero_add,add_zero,mul_one,pow_zero,pow_one] at k f g
 change acv η 6 wb (Q^2)=0 at f
 change acv η 6 wb (Q^4)=0 at g
 rw[k,f,g] at h
 simp only[mul_zero,add_zero,mul_one,add_zero] at h
 exact(eq_neg_of_add_eq_zero_right h.symm).trans (CharTwo.neg_eq _)
private def wc:List BF64:=[iU 14647833281996309465,iU 13637436326907355984,iU 5723503958131797450,iU 205227659386765983,iU 16262360758149674829,iU 3253758894469931964,iU 15991592443534063666,iU 10167333256749493305]
private lemma uv:dot 6 wc Kl=iU 15897984185250001353:=by decide+kernel
private lemma uw:dot 6 wc (shift 0 aou)=0:=by decide+kernel
private lemma uz:dot 6 wc (shift 1 aou)=0:=by rw[ws];decide+kernel
private lemma uA:dot 6 wc (shift 2 aou)=0:=by rw[wM];decide+kernel
private lemma uB:dot 6 wc (shift 7 Cz)=1:=by rw[wp];decide+kernel
private lemma uC:dot 6 wc (shift 8 Cz)=0:=by rw[wq];decide+kernel
private lemma uD:dot 6 wc (shift 9 Cz)=0:=by rw[wr];decide+kernel
private lemma ux:dot 6 wc (shift 10 Cz)=0:=by rw[wo];decide+kernel
private lemma uy:dot 6 wc (shift 11 Cz)=0:=by rw[wL];decide+kernel
private lemma w6{p Q:F[X]}{d c a:F}
 (l:p.natDegree<64)(e:Q=Low+p^128)
 (b:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)
 (j:p=High+C d*Q+C c*Q^2+C a*Q^4):
 d*d^128=η (iU 15897984185250001353):=by
 have h:=congrArg (acv η 6 wc) j
 have k:=we η wc oQ e b 0
 have f:=we η wc oQ e b 1
 have g:=we η wc oQ e b 2
 rw[wj η wc l,awk,awk,awk,ui0,auM,
  auM,auM,uv] at h
 simp only[Nat.reduceAdd,uw,uz,uA,
   uB,uC,uD,ux,uy,
   map_zero,map_one,mul_zero,zero_add,add_zero,mul_one,pow_zero,pow_one] at k f g
 change acv η 6 wc (Q^2)=0 at f
 change acv η 6 wc (Q^4)=0 at g
 rw[k,f,g] at h
 simp only[mul_zero,add_zero,mul_one,add_zero] at h
 exact(eq_neg_of_add_eq_zero_right h.symm).trans (CharTwo.neg_eq _)
private lemma wW:iU 17685385225006127765^128=iU 12398107660840131982:=by
 have a:iU 17685385225006127765^2=iU 268755084734901131:=by decide+kernel
 rw[show (128:ℕ)=2*64 by decide,pow_mul,a]
 have b:iU 268755084734901131^2=iU 1234185015085230898:=by decide+kernel
 rw[show (64:ℕ)=2*32 by decide,pow_mul,b]
 have c:iU 1234185015085230898^2=iU 1017386921966679219:=by decide+kernel
 rw[show (32:ℕ)=2*16 by decide,pow_mul,c]
 have d:iU 1017386921966679219^2=iU 5987616074254796146:=by decide+kernel
 rw[show (16:ℕ)=2*8 by decide,pow_mul,d]
 have e:iU 5987616074254796146^2=iU 16962255773869148383:=by decide+kernel
 rw[show (8:ℕ)=2*4 by decide,pow_mul,e]
 have f:iU 16962255773869148383^2=iU 6819168469877793039:=by decide+kernel
 rw[show (4:ℕ)=2*2 by decide,pow_mul,f]
 have g:iU 6819168469877793039^2=iU 12398107660840131982:=by decide+kernel
 exact g
private lemma w4(L H q:F[X])(d c a:F):
 L+(H+C d*q+C c*q^2+C a*q^4)^(2^7)=
  L+H^128+C (d^128)*q^128+C (c^128)*q^256+C (a^128)*q^512:=by
 rw[add_pow_char_pow _ _ 2 7,add_pow_char_pow _ _ 2 7,add_pow_char_pow _ _ 2 7]
 rw[mul_pow,mul_pow,mul_pow,<-map_pow,<-map_pow,<-map_pow,<-pow_mul q 2,<-pow_mul q 4]
 simp only[<-add_assoc]
<;>rfl
private lemma uE{L H W p q:F[X]}{d c a:F}
 (f:q=L+p^128)(b:p=H+C d*q+C c*q^2+C a*q^4)(e:W=L+H^128):
 q=W+C (d^128)*q^128+C (c^128)*q^256+C (a^128)*q^512:=by
 rw[e]
 exact f.trans ((congrArg (fun u:F[X]=>L+u^128) b).trans (w4 L H q d c a))
lemma ijl{p Q:F[X]}{d c a:F}
 (j:p.natDegree<64)(f:Q=Low+p^128)
 (b:p=High+C d*Q+C c*Q^2+C a*Q^4):False:=by
 have h:Whole=Low+High^128:=by
  have k:aou=plus Cz (shift 7 Kl):=by decide+kernel
  rw[show (128:ℕ)=2^7 by decide,ujc,k]
  unfold linear
  rw[afO]
 have e:=uE f b h
 have g:=w5 η j f e b
 have o:=w6 η j f e b
 rw[g,<-map_pow,<-map_mul] at o
 rw[wW] at o
 exact(by decide+kernel:iU 17685385225006127765*iU 12398107660840131982≠iU 15897984185250001353)
   (η.injective o)
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Polynomial Fq R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def eaW:List BF64:=[iU 3456905769171672044,iU 1531480381847689226,iU 10246111719990825576,iU 1511156941459607787]
def aWo:List BF64:=[iU 15508660032222829559,iU 15979179497964146737,iU 704623647607385206]
private lemma wT:Fq.sq co1=plus (plus eaW
 (Fq.scale (iU 12671596527674706097) co0))
 (Fq.scale (iU 15132176832805074155) co1):=by decide+kernel
private lemma wS:brc=plus aWo (Fq.scale (iU 14095088968956176627) eaW):=by decide+kernel
structure dRh {l y:F[X]}(s:Basis l y) where
 w:F[X]
 t:F[X]
 a:F
 b:F
 c:F
 dw:w.natDegree=8
 dt:t.natDegree=4
 mid:s.v^2=w+C a*s.u+C b*s.v
 top:s.z=t+C c*w
def tail(η:BF64 →+* F):dRh (basis η) where
 w:=linear η eaW
 t:=linear η aWo
 a:=η (iU 12671596527674706097)
 b:=η (iU 15132176832805074155)
 c:=η (iU 14095088968956176627)
 dw:=Kt η eaW 3 oQ (by decide+kernel)
 dt:=Kt η aWo 2 oQ (by decide+kernel)
 mid:=by
  change (linear η co1)^2=_
  unfold linear
  rw[<-lsq,wT,afO,afO,amJ,amJ]
  rfl
 top:=by
  change linear η brc=_
  unfold linear
  rw[wS,afO,amJ]
  rfl
def GW(a b c d e x z:F[X]):F[X]:=
 a*x^4+b*x^3*z+c*x^2*z^2+d*x*z^3+e*z^4
variable {l y:F[X]}(s:Basis l y)
def Small(n:F[X]):Prop:=∃a b:F[X],L2 s a/\Flat b/\n=a+b*s.v
lemma cVS{n:F[X]}(c:Small s n):L3 s n:=by
 obtain⟨a,b,ha,hb,rfl⟩:=c
 exact⟨a,b,ha,(bAD l).lift (ay9.lift hb l) s.u,rfl⟩
variable [PerfectRing F 2]
lemma gyy:l^4=s.v+C s.b*l+C s.c*s.u+(C s.a)^2*l^2+(s.q^128)^2:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,s.low,
  add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,s.mid,s.low]
<;>ring
lemma dw6{a b c d e:F[X]}
 (h:Flat a)(m:Flat b)(n:Flat c)(o:Flat d)(t:Flat e):
 Small s (GW a b c d e l 1):=by
 have j:=bAD l
 have f:=bnm s
 have p:L2 s (a*l):=dGU s (ay9.lift h l)
 have q:L2 s (a*s.u):=j.times (ay9.lift h l) s.u
 have r:L2 s (a*l^2):=eoo s (ay9.lift h l)
 have k:L2 s (a*(s.q^128)^2):=j.lift
  (ay9.lift (ay9.sc h ⟨s.q^2,by rw[<-pow_mul,<-pow_mul]⟩) l) s.u
 have g:=f.add (f.add (f.add (f.add (f.scale p s.b) (f.scale q s.c))
  (f.scale r (s.a^2))) k) (eqr s m n o t)
 refine⟨_,a,g,h,?_⟩
 unfold GW XL
 rw[gyy s,map_pow]
 ring
variable (r:dRh s)
abbrev L4{l y:F[X]}{s:Basis l y}(r:dRh s):F[X]->Prop:=aCQ (L3 s) r.w
lemma cxk:bP6 (L4 r):=(close3 s).lU r.w
lemma hSA:bip (L4 r) 8:=bip.down (d:=8) oQ (eh3 s) r.w r.dw
lemma eDf{n:F[X]}(c:Small s n):L3 s (n*l):=by
 obtain⟨a,b,ha,hb,rfl⟩:=c
 rw[add_mul,mul_right_comm b s.v l]
 exact(close3 s).add (dDG s ha) ((bnm s).times
   ((bAD l).lift (ay9.times hb l) s.u) s.v)
lemma gbU{n:F[X]}(c:Small s n):L3 s (n*s.u):=by
 obtain⟨a,b,ha,hb,rfl⟩:=c
 rw[add_mul,mul_right_comm b s.v s.u]
 exact(close3 s).add (cdR s ha) ((bnm s).times
   ((bAD l).times (ay9.lift hb l) s.u) s.v)
lemma jc3{n:F[X]}(g:Small s n):L4 r (n*s.v):=by
 obtain⟨a,b,ha,hb,rfl⟩:=g
 have e:=bnm s
 have c:=close3 s
 have f:=cxk s r
 have d:L2 s b:=(bAD l).lift (ay9.lift hb l) s.u
 rw[add_mul,mul_assoc,<-_root_.sq,r.mid,mul_add,mul_add,mul_left_comm b (C r.a),mul_left_comm b (C r.b)]
 exact f.add (c.lift (e.times ha s.v) r.w)
  (f.add (f.add (c.times (e.lift d s.v) r.w)
   (c.lift (c.scale (cdR s d) r.a) r.w))
   (c.lift (c.scale (e.times d s.v) r.b) r.w))
lemma mmJ{n u:F[X]}(h:Small s n)(j:Small s u):
 ∃b:F[X],L4 r b/\y*n+u=r.t*n+b:=by
 have a:=close3 s
 have f:=cxk s r
 refine⟨_,f.add (f.add (f.add (f.add
  (a.lift (a.scale (eDf s h) s.d) r.w)
  (a.lift (a.scale (gbU s h) s.e) r.w))
  (f.scale (jc3 s r h) s.g))
  (f.scale (a.times (cVS s h) r.w) r.c))
  (a.lift (cVS s j) r.w),?_⟩
 linear_combination n*s.top+n*r.top
include r in
lemma jRi{n u p e:F[X]}(g:Small s n)(l:Small s u)
 (j:n≠0)(f:e≠0)(d:p*n=e*(y*n+u)):
 ∃i:ℕ,p.natDegree=e.natDegree+4*i/\0 < i:=by
 obtain⟨b,hb,ee⟩:=mmJ s r g l
 have v:r.t≠0:=by intro z;have:=r.dt;rw[z,natDegree_zero] at this;omega
 have dt:(r.t*n).natDegree=4+n.natDegree:=by rw[natDegree_mul v j,r.dt]
 have x:16∣n.natDegree:=eh3 s (cVS s g)
 have w:8∣b.natDegree:=hSA s r hb
 have o:(r.t*n).natDegree≠b.natDegree:=by omega
 have c:4∣(r.t*n+b).natDegree/\4+n.natDegree<=(r.t*n+b).natDegree:=by
  rcases lt_or_gt_of_ne o with m|k
  ·rw[natDegree_add_eq_right_of_natDegree_lt m];omega
  rw[natDegree_add_eq_left_of_natDegree_lt k];omega
 have a:r.t*n+b≠0:=by intro z;rw[z,natDegree_zero] at c;omega
 rw[ee] at d
 have q:p≠0:=left_ne_zero_of_mul (d.symm ▸ mul_ne_zero f a)
 have h:=congrArg Polynomial.natDegree d
 rw[natDegree_mul q j,natDegree_mul f a] at h
 exact⟨(p.natDegree-e.natDegree)/4,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Polynomial Fq R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]{l y:F[X]}
private lemma wf{a b:F[X]}(f:Flat a)(db:b.natDegree<128)
 {m i:ℕ}(l:128∣m)(k:i<128):
 (a*b).coeff (m+i)=a.coeff m*b.coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (m,i)]
 ·rintro⟨u,v⟩ mem ne
  have h:u+v=m+i:=Finset.mem_antidiagonal.mp mem
  change a.coeff u*b.coeff v=0
  by_cases d:a.coeff u=0
  ·rw[d,zero_mul]
  by_cases e:b.coeff v=0
  ·rw[e,mul_zero]
  have g:=le_natDegree_of_ne_zero e
  obtain⟨q,rfl⟩:=f
  obtain⟨j,hj,_⟩:=uiL q 7 u d
  norm_num at hj
  apply False.elim
  apply ne
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)
 ·intro c
  exact False.elim (c (Finset.mem_antidiagonal.mpr rfl))
private lemma wV{N x a b c d e r s t u v:F[X]}
 (k:Flat N)(l:Flat a)(n:Flat b)(o:Flat c)(p:Flat d)(q:Flat e)
 (E:x.natDegree<128)(w:r.natDegree<128)(y:s.natDegree<128)
 (A:t.natDegree<128)(B:u.natDegree<128)(D:v.natDegree<128)
 (j:N*x=a*r+b*s+c*t+d*u+e*v){m:ℕ}(g:128∣m):
 C (N.coeff m)*x=C (a.coeff m)*r+C (b.coeff m)*s+C (c.coeff m)*t+
   C (d.coeff m)*u+C (e.coeff m)*v:=by
 ext i
 simp only[coeff_add,coeff_C_mul]
 by_cases f:i<128
 ·have h:=congrArg (fun z:F[X]=>z.coeff (m+i)) j
  rw[wf k E g f,coeff_add,coeff_add,coeff_add,coeff_add,
    wf l w g f,wf n y g f,wf o A g f,wf p B g f,wf q D g f] at h
  exact h
 rw[coeff_eq_zero_of_natDegree_lt (by omega:x.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:r.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:s.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:t.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:u.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:v.natDegree < i)]
 ring
def bcO(s:Basis l y)(a b c d e:F[X]):=
 a*s.v+b*(l*s.u)+c*s.u+d*l+e
variable (s:Basis l y)
lemma in7{N a b c d g p e:F[X]}
 (q:Flat N)(t:Flat a)(w:Flat b)(x:Flat c)(H:Flat d)(I:Flat g)
 (M:N≠0)(dy:y.natDegree=64)(T:p.natDegree<=33)(S:e.natDegree<=1)
 (h:p*N=e*(y*N+bcO s a b c d g)):
 ∃A B D E G:F,p=e*(y+bcO s (C A) (C B) (C D) (C E) (C G)):=by
 have dl:=s.dl
 have du:=s.du
 have dv:=s.dv
 have J:N*(p-e*y)=a*(e*s.v)+b*(e*(l*s.u))+c*(e*s.u)+d*(e*l)+g*e:=by
  unfold bcO at h
  linear_combination h
 have R:(l*s.u).natDegree<=96:=natDegree_mul_le.trans oT
 have Q:(e*y).natDegree<=65:=natDegree_mul_le.trans oT
 have r:(p-e*y).natDegree<128:=(natDegree_sub_le p (e*y)).trans_lt oT
 have j:(e*s.v).natDegree<128:=natDegree_mul_le.trans_lt oT
 have k:(e*(l*s.u)).natDegree<128:=natDegree_mul_le.trans_lt oT
 have n:(e*s.u).natDegree<128:=natDegree_mul_le.trans_lt oT
 have o:(e*l).natDegree<128:=natDegree_mul_le.trans_lt oT
 let m:=N.natDegree
 let z:=N.coeff m
 have P:z≠0:=leadingCoeff_ne_zero.mpr M
 have f:=wV q t w x H I
  r j k n o oT J (cP6 q)
 refine⟨z⁻¹*a.coeff m,z⁻¹*b.coeff m,z⁻¹*c.coeff m,z⁻¹*d.coeff m,z⁻¹*g.coeff m,?_⟩
 have O:C z⁻¹*C z=(1:F[X]):=by rw[<-map_mul,inv_mul_cancel₀ P,map_one]
 change C z*(p-e*y)=C (a.coeff m)*(e*s.v)+C (b.coeff m)*(e*(l*s.u))+
   C (c.coeff m)*(e*s.u)+C (d.coeff m)*(e*l)+C (g.coeff m)*e at f
 unfold bcO
 simp only[map_mul]
 linear_combination C z⁻¹*f-(p-e*y)*O
private lemma wi{P:F[X]->Prop}{k:ℕ}(c:0<k)(b:bip P (2*k))
 {r u v:F[X]}(du:u.natDegree=k)(d:P r)(f:P v)
 (a:r+v*u=0):r=0/\v=0:=by
 by_cases z:v=0
 ·exact⟨by simpa [z] using a,z⟩
 have j:u≠0:=by intro g;rw[g,natDegree_zero]at du;omega
 have h:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left a)
 rw[natDegree_neg,natDegree_mul z j,du] at h
 obtain⟨x,hx⟩:=b d
 obtain⟨y,hy⟩:=b f
 have e:k*(2*x)=k*(2*y+1):=by
  rw[hx,hy] at h
  linear_combination h
 have:=Nat.eq_of_mul_eq_mul_left c e
 omega
lemma iCC{a b c d e:F[X]}
 (q:Flat a)(g:Flat b)(n:Flat c)(o:Flat d)(p:Flat e)
 (f:bcO s a b c d e=0):a=0/\b=0/\c=0/\d=0/\e=0:=by
 have r:=bAD l
 have t:bip (L1 l) 64:=bip.down (d:=64) oQ cP6 l s.dl
 have u:L1 l (e+d*l):=⟨_,_,p,o,rfl⟩
 have v:L1 l (c+b*l):=⟨_,_,n,g,rfl⟩
 have w:L2 s (e+d*l+(c+b*l)*s.u):=⟨_,_,u,v,rfl⟩
 have z:L2 s a:=r.lift (ay9.lift q l) s.u
 have h:e+d*l+(c+b*l)*s.u+a*s.v=0:=by
  unfold bcO at f
  linear_combination f
 obtain⟨m,za⟩:=wi (k:=16) oQ (fv2 s) s.dv w z h
 obtain⟨i,j⟩:=wi (k:=32) oQ t s.du u v m
 obtain⟨ze,zd⟩:=wi (k:=64) oQ cP6 s.dl p o i
 obtain⟨zc,zb⟩:=wi (k:=64) oQ cP6 s.dl n g j
 exact⟨za,zb,zc,zd,ze⟩
variable [PerfectRing F 2]
private lemma wh{x z:F[X]}(a:Flat x)(b:Flat z)(c:F):Flat (x-C c*z):=by
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 exact ay9.add a (ay9.scale b c)
lemma iF3{N a b c d g p e:F[X]}
 (k:Flat N)(t:Flat a)(x:Flat b)(z:Flat c)(H:Flat d)(I:Flat g)
 (U:N≠0)(q:e≠0)(dy:y.natDegree=64)(M:p.natDegree<=33)(R:e.natDegree<=1)
 (m:p*N=e*(y*N+bcO s a b c d g)):
 ∃A D E G:F,a=C A*N/\b=0/\c=C D*N/\d=C E*N/\g=C G*N /\
  p=e*(y+bcO s (C A) 0 (C D) (C E) (C G)):=by
 obtain⟨A,B,D,E,G,h⟩:=in7 s k t x z H I U dy M R m
 have u:bcO s a b c d g=bcO s (C A) (C B) (C D) (C E) (C G)*N:=by
  apply mul_left_cancel₀ q
  linear_combination N*h-m
 have w:bcO s (a-C A*N) (b-C B*N) (c-C D*N) (d-C E*N) (g-C G*N)=0:=by
  unfold bcO at u ⊢
  linear_combination u
 obtain⟨z1,z2,z3,z4,z5⟩:=iCC s (wh t k A) (wh x k B)
  (wh z k D) (wh H k E) (wh I k G) w
 have Q:B=0:=by
  by_contra T
  have J:l≠0:=by intro n;have:=s.dl;rw[n,natDegree_zero] at this;omega
  have O:s.u≠0:=by intro n;have:=s.du;rw[n,natDegree_zero] at this;omega
  let r:=y+C A*s.v+C D*s.u+C E*l+C G
  have V:r.natDegree<=64:=by
   unfold r
   apply(natDegree_add_le _ _).trans
   refine max_le ?_ (by simp)
   apply(natDegree_add_le _ _).trans
   refine max_le ?_ ((natDegree_C_mul_le _ _).trans s.dl.le)
   apply(natDegree_add_le _ _).trans
   refine max_le ?_ ((natDegree_C_mul_le _ _).trans (by rw[s.du];decide))
   exact(natDegree_add_le _ _).trans (max_le dy.le ((natDegree_C_mul_le _ _).trans (by rw[s.dv];decide)))
  have P:(C B*(l*s.u)).natDegree=96:=by
   rw[natDegree_mul (C_ne_zero.mpr T) (mul_ne_zero J O),natDegree_C,
    natDegree_mul J O,s.dl,s.du]
  have f:(r+C B*(l*s.u)).natDegree=96:=
   (natDegree_add_eq_right_of_natDegree_lt oT).trans P
  have o:r+C B*(l*s.u)≠0:=by intro j;rw[j,natDegree_zero] at f;omega
  have S:p=e*(r+C B*(l*s.u)):=by
   unfold r
   unfold bcO at h
   linear_combination h
  rw[S,natDegree_mul q o,f] at M
  omega
 rw[Q,map_zero] at h z2
 rw[zero_mul,sub_zero] at z2
 exact⟨A,D,E,G,sub_eq_zero.mp z1,z2,sub_eq_zero.mp z3,sub_eq_zero.mp z4,sub_eq_zero.mp z5,h⟩
private def k2(a b c:F[X]):F[X]:=c+b*C s.a+a*(C s.a)^2
private def k1(a b c d:F[X]):F[X]:=d+a*C s.b+b*s.q^128+k2 s a b c*C s.a
private def k0(a b c g:F[X]):F[X]:=g+a*(s.q^128)^2+k2 s a b c*s.q^128
lemma ioI(a b c d g:F[X]):
 GW a b c d g l 1=
  bcO s a b (k2 s a b c+a*C s.c) (k1 s a b c d) (k0 s a b c g):=by
 unfold GW bcO k1 k0 k2
 linear_combination a*gyy s+(b*l+c+b*C s.a+a*(C s.a)^2)*s.low
private lemma wg{a:F[X]}(c:Flat a)(b:F):Flat (a*C b):=by
 rw[mul_comm]
 exact ay9.scale c b
include s in
lemma isN{N a b c d g p e:F[X]}
 (v:Flat N)(k:Flat a)(o:Flat b)(w:Flat c)(x:Flat d)(z:Flat g)
 (B:N≠0)(u:e≠0)(dy:y.natDegree=64)(H:p.natDegree<=33)(t:e.natDegree<=1)
 (m:p*N=e*(y*N+GW a b c d g l 1)):
 ∃A D E:F,a=C A*N/\b=0/\c=C D*N/\d=C E*N /\ ∃P:F[X],p=e*P:=by
 rw[ioI s] at m
 have n:Flat (s.q^128):=⟨_,rfl⟩
 have r:Flat (k2 s a b c):=by
  unfold k2
  rw[<-map_pow]
  exact ay9.add (ay9.add w (wg o s.a)) (wg k (s.a^2))
 have j:=ay9.add r (wg k s.c)
 have h:Flat (k1 s a b c d):=ay9.add
  (ay9.add (ay9.add x (wg k s.b)) (ay9.sc o n)) (wg r s.a)
 have f:Flat (k0 s a b c g):=by
  unfold k0
  rw[_root_.sq]
  exact ay9.add (ay9.add z (ay9.sc k (ay9.sc n n)))
    (ay9.sc r n)
 obtain⟨A,D,E,G,za,zb,zc,zd,_,jp⟩:=
  iF3 s v k o j h f B u dy H t m
 refine⟨A,D-A*s.c-A*s.a^2,E-A*s.b-(D-A*s.c)*s.a,za,zb,?_,?_,_,jp⟩
 ·unfold k2 at zc
  simp only[map_sub,map_mul,map_pow]
  linear_combination zc-(C s.c+(C s.a)^2)*za-C s.a*zb
 ·unfold k1 at zd
  simp only[map_sub,map_mul]
  linear_combination zd-C s.a*zc-(C s.b-C s.c*C s.a)*za-s.q^128*zb
lemma l6C(η:BF64 →+* F){N a b c d g p e:F[X]}
 (u:Flat N)(v:Flat a)(w:Flat b)(x:Flat c)(B:Flat d)(G:Flat g)
 (r:N≠0)(k:e≠0)(s:p.natDegree<=33)(t:e.natDegree<=1)
 (f:p*N=e*(linear η abh*N+GW a b c d g (linear η Cz) 1))
 (top:N*(e^128)^4*(linear η abF)^128+GW a b c d g (p^128) (e^128)=0):
 False:=by
 let l:=linear η Cz
 let y:=linear η abh
 let h:=linear η abF
 obtain⟨A,D,E,za,zb,zc,zd,P,jp⟩:=
  isN (basis η) u v w x B G r k
   (Kt η abh 6 oQ (by decide+kernel)) s t f
 have j:P.natDegree<64:=by
  by_cases z:P=0
  ·rw[z,natDegree_zero];decide
  rw[jp,natDegree_mul k z] at s
  omega
 have o:P*N=y*N+GW a b c d g l 1:=by
  apply mul_left_cancel₀ k
  rw[<-mul_assoc,<-jp]
  exact f
 have H:N*h^128+GW a b c d g (P^128) 1=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 128 k))
  rw[jp,mul_pow] at top
  rw[mul_zero]
  unfold h GW
  unfold GW at top
  linear_combination top
 refine ijl η (Q:=l+P^128) (d:=E) (c:=D) (a:=A) j rfl ?_
 rw[ukN.split]
 change P=y+h^128+C E*(l+P^128)+C D*(l+P^128)^2+C A*(l+P^128)^4
 have q:N*h^128=GW a b c d g (P^128) 1:=
  (eq_neg_of_add_eq_zero_left H).trans (CharTwo.neg_eq _)
 rw[za,zb,zc,zd] at o q
 have m:(l+P^128)^2=l^2+(P^128)^2:=add_pow_char_pow _ _ 2 1
 have n:(l+P^128)^4=l^4+(P^128)^4:=add_pow_char_pow _ _ 2 2
 rw[m,n]
 apply mul_left_cancel₀ r
 unfold GW at o q
 linear_combination o-q-(C E*P^128+C D*(P^128)^2+C A*(P^128)^4)*CharTwo.add_self_eq_zero N
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Fq Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private lemma wd{x y a r:F[X]}(b:IsCoprime y x)
 (dy:1600<y.natDegree)(c:a.natDegree<=1600)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have g:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra d
  exact(not_le.mpr dy) ((natDegree_le_of_dvd g d).trans c)
 have f:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact⟨z,(mul_eq_zero.mp e).resolve_right f⟩
private lemma wF{k j h g f d c b a x y:F[X]}(e:IsCoprime y x)(dy:1600<y.natDegree)
 (l:k.natDegree<=1600)
 (m:j.natDegree<=1600)
 (n:h.natDegree<=1600)
 (o:g.natDegree<=1600)
 (p:f.natDegree<=1600)
 (q:d.natDegree<=1600)
 (s:c.natDegree<=1600)
 (t:b.natDegree<=1600)
 (u:a.natDegree<=1600)
 (v:k*x^8+j*x^7*y+h*x^6*y^2+g*x^5*y^3+f*x^4*y^4+d*x^3*y^5+c*x^2*y^6+b*x*y^7+a*y^8=0):
 k=0/\j=0/\h=0/\g=0/\f=0/\d=0/\c=0/\b=0/\a=0:=by
 obtain⟨zb0,z⟩:=wd (r:=j*x^7+h*x^6*y+g*x^5*y^2+f*x^4*y^3+d*x^3*y^4+c*x^2*y^5+b*x*y^6+a*y^7) e dy l 8 (by linear_combination v)
 obtain⟨zb1,z⟩:=wd (r:=h*x^6+g*x^5*y+f*x^4*y^2+d*x^3*y^3+c*x^2*y^4+b*x*y^5+a*y^6) e dy m 7 (by linear_combination z)
 obtain⟨zb2,z⟩:=wd (r:=g*x^5+f*x^4*y+d*x^3*y^2+c*x^2*y^3+b*x*y^4+a*y^5) e dy n 6 (by linear_combination z)
 obtain⟨zb3,z⟩:=wd (r:=f*x^4+d*x^3*y+c*x^2*y^2+b*x*y^3+a*y^4) e dy o 5 (by linear_combination z)
 obtain⟨zb4,z⟩:=wd (r:=d*x^3+c*x^2*y+b*x*y^2+a*y^3) e dy p 4 (by linear_combination z)
 obtain⟨zb5,z⟩:=wd (r:=c*x^2+b*x*y+a*y^2) e dy q 3 (by linear_combination z)
 obtain⟨zb6,z⟩:=wd (r:=b*x+a*y) e dy s 2 (by linear_combination z)
 obtain⟨zb7,z⟩:=wd (r:=a) e dy t 1 (by linear_combination z)
 exact⟨zb0,zb1,zb2,zb3,zb4,zb5,zb6,zb7,z⟩
lemma mGt{A B C D E G H I J M N O P Q R S T U V W x y:F[X]}(cp:IsCoprime y x)(wa:1600<max x.natDegree y.natDegree)
 (a:A.natDegree<=800)
 (b:B.natDegree<=800)
 (c:C.natDegree<=800)
 (d:D.natDegree<=800)
 (e:E.natDegree<=800)
 (f:G.natDegree<=800)
 (g:H.natDegree<=800)
 (h:I.natDegree<=800)
 (j:J.natDegree<=800)
 (k:M.natDegree<=800)
 (m:N.natDegree<=800)
 (n:O.natDegree<=800)
 (o:P.natDegree<=800)
 (p:Q.natDegree<=800)
 (q:R.natDegree<=800)
 (r:S.natDegree<=800)
 (s:T.natDegree<=800)
 (t:U.natDegree<=800)
 (v:V.natDegree<=800)
 (w:W.natDegree<=800)
 (eq:GW A B C D E x y*GW S T U V W x y=GW G H I J M x y*GW N O P Q R x y)(l:F[X]):
 GW A B C D E l 1*GW S T U V W l 1=GW G H I J M l 1*GW N O P Q R l 1:=by
 unfold GW at *
 let i:=(A*S)-(G*N)
 have h0:i.natDegree<=1600:=by
  unfold i
  exact(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a r)) (natDegree_mul_le.trans (Nat.add_le_add f m)))
 let q1:=(A*T+B*S)-(G*O+H*N)
 have h1:q1.natDegree<=1600:=by
  unfold q1
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a s)) (natDegree_mul_le.trans (Nat.add_le_add b r)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add f n)) (natDegree_mul_le.trans (Nat.add_le_add g m)))))
 let q2:=(A*U+B*T+C*S)-(G*P+H*O+I*N)
 have h2:q2.natDegree<=1600:=by
  unfold q2
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a t)) (natDegree_mul_le.trans (Nat.add_le_add b s)))) (natDegree_mul_le.trans (Nat.add_le_add c r)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add f o)) (natDegree_mul_le.trans (Nat.add_le_add g n)))) (natDegree_mul_le.trans (Nat.add_le_add h m)))))
 let q3:=(A*V+B*U+C*T+D*S)-(G*Q+H*P+I*O+J*N)
 have h3:q3.natDegree<=1600:=by
  unfold q3
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a v)) (natDegree_mul_le.trans (Nat.add_le_add b t)))) (natDegree_mul_le.trans (Nat.add_le_add c s)))) (natDegree_mul_le.trans (Nat.add_le_add d r)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add f p)) (natDegree_mul_le.trans (Nat.add_le_add g o)))) (natDegree_mul_le.trans (Nat.add_le_add h n)))) (natDegree_mul_le.trans (Nat.add_le_add j m)))))
 let q4:=(A*W+B*V+C*U+D*T+E*S)-(G*R+H*Q+I*P+J*O+M*N)
 have h4:q4.natDegree<=1600:=by
  unfold q4
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a w)) (natDegree_mul_le.trans (Nat.add_le_add b v)))) (natDegree_mul_le.trans (Nat.add_le_add c t)))) (natDegree_mul_le.trans (Nat.add_le_add d s)))) (natDegree_mul_le.trans (Nat.add_le_add e r)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add f q)) (natDegree_mul_le.trans (Nat.add_le_add g p)))) (natDegree_mul_le.trans (Nat.add_le_add h o)))) (natDegree_mul_le.trans (Nat.add_le_add j n)))) (natDegree_mul_le.trans (Nat.add_le_add k m)))))
 let q5:=(B*W+C*V+D*U+E*T)-(H*R+I*Q+J*P+M*O)
 have h5:q5.natDegree<=1600:=by
  unfold q5
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add b w)) (natDegree_mul_le.trans (Nat.add_le_add c v)))) (natDegree_mul_le.trans (Nat.add_le_add d t)))) (natDegree_mul_le.trans (Nat.add_le_add e s)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add g q)) (natDegree_mul_le.trans (Nat.add_le_add h p)))) (natDegree_mul_le.trans (Nat.add_le_add j o)))) (natDegree_mul_le.trans (Nat.add_le_add k n)))))
 let q6:=(C*W+D*V+E*U)-(I*R+J*Q+M*P)
 have h6:q6.natDegree<=1600:=by
  unfold q6
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add c w)) (natDegree_mul_le.trans (Nat.add_le_add d v)))) (natDegree_mul_le.trans (Nat.add_le_add e t)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add h q)) (natDegree_mul_le.trans (Nat.add_le_add j p)))) (natDegree_mul_le.trans (Nat.add_le_add k o)))))
 let q7:=(D*W+E*V)-(J*R+M*Q)
 have h7:q7.natDegree<=1600:=by
  unfold q7
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add d w)) (natDegree_mul_le.trans (Nat.add_le_add e v)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add j q)) (natDegree_mul_le.trans (Nat.add_le_add k p)))))
 let q8:=(E*W)-(M*R)
 have h8:q8.natDegree<=1600:=by
  unfold q8
  exact(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add e w)) (natDegree_mul_le.trans (Nat.add_le_add k q)))
 have z:i=0/\q1=0/\q2=0/\q3=0/\q4=0/\q5=0/\q6=0/\q7=0/\q8=0:=by
  rcases lt_max_iff.mp wa with u|u
  ·obtain⟨z8,z7,z6,z5,z4,z3,z2,z1,z0⟩:=wF cp.symm u h8 h7 h6 h5 h4 h3 h2 h1 h0 (by
    unfold i q1 q2 q3 q4 q5 q6 q7 q8
    linear_combination eq)
   exact⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩
  apply wF cp u h0 h1 h2 h3 h4 h5 h6 h7 h8
  unfold i q1 q2 q3 q4 q5 q6 q7 q8
  linear_combination eq
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩:=z
 unfold i at z0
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
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Fq Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
lemma upO(i:ℕ)(p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro⟨u,v⟩ mem
  have a:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain⟨k,hk,_⟩:=uiL q 7 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro⟨u,v⟩ mem
 have a:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 ·rw[z,mul_zero]
 obtain⟨k,hk,_⟩:=uiL q 7 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private lemma wP[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain⟨a,ea⟩:=hp
  obtain⟨b,eb⟩:=hq
  exact⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases e:n%128=i
  ·have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
lemma uoY[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩:=wP i p
 refine⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
lemma hPR(p:F[X]):(∑i∈Finset.range 128,residue 128 i p)=p:=by
 ext k
 rw[finsetSum_coeff]
 simp only[coeff_residue]
 rw[Finset.sum_ite_eq]
 exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ oQ))
private lemma wO{c d e f g l:F[X]}(a:GW c d e f g l 1≠0):
 ∃i:ℕ,GW (residue 128 i c) (residue 128 i d) (residue 128 i e) (residue 128 i f) (residue 128 i g) l 1≠0:=by
 by_contra! h
 apply a
 have b:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold GW at b ⊢
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,hPR] at b
 exact b
private lemma wG{g h j k l m n o q r:F[X]}{i:ℕ}(p e:F[X])
 (a:residue 128 i g=Polynomial.X^i*m^128)
 (b:residue 128 i h=Polynomial.X^i*n^128)
 (c:residue 128 i j=Polynomial.X^i*o^128)
 (d:residue 128 i k=Polynomial.X^i*q^128)
 (f:residue 128 i l=Polynomial.X^i*r^128):
 residue 128 i (GW g h j k l (p^128) (e^128))=
  Polynomial.X^i*GW (m^128) (n^128) (o^128) (q^128) (r^128) (p^128) (e^128):=by
 have s (u:F[X]):(u^128)^2=(u^2)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have t (u:F[X]):(u^128)^3=(u^3)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have v (u:F[X]):(u^128)^4=(u^4)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 unfold GW
 rw[residue_add,residue_add,residue_add,residue_add,s p,s e,t p,t e,v p,v e,upO,upO,upO,upO,upO,upO,upO,upO,a,b,c,d,f]
 ring
lemma mgO[PerfectRing F 2](η:BF64 →+* F){c d f g j n o r s t p e:F[X]}
 (P:e≠0)(cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (w:c.natDegree<=800)
 (A:d.natDegree<=800)
 (B:f.natDegree<=800)
 (C:g.natDegree<=800)
 (D:j.natDegree<=800)
 (E:n.natDegree<=800)
 (G:o.natDegree<=800)
 (H:r.natDegree<=800)
 (I:s.natDegree<=800)
 (J:t.natDegree<=800)
 (k:GW c d f g j (linear η Cz) 1≠0)
 (Q:GW c d f g j (p^128) (e^128)*(linear η abF)^128+
  GW n o r s t (p^128) (e^128)=0)
 (O:p*GW c d f g j (linear η Cz) 1=e*(linear η abh*GW c d f g j (linear η Cz) 1+
  GW n o r s t (linear η Cz) 1)):
 (∃i:ℕ,p.natDegree=e.natDegree+4*i/\0 < i) /\
 (p.natDegree<=33->e.natDegree<=1->c=0->d=0->f=0->g=0->False):=by
 let l:=linear η Cz
 let y:=linear η abh
 let h:=linear η abF
 obtain⟨i,hi⟩:=wO k
 obtain⟨a0,ea0,da0⟩:=uoY i c
 obtain⟨a1,ea1,da1⟩:=uoY i d
 obtain⟨a2,ea2,da2⟩:=uoY i f
 obtain⟨a3,ea3,da3⟩:=uoY i g
 obtain⟨a4,ea4,da4⟩:=uoY i j
 obtain⟨b0,eb0,db0⟩:=uoY i n
 obtain⟨b1,eb1,db1⟩:=uoY i o
 obtain⟨b2,eb2,db2⟩:=uoY i r
 obtain⟨b3,eb3,db3⟩:=uoY i s
 obtain⟨b4,eb4,db4⟩:=uoY i t
 let M:=GW (a0^128) (a1^128) (a2^128) (a3^128) (a4^128)
 let T:=GW (b0^128) (b1^128) (b2^128) (b3^128) (b4^128)
 have v:M l 1≠0:=by
  rw[ea0,ea1,ea2,ea3,ea4] at hi
  intro N
  apply hi
  unfold M GW at N
  unfold GW
  unfold l at N
  linear_combination Polynomial.X^i*N
 have u:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) Q
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,upO,wG _ _ ea0 ea1 ea2 ea3 ea4,wG _ _ eb0 eb1 eb2 eb3 eb4,
    rz,mul_assoc,<-mul_add] at q
  exact(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have R:GW c d f g j l 1*T l 1=GW n o r s t l 1*M l 1:=by
  unfold M T
  apply mGt cp top w A B C D E G H I J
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
  unfold M T h at u
  linear_combination GW c d f g j (p^128) (e^128)*u-
    GW (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (p^128) (e^128)*Q
 have a:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ k
  change GW c d f g j l 1*_=GW c d f g j l 1*_
  unfold l at R ⊢
  unfold y
  linear_combination M (linear η Cz) 1*O-e*R
 refine⟨jRi (basis η) (tail η) (dw6 (basis η) ⟨a0,rfl⟩ ⟨a1,rfl⟩ ⟨a2,rfl⟩ ⟨a3,rfl⟩ ⟨a4,rfl⟩)
  (dw6 (basis η) ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩) v P a,?_⟩
 intro pd ed z0 z1 z2 z3
 have S:a0^128=0:=by
  rw[z0] at ea0
  have m:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[m] at ea0
  exact(mul_eq_zero.mp ea0.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have U:a1^128=0:=by
  rw[z1] at ea1
  have m:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[m] at ea1
  exact(mul_eq_zero.mp ea1.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have V:a2^128=0:=by
  rw[z2] at ea2
  have m:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[m] at ea2
  exact(mul_eq_zero.mp ea2.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have W:a3^128=0:=by
  rw[z3] at ea3
  have m:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[m] at ea3
  exact(mul_eq_zero.mp ea3.symm).resolve_left (pow_ne_zero i X_ne_zero)
 unfold M GW at v
 unfold M at a u
 have b (x y:F[X]):GW (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) x y=a4^128*y^4:=by
  unfold GW;rw[S,U,V,W];ring
 rw[b,one_pow,mul_one] at a
 rw[b] at u
 rw[S,U,V,W] at v
 have n4:a4^128≠0:=by intro z;apply v;rw[z];ring
 exact l6C η ⟨a4,rfl⟩ ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩ n4 P pd ed a u
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 6500000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Fq Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma wk(a b c d g l x z:F[X]):
 GW a b c d g (l*z+x) z=
 GW a b (b*l+c) (b*l^2+d) (GW a b c d g l 1) x z:=by
 have e:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 have f:(l*z+x)^4=(l*z)^4+x^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,e,CharTwo.add_sq,pow_mul,pow_mul]
 unfold GW
 rw[f,pow_succ (l*z+x) 2,e]
 ring
private lemma wl(a b c d g l:F[X]):
 GW a b (b*l+c) (b*l^2+d) (GW a b c d g l 1) l 1=g:=by
 have s:=wk a b c d g l l 1
 rw[mul_one,CharTwo.add_self_eq_zero] at s
 simpa only[GW,zero_pow (by decide:(4:ℕ)≠0),zero_pow (by decide:(3:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_mul,zero_add,one_pow,mul_one] using s.symm
private lemma wH(a b c d g u v w r t x z y:F[X]):
 GW (y*a+u) (y*b+v) (y*c+w) (y*d+r) (y*g+t) x z=
 y*GW a b c d g x z+GW u v w r t x z:=by
 unfold GW
 ring
private lemma wI{a b c d g l:F[X]}(e:l.natDegree=64)
 (k:a.natDegree<=297)(db:b.natDegree<=297)(m:c.natDegree<=297)
 (n:d.natDegree<=297)(dg:g.natDegree<=297):
 a.natDegree<=553/\b.natDegree<=553/\(b*l+c).natDegree<=553 /\
 (b*l^2+d).natDegree<=553/\(GW a b c d g l 1).natDegree<=553:=by
 have f:(l^2).natDegree=128:=by rw[natDegree_pow,e]
 have h:(l^3).natDegree=192:=by rw[natDegree_pow,e]
 have j:(l^4).natDegree=256:=by rw[natDegree_pow,e]
 refine⟨by omega,by omega,?_,?_,?_⟩
 ·exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans oT) oT)
 ·exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans oT) oT)
 simp only[GW,one_pow,mul_one]
 apply(natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) oT
 all_goals apply natDegree_mul_le.trans;omega
lemma mMt[PerfectRing F 2](η:BF64 →+* F)
 {a b c d g u v w r t p e:F[X]}
 (M:e≠0)(B:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (C:a.natDegree<=297)(db:b.natDegree<=297)(D:c.natDegree<=297)
 (E:d.natDegree<=297)(dg:g.natDegree<=297)
 (du:u.natDegree<=297)(H:v.natDegree<=297)(I:w.natDegree<=297)
 (G:r.natDegree<=297)(dt:t.natDegree<=297)
 (A:g≠0)
 (z:linear η Kl*GW a b c d g (linear η Cz*e^128+p^128) (e^128)+
  GW u v w r t (linear η Cz*e^128+p^128) (e^128)=0)
 (q:p*g=e*t):
 (∃i:ℕ,p.natDegree=e.natDegree+4*i/\0 < i) /\
 (p.natDegree<=33->e.natDegree<=1->a=0->b=0->c=0->d=0->False):=by
 let l:=linear η Cz
 let y:=linear η abh
 let s:=basis η
 have h:=wI s.dl C db D E dg
 have o:=wI s.dl du H I G dt
 have f {m n:F[X]}(hm:m.natDegree<=553)(hn:n.natDegree<=553):
   (y*m+n).natDegree<=800:=by
  have R:y.natDegree=64:=Kt η abh 6 oQ (by decide+kernel)
  exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans oT) oT)
 have k:GW a b (b*l+c) (b*l^2+d) (GW a b c d g l 1) l 1≠0:=by rwa[wl]
 have j:=mgO η M B top
   (h.1.trans oQ) (h.2.1.trans oQ) (h.2.2.1.trans oQ)
   (h.2.2.2.1.trans oQ) (h.2.2.2.2.trans oQ)
   (f h.1 o.1) (f h.2.1 o.2.1) (f h.2.2.1 o.2.2.1)
   (f h.2.2.2.1 o.2.2.2.1) (f h.2.2.2.2 o.2.2.2.2) k
 specialize j (by
  rw[ukN.split η,wk,wk u v w r t] at z
  rw[wH]
  unfold y
  linear_combination z) (by
  rw[wH,wl,wl]
  unfold y
  rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
  exact q)
 refine⟨j.1,?_⟩
 intro N J O x P Q
 exact j.2 N J O x (by simp[x,P]) (by simp[x,Q])
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Polynomial R67
noncomputable section
variable {F:Type} [Field F]
private def wm(d s n:ℕ)(x:F[X]):Prop:=
 x=0 \/ ∃i c:ℕ,i<=n/\c<=297/\x.natDegree=d+i*s+c
private lemma top{d s n:ℕ}(q:297<s){a b:F[X]}
 (m:a=0\/∃c:ℕ,c<=297/\a.natDegree=d+(n+1)*s+c)
 (g:wm d s n b):wm d s (n+1) (a+b):=by
 rcases m with l|⟨c,o,e⟩
 ·rw[l,zero_add]
  rcases g with h|⟨i,v,j,k,f⟩
  ·exact .inl h
  exact .inr ⟨i,v,by omega,k,f⟩
 have p:b.natDegree<a.natDegree:=by
  rw[e,Nat.succ_mul]
  rcases g with h|⟨i,v,j,k,f⟩
  ·rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s j
  omega
 exact .inr ⟨n+1,c,le_rfl,o,(natDegree_add_eq_left_of_natDegree_lt p).trans e⟩
open J65
private lemma wQ{a b u v:F[X]}(g:u≠0)(d:IsCoprime u v)
 (du:297<u.natDegree)(db:b.natDegree<=297)(e:a*u+b*v=0):a=0/\b=0:=by
 have f:u∣b:=d.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra c
  exact(not_le.mpr du) ((natDegree_le_of_dvd f c).trans db)
 rw[z,zero_mul,add_zero] at e
 exact⟨(mul_eq_zero.mp e).resolve_right g,z⟩
private lemma uF{a b c u v:F[X]}(j:u≠0)(g:IsCoprime u v)
 (du:297<u.natDegree)(db:b.natDegree<=297)(k:c.natDegree<=297)
 (d:VT a b c u v=0):a=0/\b=0/\c=0:=by
 unfold VT at d
 have f:u∣c:=(g.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination d⟩
 have h:c=0:=by
  by_contra l
  exact(not_le.mpr du) ((natDegree_le_of_dvd f l).trans k)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ j
  rw[h] at d
  linear_combination d
 obtain⟨aa,bb⟩:=wQ j g du db e
 exact⟨aa,bb,h⟩
lemma cMc{a b c d u v:F[X]}(k:u≠0)(h:IsCoprime u v)
 (du:297<u.natDegree)(db:b.natDegree<=297)(l:c.natDegree<=297)(m:d.natDegree<=297)
 (f:XL a b c d u v=0):a=0/\b=0/\c=0/\d=0:=by
 unfold XL at f
 have g:u∣d:=(h.pow_right (n:=3)).dvd_of_dvd_mul_right
  ⟨-(a*u^2+b*u*v+c*v^2),by linear_combination f⟩
 have j:d=0:=by
  by_contra o
  exact(not_le.mpr du) ((natDegree_le_of_dvd g o).trans m)
 have e:VT a b c u v=0:=by
  apply mul_right_cancel₀ k
  unfold VT
  rw[j] at f
  linear_combination f
 obtain⟨aa,bb,cc⟩:=uF k h du db l e
 exact⟨aa,bb,cc,j⟩
private lemma wJ{a b c d g u v:F[X]}{s:ℕ}(f:297<s)(e:u≠0)(h:v≠0)
 (du:u.natDegree=v.natDegree+s)
 (j:a.natDegree<=297)(db:b.natDegree<=297)(k:c.natDegree<=297)
 (l:d.natDegree<=297)(dg:g.natDegree<=297):
 wm (4*v.natDegree) s 4 (GW a b c d g u v):=by
 unfold GW
 rw[add_assoc,add_assoc,add_assoc]
 apply top (n:=3) f
 ·by_cases z:a=0
  ·left;rw[z,zero_mul]
  right;refine⟨_,j,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ e),natDegree_pow];omega
 apply top (n:=2) f
 ·by_cases z:b=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ e)) h,
    natDegree_mul z (pow_ne_zero _ e),natDegree_pow];omega
 apply top (n:=1) f
 ·by_cases z:c=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,k,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ e)) (pow_ne_zero _ h),
    natDegree_mul z (pow_ne_zero _ e),natDegree_pow,natDegree_pow];omega
 apply top (n:=0) f
 ·by_cases z:d=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,l,?_⟩
  rw[natDegree_mul (mul_ne_zero z e) (pow_ne_zero _ h),natDegree_mul z e,natDegree_pow];omega
 by_cases z:g=0
 ·left;rw[z,zero_mul]
 right;refine⟨0,_,le_rfl,dg,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ h),natDegree_pow];omega
private lemma wU{i m n d a b:ℕ}(g:1<=i)(k:i<=8)(h:m<=4)(j:n<=4)
 (e:a<=297)(f:b<=297)
 (c:16384+(d+m*(512*i)+a)=d+n*(512*i)+b):i=8/\m=0:=by
 interval_cases i<;>omega
lemma i4l{a b c d g A B C₀ D G u v h:F[X]}
 (l:u≠0)(C:v≠0)(r:IsCoprime u v)(x:h.natDegree=16384)
 (du:u.natDegree<=4224)(EV:297<u.natDegree)
 (N:a.natDegree<=297)(db:b.natDegree<=297)(s:c.natDegree<=297)
 (w:d.natDegree<=297)(dg:g.natDegree<=297)
 (E:A.natDegree<=297)(H:B.natDegree<=297)(I:C₀.natDegree<=297)
 (J:D.natDegree<=297)(M:G.natDegree<=297)
 (j:g≠0)
 (p:h*GW a b c d g u v+GW A B C₀ D G u v=0)
 (f:∃i:ℕ,u.natDegree=v.natDegree+512*i/\0 < i)
 (e:v.natDegree<=128->a=0->b=0->c=0->d=0->False):False:=by
 obtain⟨i,di,pos⟩:=f
 have y:h≠0:=by intro z;rw[z,natDegree_zero] at x;omega
 have q:GW a b c d g u v≠0:=by
  intro z
  unfold GW at z
  have o:u∣g:=(r.pow_right (n:=4)).dvd_of_dvd_mul_right
    ⟨-(a*u^3+b*u^2*v+c*u*v^2+d*v^3),by linear_combination z⟩
  exact(not_le.mpr EV) ((natDegree_le_of_dvd o j).trans dg)
 have Q:GW A B C₀ D G u v≠0:=by
  intro z
  rw[z,add_zero] at p
  exact mul_ne_zero y q p
 obtain⟨m,aa,hm,ha,ta⟩:=(wJ (by omega:297<512*i) l C di N db s w dg).resolve_left q
 obtain⟨n,bb,hn,hb,tb⟩:=(wJ (by omega:297<512*i) l C di E H I J M).resolve_left Q
 have k:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left p)
 rw[natDegree_mul y q,natDegree_neg,x,ta,tb] at k
 obtain⟨hi,hm0⟩:=wU pos oT hm hn ha hb k
 rw[hm0,zero_mul,add_zero] at ta
 have P:(u*XL a b c d u v).natDegree<=4*v.natDegree+297:=by
  rw[show u*XL a b c d u v=GW a b c d g u v-g*v^4 by unfold GW XL;ring]
  have t:(g*v^4).natDegree<=4*v.natDegree+297:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  exact(natDegree_sub_le _ _).trans (max_le oT t)
 have z:XL a b c d u v=0:=by
  by_contra O
  rw[natDegree_mul l O] at P
  omega
 obtain⟨za,zb,zc,zd⟩:=cMc l r EV db s w z
 exact e oT za zb zc zd
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 5600000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Fq Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma wX{h x y:F[X]}(d:h.natDegree=16384)(dy:y.natDegree<=16383)
 (a:h*x+y=0):x=0/\y=0:=by
 have b:x=0:=by
  by_contra g
  have f:h≠0:=by intro z;rw[z,natDegree_zero] at d;omega
  have e:h*x= -y:=eq_neg_of_add_eq_zero_left a
  have c:=natDegree_mul f g
  rw[e,natDegree_neg] at c
  omega
 exact⟨b,by simpa[b] using a⟩
lemma l6u[PerfectRing F 2](η:BF64 →+* F){S:Source F}
 {p a b c d g A B C₀ D G:F[X]}(f:Frame S 128 16384 (linear η Kl) (linear η Cz) p)
 (Q:4032<=S.U.natDegree)(H:S.U.natDegree<=4224)
 (y:a.natDegree<=297)(db:b.natDegree<=297)(q:c.natDegree<=297)
 (r:d.natDegree<=297)(dg:g.natDegree<=297)
 (w:A.natDegree<=297)(m:B.natDegree<=297)(n:C₀.natDegree<=297)
 (o:D.natDegree<=297)(x:G.natDegree<=297)
 (j:linear η Kl*GW a b c d g S.U (S.e^S.ℓ)+GW A B C₀ D G S.U (S.e^S.ℓ)=0)
 (k:p*g=S.e*G):
 a=0/\b=0/\c=0/\d=0/\g=0/\A=0/\B=0/\C₀=0/\D=0/\G=0:=by
 let h:=linear η Kl
 let u:=S.U
 let v:=S.e^S.ℓ
 have N:v≠0:=pow_ne_zero _ f.en
 have O:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have C:h.natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
 change h*GW a b c d g u v+GW A B C₀ D G u v=0 at j
 by_cases z:g=0
 ·have I:G=0:=by rw[z,mul_zero] at k;exact(mul_eq_zero.mp k.symm).resolve_left f.en
  have s:h*XL a b c d u v+XL A B C₀ D u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold GW at j
   unfold XL
   rw[z,I] at j
   linear_combination j
  have l:(XL A B C₀ D u v).natDegree<=16383:=by
   have R:u.natDegree<=4224:=H
   have T:v.natDegree<=4224:=by omega
   unfold XL
   apply(natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    have E:(B*u^2).natDegree<=B.natDegree+(u^2).natDegree:=natDegree_mul_le
    rw[natDegree_pow] at E
    omega
   ·apply natDegree_mul_le.trans
    have E:(C₀*u).natDegree<=C₀.natDegree+u.natDegree:=natDegree_mul_le
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain⟨ab,de⟩:=wX C l s
  obtain⟨aa,bb,cc,dd'⟩:=cMc f.un f.redU oT db q r ab
  obtain⟨xx,yy,zz,ww⟩:=cMc f.un f.redU oT m n o de
  exact⟨aa,bb,cc,dd',z,xx,yy,zz,ww,I⟩
 exfalso
 have J:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have M:linear η Kl*GW a b c d g (linear η Cz*S.e^128+p^128) (S.e^128)+
   GW A B C₀ D G (linear η Cz*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at j
  rwa[f.eu,f.len] at j
 obtain⟨⟨i,di,pos⟩,wj⟩:=mMt η f.en J top y db q r dg w m n o x z M k
 apply i4l f.un N f.redU C H oT y db q r dg w m n o x z j
 ·exact⟨i,by omega,pos⟩
 intro P
 exact wj oT oT
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open Fq Q68
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK Kl
local notation "loK" => linear ηK Cz
private lemma uk(f:Frame S 128 16384 hiK loK p)
 (A:4032<=S.U.natDegree)(u:S.U.natDegree<=4224)
 (o:max S.e.natDegree p.natDegree<=33)
 {B:ℕ}(d:33+297<=B)(D:¬Witness S B)
 (w:Fin 5->Bool->K[X])(c:∀j i,(w j i).natDegree<=297)
 (g:(∑j:Fin 5,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(4-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 5,(w j true+hiK*w j false)*v^j.val*S.U^(4-j.val))=0 at g
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_four] at g
 change (w 0 true+hiK*w 0 false)*v^0*S.U^4+
  (w 1 true+hiK*w 1 false)*v^1*S.U^3+(w 2 true+hiK*w 2 false)*v^2*S.U^2+
  (w 3 true+hiK*w 3 false)*v^3*S.U^1+(w 4 true+hiK*w 4 false)*v^4*S.U^0=0 at g
 have k:S.U∣w 4 true+hiK*w 4 false:=by
  apply(f.redU.pow_right (n:=4)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U^3+(w 1 true+hiK*w 1 false)*v*S.U^2+
   (w 2 true+hiK*w 2 false)*v^2*S.U+(w 3 true+hiK*w 3 false)*v^3),?_⟩
  change _*v^4=_
  linear_combination g
 have l:p*w 4 false=S.e*w 4 true:=by
  let a:=w 4 true
  let b:=w 4 false
  have q:=c 4 true
  have r:=c 4 false
  change a.natDegree<=297 at q
  change b.natDegree<=297 at r
  change S.U∣a+hiK*b at k
  have g:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have h:S.e*a-p*b=0:=by
   by_contra C
   apply D
   apply f.witness
   refine⟨1,by decide,_,C,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans o) q).trans d))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans o) r).trans d))))
   intro R _ _ σ x y nil s t _
   rw[pow_one] at nil
   rw[nil,add_zero,g]
   obtain⟨z,hz⟩:=k
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,s,t,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp h).symm
 have m:hiK*GW (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) S.U v+
   GW (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) S.U v=0:=by
  unfold GW
  linear_combination g
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9⟩:=l6u ηK f A u
   (c 0 false) (c 1 false) (c 2 false) (c 3 false) (c 4 false)
   (c 0 true) (c 1 true) (c 2 true) (c 3 true) (c 4 true) m l
 intro j i
 fin_cases j<;>cases i
 ·exact z0
 ·exact z5
 ·exact z1
 ·exact z6
 ·exact z2
 ·exact z7
 ·exact z3
 ·exact z8
 ·exact z4
 ·exact z9
lemma Frame.lRe(f:Frame S 128 16384 hiK loK p)
 (F:4032<=S.U.natDegree)(V:S.U.natDegree<=4224)
 (k n c r B:ℕ)(M:k<=297)(N:n=4)(J:c<=33)
 (d:max S.e.natDegree p.natDegree<=c)
 (a:33+297<=B)(m:0<r)(wa:r<=128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (b:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have Q:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 by_contra o
 have E:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans d),?_⟩
  intro R _ _ σ x y nil h P T
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have G:GQ S 1 0 c hiK:=by
  refine⟨OX S.e*C hiK-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ d
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil h P T
  rw[f.ej,eval₂_add,eval₂_mul] at h
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination h
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have D:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact E;exact G
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have s:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact Q.le
  have A:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add s (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add A ((Nat.add_le_add (Nat.mul_le_mul_left _ D) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have l (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have O (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have q:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[O] at q
  subst n
  have z:=uk f F V (d.trans J) a o w
   (fun _ _=>(arF _).trans M) q
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using b
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top l (by rwa[f.len]) nc
 exact o (f.witness ⟨r,m,g,gn,dg.trans_lt high,hg⟩)
