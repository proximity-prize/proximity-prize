import ProximityPrize.SubmissionBinaryLower.Tower67
import ProximityPrize.SubmissionBinaryLower.Root67

set_option Elab.async false

set_option linter.all false

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
open Polynomial B6444Field
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)
local notation "Low" => (linear η low5)
local notation "High" => (linear η high5)
local notation "Whole" => (linear η row21)

private theorem small (w:List BF64) {p:F[X]} (hp:p.natDegree<64):
 readVec η 6 w p=0:=by
 rw[←read_zero η 6 w]
 apply read_agree
 intro j hj _
 rw[coeff_zero]
 apply coeff_eq_zero_of_natDegree_lt
 exact hp.trans_le (show (2:ℕ)^6≤2^j from Nat.pow_le_pow_right (by decide) hj)

private theorem silent (w:List BF64) (hw:w.length=8) (p:F[X]) (n:ℕ) (hn:14≤n):
 readVec η 6 w (p^(2^n))=0:=by
 rw[←read_zero η 6 w]
 apply read_agree
 intro j _ hj
 rw[coeff_zero]
 exact pure_coeff p n _ (Nat.not_dvd_of_pos_of_lt (by positivity)
   (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega)))

private theorem late (w:List BF64) (hw:w.length=8) {p Q:F[X]}
 (eq:Q=Low+p^128) (n:ℕ) (hn:7≤n):
 readVec η 6 w (Q^(2^n))=η (dot 6 w (shift n low5)):=by
 rw[eq,add_pow_char_pow _ _ 2 n,read_add,linear_shift,read_linear,
   ←pow_mul,show 128*2^n=2^(7+n) by rw[pow_add];rfl,silent η w hw p _ (by omega),add_zero]

private theorem measure (w:List BF64) (hw:w.length=8) {p Q:F[X]} {d c a:F}
 (eq:Q=Low+p^128)
 (rel:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512) (j:ℕ):
 readVec η 6 w (Q^(2^j))=η (dot 6 w (shift j row21))+
   (d^128)^(2^j)*η (dot 6 w (shift (7+j) low5))+
   (c^128)^(2^j)*η (dot 6 w (shift (8+j) low5))+
   (a^128)^(2^j)*η (dot 6 w (shift (9+j) low5)):=by
 have e:=congrArg (fun x:F[X] => readVec η 6 w (x^(2^j))) rel
 rw[e]
 simp only [add_pow_char_pow _ _ 2 j,mul_pow,←map_pow,read_add,read_scale]
 rw[linear_shift,read_linear,←pow_mul Q 128 (2^j),←pow_mul Q 256 (2^j),←pow_mul Q 512 (2^j),
   show 128*2^j=2^(7+j) by rw[pow_add];rfl,
   show 256*2^j=2^(8+j) by rw[pow_add];rfl,
   show 512*2^j=2^(9+j) by rw[pow_add];rfl,
   late η w hw eq _ (by omega),late η w hw eq _ (by omega),late η w hw eq _ (by omega)]

private def low5step1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923]
private theorem nextlow5step1 : B6444Field.sq low5=low5step1:=by decide +kernel
private theorem checklow5step1 : shift 1 low5=low5step1:=by
 rw[shift,shift,nextlow5step1]
private def low5step2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912]
private theorem nextlow5step2 : B6444Field.sq low5step1=low5step2:=by decide +kernel
private theorem checklow5step2 : shift 2 low5=low5step2:=by
 rw[shift,checklow5step1,nextlow5step2]
private def low5step3:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434]
private theorem nextlow5step3 : B6444Field.sq low5step2=low5step3:=by decide +kernel
private theorem checklow5step3 : shift 3 low5=low5step3:=by
 rw[shift,checklow5step2,nextlow5step3]
private def low5step4:List BF64:=[0,0,0,0,elt 15421980679815327348,elt 11593156244546491913,elt 15127147055285575873,elt 13514467798652784003,elt 6616145302695307258,elt 7303409578921105435,elt 16394756586811552425]
private theorem nextlow5step4 : B6444Field.sq low5step3=low5step4:=by decide +kernel
private theorem checklow5step4 : shift 4 low5=low5step4:=by
 rw[shift,checklow5step3,nextlow5step4]
private def low5step5:List BF64:=[0,0,0,0,0,elt 7754372533180802193,elt 13264873530831956743,elt 3101026369605225883,elt 13021247369752489007,elt 13592192480479955076,elt 15684627645196249669,elt 6369380413215208448]
private theorem nextlow5step5 : B6444Field.sq low5step4=low5step5:=by decide +kernel
private theorem checklow5step5 : shift 5 low5=low5step5:=by
 rw[shift,checklow5step4,nextlow5step5]
private def low5step6:List BF64:=[0,0,0,0,0,0,elt 15776615452011589994,elt 13079965823420167971,elt 3162111720077805102,elt 12007431837923591187,elt 16458379890823481085,elt 7825478973355827276,elt 13655157781928194160]
private theorem nextlow5step6 : B6444Field.sq low5step5=low5step6:=by decide +kernel
private theorem checklow5step6 : shift 6 low5=low5step6:=by
 rw[shift,checklow5step5,nextlow5step6]
private def low5step7:List BF64:=[0,0,0,0,0,0,0,elt 9006642936794939049,elt 17485441863809030196,elt 7756620742453914083,elt 13315640513145187624,elt 645572570188276247,elt 14656641305371851495,elt 17309731772907239581]
private theorem nextlow5step7 : B6444Field.sq low5step6=low5step7:=by decide +kernel
private theorem checklow5step7 : shift 7 low5=low5step7:=by
 rw[shift,checklow5step6,nextlow5step7]
private def low5step8:List BF64:=[0,0,0,0,0,0,0,0,elt 14155681268398310042,elt 4768093570961159398,elt 15777439607717336542,elt 11588649885549773853,elt 469314416085789630,elt 2514096946056628260,elt 234580357044431820]
private theorem nextlow5step8 : B6444Field.sq low5step7=low5step8:=by decide +kernel
private theorem checklow5step8 : shift 8 low5=low5step8:=by
 rw[shift,checklow5step7,nextlow5step8]
private def low5step9:List BF64:=[0,0,0,0,0,0,0,0,0,elt 8115916673970560366,elt 13000836206234189512,elt 7831200048784138402,elt 17893692436099738556,elt 4674332290050835599,elt 7506195669718952380,elt 4640647560743651991]
private theorem nextlow5step9 : B6444Field.sq low5step8=low5step9:=by decide +kernel
private theorem checklow5step9 : shift 9 low5=low5step9:=by
 rw[shift,checklow5step8,nextlow5step9]
private def low5step10:List BF64:=[0,0,0,0,0,0,0,0,0,0,elt 14358293961445368456,elt 16349367852615466417,elt 10265668705890026344,elt 329038158298121174,elt 17677522778796951353,elt 16037440210277642832,elt 17311988268001520914]
private theorem nextlow5step10 : B6444Field.sq low5step9=low5step10:=by decide +kernel
private theorem checklow5step10 : shift 10 low5=low5step10:=by
 rw[shift,checklow5step9,nextlow5step10]
private def low5step11:List BF64:=[0,0,0,0,0,0,0,0,0,0,0,elt 2361840582613399233,elt 682872207203336768,elt 15424215875157468010,elt 424058851133265864,elt 6264413031208301084,elt 2979939594631318685,elt 1608036956376980722]
private theorem nextlow5step11 : B6444Field.sq low5step10=low5step11:=by decide +kernel
private theorem checklow5step11 : shift 11 low5=low5step11:=by
 rw[shift,checklow5step10,nextlow5step11]
private def row21step1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846,elt 12666161745327777090,elt 21287126141302165,elt 7182709371767623448,elt 13966579699688875611,elt 6719361696195628519,elt 10572093429410684425,elt 7504744695415444694,elt 1050218970197810201,elt 15385967976559133563,elt 6229057405042230164,elt 16943789308495292369,elt 1]
private theorem nextrow21step1 : B6444Field.sq row21=row21step1:=by decide +kernel
private theorem checkrow21step1 : shift 1 row21=row21step1:=by
 rw[shift,shift,nextrow21step1]
private def row21step2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235,elt 7964994287021530980,elt 18104793562557845593,elt 1158801357668843734,elt 15663706472983108935,elt 8163178342325444975,elt 16730434207273269374,elt 10262198064031663792,elt 10290840101055207380,elt 6291488441990831005,elt 8065332002137880755,elt 18418815623785084859,elt 6824705927330893036,elt 1]
private theorem nextrow21step2 : B6444Field.sq row21step1=row21step2:=by decide +kernel
private theorem checkrow21step2 : shift 2 row21=row21step2:=by
 rw[shift,checkrow21step1,nextrow21step2]

private def read0:List BF64:=[elt 437826268999877881,elt 10131901632101555149,elt 7558228326851412661,elt 16133185933433129622,elt 1361254046464523967,elt 17296244074525965697,elt 13201516417899025056,elt 2043269809716740363]
private theorem read0_high5 : dot 6 read0 high5=elt 17685385225006127765:=by decide +kernel
private theorem read0_shift0row21 : dot 6 read0 (shift 0 row21)=1:=by decide +kernel
private theorem read0_shift1row21 : dot 6 read0 (shift 1 row21)=0:=by rw[checkrow21step1];decide +kernel
private theorem read0_shift2row21 : dot 6 read0 (shift 2 row21)=0:=by rw[checkrow21step2];decide +kernel
private theorem read0_shift7low5 : dot 6 read0 (shift 7 low5)=0:=by rw[checklow5step7];decide +kernel
private theorem read0_shift8low5 : dot 6 read0 (shift 8 low5)=0:=by rw[checklow5step8];decide +kernel
private theorem read0_shift9low5 : dot 6 read0 (shift 9 low5)=0:=by rw[checklow5step9];decide +kernel
private theorem read0_shift10low5 : dot 6 read0 (shift 10 low5)=0:=by rw[checklow5step10];decide +kernel
private theorem read0_shift11low5 : dot 6 read0 (shift 11 low5)=0:=by rw[checklow5step11];decide +kernel

private theorem obtain0 {p Q:F[X]} {d c a:F}
 (hp:p.natDegree<64) (eq:Q=Low+p^128)
 (rel:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)
 (idp:p=High+C d*Q+C c*Q^2+C a*Q^4):
 d=η (elt 17685385225006127765):=by
 have h:=congrArg (readVec η 6 read0) idp
 have h0:=measure η read0 (by decide) eq rel 0
 have h1:=measure η read0 (by decide) eq rel 1
 have h2:=measure η read0 (by decide) eq rel 2
 rw[small η read0 hp,read_add,read_add,read_add,read_linear,read_scale,
  read_scale,read_scale,read0_high5] at h
 simp only [Nat.reduceAdd,read0_shift0row21,read0_shift1row21,read0_shift2row21,
   read0_shift7low5,read0_shift8low5,read0_shift9low5,read0_shift10low5,read0_shift11low5,
   map_zero,map_one,mul_zero,zero_add,add_zero,mul_one,pow_zero,pow_one] at h0 h1 h2
 change readVec η 6 read0 (Q^2)=0 at h1
 change readVec η 6 read0 (Q^4)=0 at h2
 rw[h0,h1,h2] at h
 simp only [mul_zero,add_zero,mul_one,add_zero] at h
 exact (eq_neg_of_add_eq_zero_right h.symm).trans (CharTwo.neg_eq _)
private def read3:List BF64:=[elt 14647833281996309465,elt 13637436326907355984,elt 5723503958131797450,elt 205227659386765983,elt 16262360758149674829,elt 3253758894469931964,elt 15991592443534063666,elt 10167333256749493305]
private theorem read3_high5 : dot 6 read3 high5=elt 15897984185250001353:=by decide +kernel
private theorem read3_shift0row21 : dot 6 read3 (shift 0 row21)=0:=by decide +kernel
private theorem read3_shift1row21 : dot 6 read3 (shift 1 row21)=0:=by rw[checkrow21step1];decide +kernel
private theorem read3_shift2row21 : dot 6 read3 (shift 2 row21)=0:=by rw[checkrow21step2];decide +kernel
private theorem read3_shift7low5 : dot 6 read3 (shift 7 low5)=1:=by rw[checklow5step7];decide +kernel
private theorem read3_shift8low5 : dot 6 read3 (shift 8 low5)=0:=by rw[checklow5step8];decide +kernel
private theorem read3_shift9low5 : dot 6 read3 (shift 9 low5)=0:=by rw[checklow5step9];decide +kernel
private theorem read3_shift10low5 : dot 6 read3 (shift 10 low5)=0:=by rw[checklow5step10];decide +kernel
private theorem read3_shift11low5 : dot 6 read3 (shift 11 low5)=0:=by rw[checklow5step11];decide +kernel

private theorem obtain3 {p Q:F[X]} {d c a:F}
 (hp:p.natDegree<64) (eq:Q=Low+p^128)
 (rel:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)
 (idp:p=High+C d*Q+C c*Q^2+C a*Q^4):
 d*d^128=η (elt 15897984185250001353):=by
 have h:=congrArg (readVec η 6 read3) idp
 have h0:=measure η read3 (by decide) eq rel 0
 have h1:=measure η read3 (by decide) eq rel 1
 have h2:=measure η read3 (by decide) eq rel 2
 rw[small η read3 hp,read_add,read_add,read_add,read_linear,read_scale,
  read_scale,read_scale,read3_high5] at h
 simp only [Nat.reduceAdd,read3_shift0row21,read3_shift1row21,read3_shift2row21,
   read3_shift7low5,read3_shift8low5,read3_shift9low5,read3_shift10low5,read3_shift11low5,
   map_zero,map_one,mul_zero,zero_add,add_zero,mul_one,pow_zero,pow_one] at h0 h1 h2
 change readVec η 6 read3 (Q^2)=0 at h1
 change readVec η 6 read3 (Q^4)=0 at h2
 rw[h0,h1,h2] at h
 simp only [mul_zero,add_zero,mul_one,add_zero] at h
 exact (eq_neg_of_add_eq_zero_right h.symm).trans (CharTwo.neg_eq _)

private theorem dd68 : elt 17685385225006127765^128=elt 12398107660840131982:=by
 have a0:elt 17685385225006127765^2=elt 268755084734901131:=by decide +kernel
 rw[show (128:ℕ)=2*64 by decide,pow_mul,a0]
 have a1:elt 268755084734901131^2=elt 1234185015085230898:=by decide +kernel
 rw[show (64:ℕ)=2*32 by decide,pow_mul,a1]
 have a2:elt 1234185015085230898^2=elt 1017386921966679219:=by decide +kernel
 rw[show (32:ℕ)=2*16 by decide,pow_mul,a2]
 have a3:elt 1017386921966679219^2=elt 5987616074254796146:=by decide +kernel
 rw[show (16:ℕ)=2*8 by decide,pow_mul,a3]
 have a4:elt 5987616074254796146^2=elt 16962255773869148383:=by decide +kernel
 rw[show (8:ℕ)=2*4 by decide,pow_mul,a4]
 have a5:elt 16962255773869148383^2=elt 6819168469877793039:=by decide +kernel
 rw[show (4:ℕ)=2*2 by decide,pow_mul,a5]
 have a6:elt 6819168469877793039^2=elt 12398107660840131982:=by decide +kernel
 exact a6

private theorem expand68 (L H q:F[X]) (d c a:F):
 L+(H+C d*q+C c*q^2+C a*q^4)^(2^7)=
   L+H^128+C (d^128)*q^128+C (c^128)*q^256+C (a^128)*q^512:=by
 rw[add_pow_char_pow _ _ 2 7,add_pow_char_pow _ _ 2 7,add_pow_char_pow _ _ 2 7]
 rw[mul_pow,mul_pow,mul_pow,←map_pow,←map_pow,←map_pow,←pow_mul q 2,←pow_mul q 4]
 simp only [←add_assoc]
 <;> rfl

private theorem relation68 {L H W p q:F[X]} {d c a:F}
 (eq:q=L+p^128) (idp:p=H+C d*q+C c*q^2+C a*q^4) (row:W=L+H^128):
 q=W+C (d^128)*q^128+C (c^128)*q^256+C (a^128)*q^512:=by
 rw[row]
 exact eq.trans ((congrArg (fun u:F[X] => L+u^128) idp).trans (expand68 L H q d c a))

theorem avoidAdditive {p Q:F[X]} {d c a:F}
 (hp:p.natDegree<64) (eq:Q=Low+p^128)
 (idp:p=High+C d*Q+C c*Q^2+C a*Q^4):False:=by
 have row:Whole=Low+High^128:=by
  have hh:row21=plus low5 (shift 7 high5):=by decide +kernel
  rw[show (128:ℕ)=2^7 by decide,linear_shift,hh]
  unfold linear
  rw[lplus]
 have rel:=relation68 eq idp row
 have g:=obtain0 η hp eq rel idp
 have o:=obtain3 η hp eq rel idp
 rw[g,←map_pow,←map_mul] at o
 rw[dd68] at o
 exact (by decide +kernel : elt 17685385225006127765*elt 12398107660840131982≠elt 15897984185250001353)
   (η.injective o)

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
end

section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
open Polynomial B6444Field R67 Narrow52
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def rowW:List BF64:=[elt 3456905769171672044,elt 1531480381847689226,elt 10246111719990825576,elt 1511156941459607787]
def rowT:List BF64:=[elt 15508660032222829559,elt 15979179497964146737,elt 704623647607385206]
private theorem splitW : B6444Field.sq rowV=plus (plus rowW
 (B6444Field.scale (elt 12671596527674706097) rowU))
 (B6444Field.scale (elt 15132176832805074155) rowV):=by decide +kernel
private theorem splitT : rowZ=plus rowT (B6444Field.scale (elt 14095088968956176627) rowW):=by decide +kernel

structure Tail {l y:F[X]} (s:Basis l y) where
 w : F[X]
 t : F[X]
 a : F
 b : F
 c : F
 dw : w.natDegree=8
 dt : t.natDegree=4
 mid : s.v^2=w+C a*s.u+C b*s.v
 top : s.z=t+C c*w

def tail (η:BF64 →+* F):Tail (basis η) where
 w:=linear η rowW
 t:=linear η rowT
 a:=η (elt 12671596527674706097)
 b:=η (elt 15132176832805074155)
 c:=η (elt 14095088968956176627)
 dw:=linear_degree η rowW 3 (by decide) (by decide +kernel)
 dt:=linear_degree η rowT 2 (by decide) (by decide +kernel)
 mid:=by
  change (linear η rowV)^2=_
  unfold linear
  rw[←lsq,splitW,lplus,lplus,lscale,lscale]
  rfl
 top:=by
  change linear η rowZ=_
  unfold linear
  rw[splitT,lplus,lscale]
  rfl

def fourth (a b c d e x z:F[X]):F[X]:=
 a*x^4+b*x^3*z+c*x^2*z^2+d*x*z^3+e*z^4

variable {l y:F[X]} (s:Basis l y)
def Small (n:F[X]):Prop:=∃a b:F[X],L2 s a ∧ Flat b ∧ n=a+b*s.v
theorem small3 {n:F[X]} (hn:Small s n):L3 s n:=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 exact ⟨a,b,ha,(close1 l).lift (flatClosed.lift hb l) s.u,rfl⟩
variable [PerfectRing F 2]
theorem lfour : l^4=s.v+C s.b*l+C s.c*s.u+(C s.a)^2*l^2+(s.q^128)^2:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,s.low,
  add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,s.mid,s.low]
 <;> ring
theorem fourthSmall {a b c d e:F[X]}
 (ha:Flat a) (hb:Flat b) (hc:Flat c) (hd:Flat d) (he:Flat e):
 Small s (fourth a b c d e l 1):=by
 have h1:=close1 l
 have h2:=close2 s
 have p:L2 s (a*l):=firstL s (flatClosed.lift ha l)
 have q:L2 s (a*s.u):=h1.times (flatClosed.lift ha l) s.u
 have r:L2 s (a*l^2):=firstSquare s (flatClosed.lift ha l)
 have k:L2 s (a*(s.q^128)^2):=h1.lift
  (flatClosed.lift (flatClosed.sc ha ⟨s.q^2,by rw[←pow_mul,←pow_mul]⟩) l) s.u
 have g:=h2.add (h2.add (h2.add (h2.add (h2.scale p s.b) (h2.scale q s.c))
  (h2.scale r (s.a^2))) k) (cubeLayer s hb hc hd he)
 refine ⟨_,a,g,ha,?_⟩
 unfold fourth cube
 rw[lfour s,map_pow]
 ring

variable (r:Tail s)
abbrev L4 {l y:F[X]} {s:Basis l y} (r:Tail s):F[X]→Prop:=Layer (L3 s) r.w
theorem close4 : Closed (L4 r):=(close3 s).layer r.w
theorem spaced4 : Spaced (L4 r) 8:=Spaced.down (d:=8) (by decide) (spaced3 s) r.w r.dw

theorem thirdL {n:F[X]} (hn:Small s n):L3 s (n*l):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 rw[add_mul,mul_right_comm b s.v l]
 exact (close3 s).add (secondL s ha) ((close2 s).times
   ((close1 l).lift (flatClosed.times hb l) s.u) s.v)
theorem thirdU {n:F[X]} (hn:Small s n):L3 s (n*s.u):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 rw[add_mul,mul_right_comm b s.v s.u]
 exact (close3 s).add (secondU s ha) ((close2 s).times
   ((close1 l).times (flatClosed.lift hb l) s.u) s.v)
theorem thirdV {n:F[X]} (hn:Small s n):L4 r (n*s.v):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=hn
 have h2:=close2 s
 have h3:=close3 s
 have h4:=close4 s r
 have fb:L2 s b:=(close1 l).lift (flatClosed.lift hb l) s.u
 rw[add_mul,mul_assoc,←_root_.sq,r.mid,mul_add,mul_add,mul_left_comm b (C r.a),mul_left_comm b (C r.b)]
 exact h4.add (h3.lift (h2.times ha s.v) r.w)
  (h4.add (h4.add (h3.times (h2.lift fb s.v) r.w)
   (h3.lift (h3.scale (secondU s fb) r.a) r.w))
   (h3.lift (h3.scale (h2.times fb s.v) r.b) r.w))

theorem shiftLayer4 {n u:F[X]} (hn:Small s n) (hu:Small s u):
 ∃b:F[X],L4 r b ∧ y*n+u=r.t*n+b:=by
 have h3:=close3 s
 have h4:=close4 s r
 refine ⟨_,h4.add (h4.add (h4.add (h4.add
  (h3.lift (h3.scale (thirdL s hn) s.d) r.w)
  (h3.lift (h3.scale (thirdU s hn) s.e) r.w))
  (h4.scale (thirdV s r hn) s.g))
  (h4.scale (h3.times (small3 s hn) r.w) r.c))
  (h3.lift (small3 s hu) r.w),?_⟩
 linear_combination n*s.top+n*r.top

include r in
theorem jump4 {n u p e:F[X]} (hn:Small s n) (hu:Small s u)
 (nn:n≠0) (en:e≠0) (eq:p*n=e*(y*n+u)):
 ∃i:ℕ, p.natDegree=e.natDegree+4*i ∧ 0 < i:=by
 obtain ⟨b,hb,ee⟩:=shiftLayer4 s r hn hu
 have tn:r.t≠0:=by intro z;have:=r.dt;rw[z,natDegree_zero] at this;omega
 have dt:(r.t*n).natDegree=4+n.natDegree:=by rw[natDegree_mul tn nn,r.dt]
 have dn:16∣n.natDegree:=spaced3 s (small3 s hn)
 have db:8∣b.natDegree:=spaced4 s r hb
 have ne:(r.t*n).natDegree≠b.natDegree:=by omega
 have step:4∣(r.t*n+b).natDegree ∧ 4+n.natDegree≤(r.t*n+b).natDegree:=by
  rcases lt_or_gt_of_ne ne with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
  rw[natDegree_add_eq_left_of_natDegree_lt gt];omega
 have live:r.t*n+b≠0:=by intro z;rw[z,natDegree_zero] at step;omega
 rw[ee] at eq
 have pn:p≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero en live)
 have h:=congrArg Polynomial.natDegree eq
 rw[natDegree_mul pn nn,natDegree_mul en live] at h
 exact ⟨(p.natDegree-e.natDegree)/4,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
end

section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
open Polynomial B6444Field R67 Narrow52
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {l y:F[X]}

private theorem block {a b:F[X]} (fa:Flat a) (db:b.natDegree<128)
 {m i:ℕ} (hm:128∣m) (hi:i<128):
 (a*b).coeff (m+i)=a.coeff m*b.coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (m,i)]
 ·rintro ⟨u,v⟩ mem ne
  have eq:u+v=m+i:=Finset.mem_antidiagonal.mp mem
  change a.coeff u*b.coeff v=0
  by_cases nc:a.coeff u=0
  ·rw[nc,zero_mul]
  by_cases nd:b.coeff v=0
  ·rw[nd,mul_zero]
  have dv:=le_natDegree_of_ne_zero nd
  obtain ⟨q,rfl⟩:=fa
  obtain ⟨j,hj,_⟩:=support_pow q 7 u nc
  norm_num at hj
  apply False.elim
  apply ne
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)
 ·intro miss
  exact False.elim (miss (Finset.mem_antidiagonal.mpr rfl))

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
 ·have h:=congrArg (fun z:F[X] => z.coeff (m+i)) rel
  rw[block fN hx hm hi,coeff_add,coeff_add,coeff_add,coeff_add,
    block fa hr hm hi,block fb hs hm hi,block fc ht hm hi,block fd hu hm hi,block fe hv hm hi] at h
  exact h
 rw[coeff_eq_zero_of_natDegree_lt (by omega:x.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:r.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:s.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:t.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:u.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:v.natDegree < i)]
 ring

def linearPart (s:Basis l y) (a b c d e:F[X]) :=
 a*s.v+b*(l*s.u)+c*s.u+d*l+e
variable (s:Basis l y)
theorem constantRows {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (dy:y.natDegree=64) (pd:p.natDegree≤33) (ed:e.natDegree≤1)
 (rel:p*N=e*(y*N+linearPart s a b c d g)):
 ∃A B D E G:F,p=e*(y+linearPart s (C A) (C B) (C D) (C E) (C G)):=by
 have dl:=s.dl
 have du:=s.du
 have dv:=s.dv
 have hh:N*(p-e*y)=a*(e*s.v)+b*(e*(l*s.u))+c*(e*s.u)+d*(e*l)+g*e:=by
  unfold linearPart at rel
  linear_combination rel
 have dg:(l*s.u).natDegree≤96:=natDegree_mul_le.trans (by omega)
 have de:(e*y).natDegree≤65:=natDegree_mul_le.trans (by omega)
 have dx:(p-e*y).natDegree<128:=(natDegree_sub_le p (e*y)).trans_lt (by omega)
 have dv1:(e*s.v).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have dv2:(e*(l*s.u)).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have dv3:(e*s.u).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have dv4:(e*l).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 let m:=N.natDegree
 let z:=N.coeff m
 have zn:z≠0:=leadingCoeff_ne_zero.mpr nn
 have step:=slice fN fa fb fc fd fg
  dx dv1 dv2 dv3 dv4 (by omega) hh (flatSpaced fN)
 refine ⟨z⁻¹*a.coeff m,z⁻¹*b.coeff m,z⁻¹*c.coeff m,z⁻¹*d.coeff m,z⁻¹*g.coeff m,?_⟩
 have nz:C z⁻¹*C z=(1:F[X]):=by rw[←map_mul,inv_mul_cancel₀ zn,map_one]
 change C z*(p-e*y)=C (a.coeff m)*(e*s.v)+C (b.coeff m)*(e*(l*s.u))+
   C (c.coeff m)*(e*s.u)+C (d.coeff m)*(e*l)+C (g.coeff m)*e at step
 unfold linearPart
 simp only [map_mul]
 linear_combination C z⁻¹*step-(p-e*y)*nz

private theorem isolate {P:F[X]→Prop} {k:ℕ} (hk:0<k) (hp:Spaced P (2*k))
 {r u v:F[X]} (du:u.natDegree=k) (hr:P r) (hv:P v)
 (eq:r+v*u=0):r=0 ∧ v=0:=by
 by_cases z:v=0
 ·exact ⟨by simpa [z] using eq,z⟩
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

theorem uniqueRows {a b c d e:F[X]}
 (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fe:Flat e)
 (eq:linearPart s a b c d e=0):a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0:=by
 have h1:=close1 l
 have sz:Spaced (L1 l) 64:=Spaced.down (d:=64) (by decide) flatSpaced l s.dl
 have u:L1 l (e+d*l):=⟨_,_,fe,fd,rfl⟩
 have v:L1 l (c+b*l):=⟨_,_,fc,fb,rfl⟩
 have w:L2 s (e+d*l+(c+b*l)*s.u):=⟨_,_,u,v,rfl⟩
 have z:L2 s a:=h1.lift (flatClosed.lift fa l) s.u
 have h:e+d*l+(c+b*l)*s.u+a*s.v=0:=by
  unfold linearPart at eq
  linear_combination eq
 obtain ⟨m,za⟩:=isolate (k:=16) (by decide) (spaced2 s) s.dv w z h
 obtain ⟨i,j⟩:=isolate (k:=32) (by decide) sz s.du u v m
 obtain ⟨ze,zd⟩:=isolate (k:=64) (by decide) flatSpaced s.dl fe fd i
 obtain ⟨zc,zb⟩:=isolate (k:=64) (by decide) flatSpaced s.dl fc fb j
 exact ⟨za,zb,zc,zd,ze⟩

variable [PerfectRing F 2]
private theorem diffFlat {x z:F[X]} (fx:Flat x) (fz:Flat z) (c:F):Flat (x-C c*z):=by
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 exact flatClosed.add fx (flatClosed.scale fz c)

theorem forceRows {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (en:e≠0) (dy:y.natDegree=64) (pd:p.natDegree≤33) (ed:e.natDegree≤1)
 (rel:p*N=e*(y*N+linearPart s a b c d g)):
 ∃A D E G:F, a=C A*N ∧ b=0 ∧ c=C D*N ∧ d=C E*N ∧ g=C G*N ∧
  p=e*(y+linearPart s (C A) 0 (C D) (C E) (C G)):=by
 obtain ⟨A,B,D,E,G,h⟩:=constantRows s fN fa fb fc fd fg nn dy pd ed rel
 have u:linearPart s a b c d g=linearPart s (C A) (C B) (C D) (C E) (C G)*N:=by
  apply mul_left_cancel₀ en
  linear_combination N*h-rel
 have w:linearPart s (a-C A*N) (b-C B*N) (c-C D*N) (d-C E*N) (g-C G*N)=0:=by
  unfold linearPart at u ⊢
  linear_combination u
 obtain ⟨z1,z2,z3,z4,z5⟩:=uniqueRows s (diffFlat fa fN A) (diffFlat fb fN B)
  (diffFlat fc fN D) (diffFlat fd fN E) (diffFlat fg fN G) w
 have bz:B=0:=by
  by_contra nb
  have ln:l≠0:=by intro ne;have:=s.dl;rw[ne,natDegree_zero] at this;omega
  have un:s.u≠0:=by intro ne;have:=s.du;rw[ne,natDegree_zero] at this;omega
  let r:=y+C A*s.v+C D*s.u+C E*l+C G
  have dr:r.natDegree≤64:=by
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
   unfold linearPart at h
   linear_combination h
  rw[hh,natDegree_mul en pos,bound] at pd
  omega
 rw[bz,map_zero] at h z2
 rw[zero_mul,sub_zero] at z2
 exact ⟨A,D,E,G,sub_eq_zero.mp z1,z2,sub_eq_zero.mp z3,sub_eq_zero.mp z4,sub_eq_zero.mp z5,h⟩

private def k2 (a b c:F[X]):F[X]:=c+b*C s.a+a*(C s.a)^2
private def k1 (a b c d:F[X]):F[X]:=d+a*C s.b+b*s.q^128+k2 s a b c*C s.a
private def k0 (a b c g:F[X]):F[X]:=g+a*(s.q^128)^2+k2 s a b c*s.q^128

theorem fourthLinear (a b c d g:F[X]):
 fourth a b c d g l 1=
  linearPart s a b (k2 s a b c+a*C s.c) (k1 s a b c d) (k0 s a b c g):=by
 unfold fourth linearPart k1 k0 k2
 linear_combination a*lfour s+(b*l+c+b*C s.a+a*(C s.a)^2)*s.low

private theorem flatRight {a:F[X]} (ha:Flat a) (b:F):Flat (a*C b):=by
 rw[mul_comm]
 exact flatClosed.scale ha b

include s in
theorem leadingRows {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (en:e≠0) (dy:y.natDegree=64) (pd:p.natDegree≤33) (ed:e.natDegree≤1)
 (rel:p*N=e*(y*N+fourth a b c d g l 1)):
 ∃A D E:F, a=C A*N ∧ b=0 ∧ c=C D*N ∧ d=C E*N ∧ ∃P:F[X],p=e*P:=by
 rw[fourthLinear s] at rel
 have fq:Flat (s.q^128):=⟨_,rfl⟩
 have fw:Flat (k2 s a b c):=by
  unfold k2
  rw[←map_pow]
  exact flatClosed.add (flatClosed.add fc (flatRight fb s.a)) (flatRight fa (s.a^2))
 have fd₂:=flatClosed.add fw (flatRight fa s.c)
 have fd₁:Flat (k1 s a b c d):=flatClosed.add
  (flatClosed.add (flatClosed.add fd (flatRight fa s.b)) (flatClosed.sc fb fq)) (flatRight fw s.a)
 have fd₀:Flat (k0 s a b c g):=by
  unfold k0
  rw[_root_.sq]
  exact flatClosed.add (flatClosed.add fg (flatClosed.sc fa (flatClosed.sc fq fq)))
    (flatClosed.sc fw fq)
 obtain ⟨A,D,E,G,za,zb,zc,zd,_,jp⟩:=
  forceRows s fN fa fb fd₂ fd₁ fd₀ nn en dy pd ed rel
 refine ⟨A,D-A*s.c-A*s.a^2,E-A*s.b-(D-A*s.c)*s.a,za,zb,?_,?_,_,jp⟩
 ·unfold k2 at zc
  simp only [map_sub,map_mul,map_pow]
  linear_combination zc-(C s.c+(C s.a)^2)*za-C s.a*zb
 ·unfold k1 at zd
  simp only [map_sub,map_mul]
  linear_combination zd-C s.a*zc-(C s.b-C s.c*C s.a)*za-s.q^128*zb

theorem noTop68 (η:BF64 →+* F) {N a b c d g p e:F[X]}
 (fN:Flat N) (fa:Flat a) (fb:Flat b) (fc:Flat c) (fd:Flat d) (fg:Flat g)
 (nn:N≠0) (en:e≠0) (pd:p.natDegree≤33) (ed:e.natDegree≤1)
 (link:p*N=e*(linear η base52*N+fourth a b c d g (linear η low5) 1))
 (top:N*(e^128)^4*(linear η top52)^128+fourth a b c d g (p^128) (e^128)=0):
 False:=by
 let l:=linear η low5
 let y:=linear η base52
 let h:=linear η top52
 obtain ⟨A,D,E,za,zb,zc,zd,P,jp⟩:=
  leadingRows (basis η) fN fa fb fc fd fg nn en
   (linear_degree η base52 6 (by decide) (by decide +kernel)) pd ed link
 have small:P.natDegree<64:=by
  by_cases z:P=0
  ·rw[z,natDegree_zero];decide
  rw[jp,natDegree_mul en z] at pd
  omega
 have z1:P*N=y*N+fourth a b c d g l 1:=by
  apply mul_left_cancel₀ en
  rw[←mul_assoc,←jp]
  exact link
 have z2:N*h^128+fourth a b c d g (P^128) 1=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 128 en))
  rw[jp,mul_pow] at top
  rw[mul_zero]
  unfold h fourth
  unfold fourth at top
  linear_combination top
 refine avoidAdditive η (Q:=l+P^128) (d:=E) (c:=D) (a:=A) small rfl ?_
 rw[Narrow52.split]
 change P=y+h^128+C E*(l+P^128)+C D*(l+P^128)^2+C A*(l+P^128)^4
 have zz:N*h^128=fourth a b c d g (P^128) 1:=
  (eq_neg_of_add_eq_zero_left z2).trans (CharTwo.neg_eq _)
 rw[za,zb,zc,zd] at z1 zz
 have ex2:(l+P^128)^2=l^2+(P^128)^2:=add_pow_char_pow _ _ 2 1
 have ex4:(l+P^128)^4=l^4+(P^128)^4:=add_pow_char_pow _ _ 2 2
 rw[ex2,ex4]
 apply mul_left_cancel₀ nn
 unfold fourth at z1 zz
 linear_combination z1-zz-(C E*P^128+C D*(P^128)^2+C A*(P^128)^4)*CharTwo.add_self_eq_zero N

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
end

section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
open B6444Field Polynomial Narrow52 R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private theorem single {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:1600<y.natDegree) (da:a.natDegree≤1600) (k:ℕ) (e:a*x^k+r*y=0):
 a=0∧r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩

private theorem separate {b0 b1 b2 b3 b4 b5 b6 b7 b8 x y:F[X]} (cp:IsCoprime y x) (dy:1600<y.natDegree)
 (db0:b0.natDegree≤1600)
 (db1:b1.natDegree≤1600)
 (db2:b2.natDegree≤1600)
 (db3:b3.natDegree≤1600)
 (db4:b4.natDegree≤1600)
 (db5:b5.natDegree≤1600)
 (db6:b6.natDegree≤1600)
 (db7:b7.natDegree≤1600)
 (db8:b8.natDegree≤1600)
 (eq:b0*x^8+b1*x^7*y+b2*x^6*y^2+b3*x^5*y^3+b4*x^4*y^4+b5*x^3*y^5+b6*x^2*y^6+b7*x*y^7+b8*y^8=0):
 b0=0∧b1=0∧b2=0∧b3=0∧b4=0∧b5=0∧b6=0∧b7=0∧b8=0:=by
 obtain ⟨zb0,z⟩:=single (r:=b1*x^7+b2*x^6*y+b3*x^5*y^2+b4*x^4*y^3+b5*x^3*y^4+b6*x^2*y^5+b7*x*y^6+b8*y^7) cp dy db0 8 (by linear_combination eq)
 obtain ⟨zb1,z⟩:=single (r:=b2*x^6+b3*x^5*y+b4*x^4*y^2+b5*x^3*y^3+b6*x^2*y^4+b7*x*y^5+b8*y^6) cp dy db1 7 (by linear_combination z)
 obtain ⟨zb2,z⟩:=single (r:=b3*x^5+b4*x^4*y+b5*x^3*y^2+b6*x^2*y^3+b7*x*y^4+b8*y^5) cp dy db2 6 (by linear_combination z)
 obtain ⟨zb3,z⟩:=single (r:=b4*x^4+b5*x^3*y+b6*x^2*y^2+b7*x*y^3+b8*y^4) cp dy db3 5 (by linear_combination z)
 obtain ⟨zb4,z⟩:=single (r:=b5*x^3+b6*x^2*y+b7*x*y^2+b8*y^3) cp dy db4 4 (by linear_combination z)
 obtain ⟨zb5,z⟩:=single (r:=b6*x^2+b7*x*y+b8*y^2) cp dy db5 3 (by linear_combination z)
 obtain ⟨zb6,z⟩:=single (r:=b7*x+b8*y) cp dy db6 2 (by linear_combination z)
 obtain ⟨zb7,z⟩:=single (r:=b8) cp dy db7 1 (by linear_combination z)
 exact ⟨zb0,zb1,zb2,zb3,zb4,zb5,zb6,zb7,z⟩

theorem specialize4 {A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 x y:F[X]} (cp:IsCoprime y x) (high:1600<max x.natDegree y.natDegree)
 (dA0:A0.natDegree≤800)
 (dA1:A1.natDegree≤800)
 (dA2:A2.natDegree≤800)
 (dA3:A3.natDegree≤800)
 (dA4:A4.natDegree≤800)
 (dB0:B0.natDegree≤800)
 (dB1:B1.natDegree≤800)
 (dB2:B2.natDegree≤800)
 (dB3:B3.natDegree≤800)
 (dB4:B4.natDegree≤800)
 (da0:a0.natDegree≤800)
 (da1:a1.natDegree≤800)
 (da2:a2.natDegree≤800)
 (da3:a3.natDegree≤800)
 (da4:a4.natDegree≤800)
 (db0:b0.natDegree≤800)
 (db1:b1.natDegree≤800)
 (db2:b2.natDegree≤800)
 (db3:b3.natDegree≤800)
 (db4:b4.natDegree≤800)
 (eq:fourth A0 A1 A2 A3 A4 x y*fourth b0 b1 b2 b3 b4 x y=fourth B0 B1 B2 B3 B4 x y*fourth a0 a1 a2 a3 a4 x y) (l:F[X]):
 fourth A0 A1 A2 A3 A4 l 1*fourth b0 b1 b2 b3 b4 l 1=fourth B0 B1 B2 B3 B4 l 1*fourth a0 a1 a2 a3 a4 l 1:=by
 unfold fourth at *
 let q0:=(A0*b0)-(B0*a0)
 have h0:q0.natDegree≤1600:=by
  unfold q0
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db0)) (natDegree_mul_le.trans (Nat.add_le_add dB0 da0)))
 let q1:=(A0*b1+A1*b0)-(B0*a1+B1*a0)
 have h1:q1.natDegree≤1600:=by
  unfold q1
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db1)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db0)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da1)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da0)))))
 let q2:=(A0*b2+A1*b1+A2*b0)-(B0*a2+B1*a1+B2*a0)
 have h2:q2.natDegree≤1600:=by
  unfold q2
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db2)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da2)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da0)))))
 let q3:=(A0*b3+A1*b2+A2*b1+A3*b0)-(B0*a3+B1*a2+B2*a1+B3*a0)
 have h3:q3.natDegree≤1600:=by
  unfold q3
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db3)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da3)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da0)))))
 let q4:=(A0*b4+A1*b3+A2*b2+A3*b1+A4*b0)-(B0*a4+B1*a3+B2*a2+B3*a1+B4*a0)
 have h4:q4.natDegree≤1600:=by
  unfold q4
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da0)))))
 let q5:=(A1*b4+A2*b3+A3*b2+A4*b1)-(B1*a4+B2*a3+B3*a2+B4*a1)
 have h5:q5.natDegree≤1600:=by
  unfold q5
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA1 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA2 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db1)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB1 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB2 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da1)))))
 let q6:=(A2*b4+A3*b3+A4*b2)-(B2*a4+B3*a3+B4*a2)
 have h6:q6.natDegree≤1600:=by
  unfold q6
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA2 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA3 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db2)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB2 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB3 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da2)))))
 let q7:=(A3*b4+A4*b3)-(B3*a4+B4*a3)
 have h7:q7.natDegree≤1600:=by
  unfold q7
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA3 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA4 db3)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB3 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB4 da3)))))
 let q8:=(A4*b4)-(B4*a4)
 have h8:q8.natDegree≤1600:=by
  unfold q8
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA4 db4)) (natDegree_mul_le.trans (Nat.add_le_add dB4 da4)))
 have z:q0=0∧q1=0∧q2=0∧q3=0∧q4=0∧q5=0∧q6=0∧q7=0∧q8=0:=by
  rcases lt_max_iff.mp high with u|u
  ·obtain ⟨z8,z7,z6,z5,z4,z3,z2,z1,z0⟩:=separate cp.symm u h8 h7 h6 h5 h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4 q5 q6 q7 q8
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩
  apply separate cp u h0 h1 h2 h3 h4 h5 h6 h7 h8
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
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
end

section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
open B6444Field Polynomial Narrow52 R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open B6407SeedResidue
theorem filterMulSlice68 (i:ℕ) (p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=support_pow q 7 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=support_pow q 7 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%128=i
  ·have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
theorem rootSlice68 [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128∧128*q.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 128 i p).natDegree≤p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega


theorem recoverSlice68 (p:F[X]):(∑i ∈ Finset.range 128,residue 128 i p)=p:=by
 ext k
 rw[finsetSum_coeff]
 simp only[coeff_residue]
 rw[Finset.sum_ite_eq]
 exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))

private theorem pickIndex {a0 a1 a2 a3 a4 l:F[X]} (live:fourth a0 a1 a2 a3 a4 l 1≠0):
 ∃i:ℕ,fourth (residue 128 i a0) (residue 128 i a1) (residue 128 i a2) (residue 128 i a3) (residue 128 i a4) l 1≠0:=by
 by_contra! h
 apply live
 have eq:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold fourth at eq ⊢
 simp only[Finset.sum_add_distrib,←Finset.sum_mul,recoverSlice68] at eq
 exact eq

private theorem project {A0 A1 A2 A3 A4 a0 a1 a2 a3 a4:F[X]} {i:ℕ} (p e:F[X])
 (ea0:residue 128 i A0=Polynomial.X^i*a0^128)
 (ea1:residue 128 i A1=Polynomial.X^i*a1^128)
 (ea2:residue 128 i A2=Polynomial.X^i*a2^128)
 (ea3:residue 128 i A3=Polynomial.X^i*a3^128)
 (ea4:residue 128 i A4=Polynomial.X^i*a4^128):
 residue 128 i (fourth A0 A1 A2 A3 A4 (p^128) (e^128))=
  Polynomial.X^i*fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (p^128) (e^128):=by
 have t2 (u:F[X]):(u^128)^2=(u^2)^128:=by rw[←pow_mul,←pow_mul,mul_comm]
 have t3 (u:F[X]):(u^128)^3=(u^3)^128:=by rw[←pow_mul,←pow_mul,mul_comm]
 have t4 (u:F[X]):(u^128)^4=(u^4)^128:=by rw[←pow_mul,←pow_mul,mul_comm]
 unfold fourth
 rw[residue_add,residue_add,residue_add,residue_add,t2 p,t2 e,t3 p,t3 e,t4 p,t4 e,filterMulSlice68,filterMulSlice68,filterMulSlice68,filterMulSlice68,filterMulSlice68,filterMulSlice68,filterMulSlice68,filterMulSlice68,ea0,ea1,ea2,ea3,ea4]
 ring

theorem projected4 [PerfectRing F 2] (η:BF64 →+* F) {A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 p e:F[X]}
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (dA0:A0.natDegree≤800)
 (dA1:A1.natDegree≤800)
 (dA2:A2.natDegree≤800)
 (dA3:A3.natDegree≤800)
 (dA4:A4.natDegree≤800)
 (dB0:B0.natDegree≤800)
 (dB1:B1.natDegree≤800)
 (dB2:B2.natDegree≤800)
 (dB3:B3.natDegree≤800)
 (dB4:B4.natDegree≤800)
 (live:fourth A0 A1 A2 A3 A4 (linear η low5) 1≠0)
 (eq:fourth A0 A1 A2 A3 A4 (p^128) (e^128)*(linear η top52)^128+
  fourth B0 B1 B2 B3 B4 (p^128) (e^128)=0)
 (mix:p*fourth A0 A1 A2 A3 A4 (linear η low5) 1=e*(linear η base52*fourth A0 A1 A2 A3 A4 (linear η low5) 1+
  fourth B0 B1 B2 B3 B4 (linear η low5) 1)):
 (∃i:ℕ,p.natDegree=e.natDegree+4*i ∧ 0 < i) ∧
 (p.natDegree≤33 → e.natDegree≤1 → A0=0 → A1=0 → A2=0 → A3=0 → False):=by
 let l:=linear η low5
 let y:=linear η base52
 let h:=linear η top52
 obtain ⟨i,hi⟩:=pickIndex live
 obtain ⟨a0,ea0,da0⟩:=rootSlice68 i A0
 obtain ⟨a1,ea1,da1⟩:=rootSlice68 i A1
 obtain ⟨a2,ea2,da2⟩:=rootSlice68 i A2
 obtain ⟨a3,ea3,da3⟩:=rootSlice68 i A3
 obtain ⟨a4,ea4,da4⟩:=rootSlice68 i A4
 obtain ⟨b0,eb0,db0⟩:=rootSlice68 i B0
 obtain ⟨b1,eb1,db1⟩:=rootSlice68 i B1
 obtain ⟨b2,eb2,db2⟩:=rootSlice68 i B2
 obtain ⟨b3,eb3,db3⟩:=rootSlice68 i B3
 obtain ⟨b4,eb4,db4⟩:=rootSlice68 i B4
 let M:=fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128)
 let T:=fourth (b0^128) (b1^128) (b2^128) (b3^128) (b4^128)
 have mn:M l 1 ≠ 0:=by
  rw[ea0,ea1,ea2,ea3,ea4] at hi
  intro hz
  apply hi
  unfold M fourth at hz
  unfold fourth
  unfold l at hz
  linear_combination Polynomial.X^i*hz
 have up:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) eq
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMulSlice68,project _ _ ea0 ea1 ea2 ea3 ea4,project _ _ eb0 eb1 eb2 eb3 eb4,
    rz,mul_assoc,←mul_add] at q
  exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have pe:fourth A0 A1 A2 A3 A4 l 1*T l 1=fourth B0 B1 B2 B3 B4 l 1*M l 1:=by
  unfold M T
  apply specialize4 cp top dA0 dA1 dA2 dA3 dA4 dB0 dB1 dB2 dB3 dB4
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
  linear_combination fourth A0 A1 A2 A3 A4 (p^128) (e^128)*up-
    fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (p^128) (e^128)*eq
 have link:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ live
  change fourth A0 A1 A2 A3 A4 l 1*_= fourth A0 A1 A2 A3 A4 l 1*_
  unfold l at pe ⊢
  unfold y
  linear_combination M (linear η low5) 1*mix-e*pe
 refine ⟨jump4 (basis η) (tail η) (fourthSmall (basis η) ⟨a0,rfl⟩ ⟨a1,rfl⟩ ⟨a2,rfl⟩ ⟨a3,rfl⟩ ⟨a4,rfl⟩)
  (fourthSmall (basis η) ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩) mn en link,?_⟩
 intro pd ed z0 z1 z2 z3
 have t0:a0^128=0:=by
  rw[z0] at ea0
  have az:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[az] at ea0
  exact (mul_eq_zero.mp ea0.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t1:a1^128=0:=by
  rw[z1] at ea1
  have az:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[az] at ea1
  exact (mul_eq_zero.mp ea1.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t2:a2^128=0:=by
  rw[z2] at ea2
  have az:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[az] at ea2
  exact (mul_eq_zero.mp ea2.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t3:a3^128=0:=by
  rw[z3] at ea3
  have az:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[az] at ea3
  exact (mul_eq_zero.mp ea3.symm).resolve_left (pow_ne_zero i X_ne_zero)
 unfold M fourth at mn
 unfold M at link up
 have vanish (x y:F[X]):fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) x y=a4^128*y^4:=by
  unfold fourth;rw[t0,t1,t2,t3];ring
 rw[vanish,one_pow,mul_one] at link
 rw[vanish] at up
 rw[t0,t1,t2,t3] at mn
 have n4:a4^128≠0:=by intro z;apply mn;rw[z];ring
 exact noTop68 η ⟨a4,rfl⟩ ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩ n4 en pd ed link up
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
end

section
set_option maxHeartbeats 6500000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
open B6444Field Polynomial Narrow52 R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem trans4 (a b c d g l x z:F[X]):
 fourth a b c d g (l*z+x) z=
 fourth a b (b*l+c) (b*l^2+d) (fourth a b c d g l 1) x z:=by
 have sq:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 have qq:(l*z+x)^4=(l*z)^4+x^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,sq,CharTwo.add_sq,pow_mul,pow_mul]
 unfold fourth
 rw[qq,pow_succ (l*z+x) 2,sq]
 ring

private theorem back4 (a b c d g l:F[X]):
 fourth a b (b*l+c) (b*l^2+d) (fourth a b c d g l 1) l 1=g:=by
 have s:=trans4 a b c d g l l 1
 rw[mul_one,CharTwo.add_self_eq_zero] at s
 simpa only [fourth,zero_pow (by decide:(4:ℕ)≠0),zero_pow (by decide:(3:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_mul,zero_add,one_pow,mul_one] using s.symm

private theorem along4 (a b c d g u v w r t x z y:F[X]):
 fourth (y*a+u) (y*b+v) (y*c+w) (y*d+r) (y*g+t) x z=
 y*fourth a b c d g x z+fourth u v w r t x z:=by
 unfold fourth
 ring

private theorem dims4 {a b c d g l:F[X]} (dl:l.natDegree=64)
 (da:a.natDegree≤297) (db:b.natDegree≤297) (dc:c.natDegree≤297)
 (dd:d.natDegree≤297) (dg:g.natDegree≤297):
 a.natDegree≤553 ∧ b.natDegree≤553 ∧ (b*l+c).natDegree≤553 ∧
 (b*l^2+d).natDegree≤553 ∧ (fourth a b c d g l 1).natDegree≤553:=by
 have dl2:(l^2).natDegree=128:=by rw[natDegree_pow,dl]
 have dl3:(l^3).natDegree=192:=by rw[natDegree_pow,dl]
 have dl4:(l^4).natDegree=256:=by rw[natDegree_pow,dl]
 refine ⟨by omega,by omega,?_,?_,?_⟩
 ·exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 ·exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 simp only[fourth,one_pow,mul_one]
 apply (natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega

theorem translate4 [PerfectRing F 2] (η:BF64 →+* F)
 {a b c d g u v w r t p e:F[X]}
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (da:a.natDegree≤297) (db:b.natDegree≤297) (dc:c.natDegree≤297)
 (dd:d.natDegree≤297) (dg:g.natDegree≤297)
 (du:u.natDegree≤297) (dv:v.natDegree≤297) (dw:w.natDegree≤297)
 (dr:r.natDegree≤297) (dt:t.natDegree≤297)
 (live:g≠0)
 (eq:linear η high5*fourth a b c d g (linear η low5*e^128+p^128) (e^128)+
  fourth u v w r t (linear η low5*e^128+p^128) (e^128)=0)
 (mix:p*g=e*t):
 (∃i:ℕ,p.natDegree=e.natDegree+4*i ∧ 0 < i) ∧
 (p.natDegree≤33 → e.natDegree≤1 → a=0 → b=0 → c=0 → d=0 → False):=by
 let l:=linear η low5
 let y:=linear η base52
 let s:=basis η
 have d1:=dims4 s.dl da db dc dd dg
 have d2:=dims4 s.dl du dv dw dr dt
 have bound {m n:F[X]} (hm:m.natDegree≤553) (hn:n.natDegree≤553):
   (y*m+n).natDegree≤800:=by
  have dy:y.natDegree=64:=linear_degree η base52 6 (by decide) (by decide +kernel)
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have live':fourth a b (b*l+c) (b*l^2+d) (fourth a b c d g l 1) l 1≠0:=by rwa[back4]
 have aux:=projected4 η en cp top
   (d1.1.trans (by decide)) (d1.2.1.trans (by decide)) (d1.2.2.1.trans (by decide))
   (d1.2.2.2.1.trans (by decide)) (d1.2.2.2.2.trans (by decide))
   (bound d1.1 d2.1) (bound d1.2.1 d2.2.1) (bound d1.2.2.1 d2.2.2.1)
   (bound d1.2.2.2.1 d2.2.2.2.1) (bound d1.2.2.2.2 d2.2.2.2.2) live'
 specialize aux (by
  rw[Narrow52.split η,trans4,trans4 u v w r t] at eq
  rw[along4]
  unfold y
  linear_combination eq) (by
  rw[along4,back4,back4]
  unfold y
  rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  exact mix)
 refine ⟨aux.1,?_⟩
 intro pd ed za zb zc zd
 exact aux.2 pd ed za zb (by simp[zb,zc]) (by simp[zb,zd])

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
end

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
open Polynomial R67
noncomputable section
variable {F:Type} [Field F]

private def band (d s n:ℕ) (x:F[X]):Prop:=
 x=0 ∨ ∃i c:ℕ,i≤n ∧ c≤297 ∧ x.natDegree=d+i*s+c

private theorem top {d s n:ℕ} (hs:297<s) {a b:F[X]}
 (ha:a=0∨∃c:ℕ,c≤297∧a.natDegree=d+(n+1)*s+c)
 (hb:band d s n b):band d s (n+1) (a+b):=by
 rcases ha with eq|⟨c,hc,ea⟩
 ·rw[eq,zero_add]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  ·exact .inl h
  exact .inr ⟨i,v,by omega,hv,eb⟩
 have lt:b.natDegree<a.natDegree:=by
  rw[ea,Nat.succ_mul]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  ·rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s hi
  omega
 exact .inr ⟨n+1,c,le_rfl,hc,(natDegree_add_eq_left_of_natDegree_lt lt).trans ea⟩

open J65
private theorem pair65 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:297<u.natDegree) (db:b.natDegree≤297) (e:a*u+b*v=0):a=0∧b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩

private theorem separate66 {a b c u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:297<u.natDegree) (db:b.natDegree≤297) (dc:c.natDegree≤297)
 (eq:form65 a b c u v=0):a=0∧b=0∧c=0:=by
 unfold form65 at eq
 have div:u∣c:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination eq⟩
 have cz:c=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dc)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un
  rw[cz] at eq
  linear_combination eq
 obtain ⟨aa,bb⟩:=pair65 un cp du db e
 exact ⟨aa,bb,cz⟩



theorem separate3 {a b c d u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:297<u.natDegree) (db:b.natDegree≤297) (dc:c.natDegree≤297) (dd:d.natDegree≤297)
 (eq:cube a b c d u v=0):a=0∧b=0∧c=0∧d=0:=by
 unfold cube at eq
 have div:u∣d:=(cp.pow_right (n:=3)).dvd_of_dvd_mul_right
  ⟨-(a*u^2+b*u*v+c*v^2),by linear_combination eq⟩
 have dz:d=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dd)
 have e:form65 a b c u v=0:=by
  apply mul_right_cancel₀ un
  unfold form65
  rw[dz] at eq
  linear_combination eq
 obtain ⟨aa,bb,cc⟩:=separate66 un cp du db dc e
 exact ⟨aa,bb,cc,dz⟩

private theorem sizes {a b c d g u v:F[X]} {s:ℕ} (hs:297<s) (un:u≠0) (vn:v≠0)
 (du:u.natDegree=v.natDegree+s)
 (da:a.natDegree≤297) (db:b.natDegree≤297) (dc:c.natDegree≤297)
 (dd:d.natDegree≤297) (dg:g.natDegree≤297):
 band (4*v.natDegree) s 4 (fourth a b c d g u v):=by
 unfold fourth
 rw[add_assoc,add_assoc,add_assoc]
 apply top (n:=3) hs
 ·by_cases z:a=0
  ·left;rw[z,zero_mul]
  right;refine ⟨_,da,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=2) hs
 ·by_cases z:b=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) vn,
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=1) hs
 ·by_cases z:c=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,dc,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) (pow_ne_zero _ vn),
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow,natDegree_pow];omega
 apply top (n:=0) hs
 ·by_cases z:d=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,dd,?_⟩
  rw[natDegree_mul (mul_ne_zero z un) (pow_ne_zero _ vn),natDegree_mul z un,natDegree_pow];omega
 by_cases z:g=0
 ·left;rw[z,zero_mul]
 right;refine ⟨0,_,le_rfl,dg,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ vn),natDegree_pow];omega

private theorem clash {i m n d a b:ℕ} (hi:1 ≤ i) (ui:i≤8) (hm:m≤4) (hn:n≤4)
 (ha:a≤297) (hb:b≤297)
 (eq:16384+(d+m*(512*i)+a)=d+n*(512*i)+b):i=8∧m=0:=by
 interval_cases i <;>omega

theorem avoid4 {a b c d g A B C₀ D G u v h:F[X]}
 (un:u≠0) (vn:v≠0) (cp:IsCoprime u v) (dh:h.natDegree=16384)
 (du:u.natDegree≤4224) (big:297<u.natDegree)
 (da:a.natDegree≤297) (db:b.natDegree≤297) (dc:c.natDegree≤297)
 (dd:d.natDegree≤297) (dg:g.natDegree≤297)
 (dA:A.natDegree≤297) (dB:B.natDegree≤297) (dC:C₀.natDegree≤297)
 (dD:D.natDegree≤297) (dG:G.natDegree≤297)
 (live:g≠0)
 (eq:h*fourth a b c d g u v+fourth A B C₀ D G u v=0)
 (jump:∃i:ℕ,u.natDegree=v.natDegree+512*i∧0 < i)
 (exceptional:v.natDegree≤128 → a=0 → b=0 → c=0 → d=0 → False):False:=by
 obtain ⟨i,di,pos⟩:=jump
 have hz:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have nn:fourth a b c d g u v≠0:=by
  intro z
  unfold fourth at z
  have dvd:u∣g:=(cp.pow_right (n:=4)).dvd_of_dvd_mul_right
    ⟨-(a*u^3+b*u^2*v+c*u*v^2+d*v^3),by linear_combination z⟩
  exact (not_le.mpr big) ((natDegree_le_of_dvd dvd live).trans dg)
 have zz:fourth A B C₀ D G u v≠0:=by
  intro z
  rw[z,add_zero] at eq
  exact mul_ne_zero hz nn eq
 obtain ⟨m,aa,hm,ha,ta⟩:=(sizes (by omega:297<512*i) un vn di da db dc dd dg).resolve_left nn
 obtain ⟨n,bb,hn,hb,tb⟩:=(sizes (by omega:297<512*i) un vn di dA dB dC dD dG).resolve_left zz
 have rel:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left eq)
 rw[natDegree_mul hz nn,natDegree_neg,dh,ta,tb] at rel
 obtain ⟨hi,hm0⟩:=clash pos (by omega) hm hn ha hb rel
 rw[hm0,zero_mul,add_zero] at ta
 have sm:(u*cube a b c d u v).natDegree≤4*v.natDegree+297:=by
  rw[show u*cube a b c d u v=fourth a b c d g u v-g*v^4 by unfold fourth cube;ring]
  have t:(g*v^4).natDegree≤4*v.natDegree+297:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  exact (natDegree_sub_le _ _).trans (max_le (by omega) t)
 have z:cube a b c d u v=0:=by
  by_contra nz
  rw[natDegree_mul un nz] at sm
  omega
 obtain ⟨za,zb,zc,zd⟩:=separate3 un cp big db dc dd z
 exact exceptional (by omega) za zb zc zd

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
end

section
set_option maxHeartbeats 5600000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
open B6444Field Polynomial Narrow52 R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem gap4 {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree≤16383)
 (eq:h*x+y=0):x=0∧y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩


theorem obstruction4 [PerfectRing F 2] (η:BF64 →+* F) {S:Source F}
 {p a b c d g A B C₀ D G:F[X]} (f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (lo:4032≤S.U.natDegree) (hi:S.U.natDegree≤4224)
 (da:a.natDegree≤297) (db:b.natDegree≤297) (dc:c.natDegree≤297)
 (dd:d.natDegree≤297) (dg:g.natDegree≤297)
 (dA:A.natDegree≤297) (dB:B.natDegree≤297) (dC:C₀.natDegree≤297)
 (dD:D.natDegree≤297) (dG:G.natDegree≤297)
 (eq:linear η high5*fourth a b c d g S.U (S.e^S.ℓ)+fourth A B C₀ D G S.U (S.e^S.ℓ)=0)
 (mix:p*g=S.e*G):
 a=0∧b=0∧c=0∧d=0∧g=0∧A=0∧B=0∧C₀=0∧D=0∧G=0:=by
 let h:=linear η high5
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have dh:h.natDegree=16384:=linear_degree η high5 14 degreeCheck67high5.1 degreeCheck67high5.2
 change h*fourth a b c d g u v+fourth A B C₀ D G u v=0 at eq
 by_cases z:g=0
 ·have zG:G=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*cube a b c d u v+cube A B C₀ D u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold fourth at eq
   unfold cube
   rw[z,zG] at eq
   linear_combination eq
  have cap:(cube A B C₀ D u v).natDegree≤16383:=by
   have su:u.natDegree≤4224:=hi
   have sv:v.natDegree≤4224:=by omega
   unfold cube
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    have hh:(B*u^2).natDegree≤B.natDegree+(u^2).natDegree:=natDegree_mul_le
    rw[natDegree_pow] at hh
    omega
   ·apply natDegree_mul_le.trans
    have hh:(C₀*u).natDegree≤C₀.natDegree+u.natDegree:=natDegree_mul_le
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain ⟨ab,de⟩:=gap4 dh cap rel
  obtain ⟨aa,bb,cc,dd'⟩:=separate3 f.un f.redU (by omega) db dc dd ab
  obtain ⟨xx,yy,zz,ww⟩:=separate3 f.un f.redU (by omega) dB dC dD de
  exact ⟨aa,bb,cc,dd',z,xx,yy,zz,ww,zG⟩
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have tr:linear η high5*fourth a b c d g (linear η low5*S.e^128+p^128) (S.e^128)+
   fourth A B C₀ D G (linear η low5*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at eq
  rwa[f.eu,f.len] at eq
 obtain ⟨⟨i,di,pos⟩,small⟩:=translate4 η f.en cp top da db dc dd dg dA dB dC dD dG z tr mix
 apply avoid4 f.un vn f.redU dh hi (by omega) da db dc dd dg dA dB dC dD dG z eq
 ·exact ⟨i,by omega,pos⟩
 intro ev
 exact small (by omega) (by omega)
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Q68
end

section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}


open B6444Field Q68
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private theorem vanishFourth68 (f:Frame S 128 16384 hiK loK p)
 (lo:4032≤S.U.natDegree) (hi:S.U.natDegree≤4224)
 (cc:max S.e.natDegree p.natDegree≤33)
 {B:ℕ} (cheap:33+297≤B) (no:¬Witness S B)

 (w:Fin 5→Bool→K[X]) (dw:∀j i,(w j i).natDegree≤297)
 (eq:(∑j:Fin 5,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(4-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 5,(w j true+hiK*w j false)*v^j.val*S.U^(4-j.val))=0 at eq
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_four] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^4+
  (w 1 true+hiK*w 1 false)*v^1*S.U^3+(w 2 true+hiK*w 2 false)*v^2*S.U^2+
  (w 3 true+hiK*w 3 false)*v^3*S.U^1+(w 4 true+hiK*w 4 false)*v^4*S.U^0=0 at eq
 have div:S.U∣w 4 true+hiK*w 4 false:=by
  apply (f.redU.pow_right (n:=4)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U^3+(w 1 true+hiK*w 1 false)*v*S.U^2+
   (w 2 true+hiK*w 2 false)*v^2*S.U+(w 3 true+hiK*w 3 false)*v^3),?_⟩
  change _*v^4=_
  linear_combination eq
 have mix:p*w 4 false=S.e*w 4 true:=by
  let a:=w 4 true
  let b:=w 4 false
  have da:=dw 4 true
  have db:=dw 4 false
  change a.natDegree≤297 at da
  change b.natDegree≤297 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine ⟨1,by decide,_,ne,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain ⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp short).symm

 have rel:hiK*fourth (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) S.U v+
   fourth (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) S.U v=0:=by
  unfold fourth
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9⟩:=obstruction4 ηK f lo hi
   (dw 0 false) (dw 1 false) (dw 2 false) (dw 3 false) (dw 4 false)
   (dw 0 true) (dw 1 true) (dw 2 true) (dw 3 true) (dw 4 true) rel mix
 intro j i
 fin_cases j <;> cases i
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

theorem Frame.fourth68 (f:Frame S 128 16384 hiK loK p)
 (lo:4032≤S.U.natDegree) (hi:S.U.natDegree≤4224)
 (k n c r B:ℕ) (ek:k≤297) (ene:n=4) (ec:c≤33)
 (cc:max S.e.natDegree p.natDegree≤c)
 (cheap:33+297≤B) (pos:0<r) (low:r≤128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=linear_degree ηK high5 14 degreeCheck67high5.1 degreeCheck67high5.2
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤16384+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree≤16384:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=vanishFourth68 f lo hi (cc.trans ec) cheap no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
