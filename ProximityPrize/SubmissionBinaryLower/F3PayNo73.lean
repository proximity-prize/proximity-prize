import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.Mid72
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
section ProofsF3PayNo73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=WD 22 (nI 0xc19c1682c) (nN 0x7d602b)
private abbrev JB:=jI 2233741 (n75 ["+F\\Ls0)V^|NKQsE","wdw>dEQbs&);Pgf","l9.d%y~CN2AIeu{"])
private abbrev JC:=jI 2769550 (n75 ["Clmff&]8Pc<q9*`BZT8","<e}4?9Mv3S8:MFOVs60","+|Ru%^n<Y'ZHj}QTfQ"])
private abbrev JD:=jI 2098191 (n75 ["M<<$aD~&uYkD,7IL","w`t(=fdCWdwkC#{R","m:G3@*Y,pGHH\\/j"])
private abbrev JE:=jI 2233741 (n75 ["+F\\Ls0)V^|NKQsE","wdw>dEQbs&);Pgf","l9.d%y~CN2AIeu{"])
private abbrev JF:=nW 0x19e0fcd09f
private abbrev JG:=WD 23 (nI 0xc17c1482e) (nI 0xc1682a82e)
private abbrev JH:=jI 2421644 0x7078464f52886ee3278acad7861a7cf4f707e042643ee399656b32cd84077
private abbrev JI:=nG 0x82ac2c
private abbrev JJ:=nI 0xc2884682a
private abbrev JK:=nH8 0x9ab923c4508543843b1f209fe02af
private abbrev JL:=nG 0x84e830
private abbrev JM:=nW 0x793f1c2023
private abbrev JN:=nW 0x19defc90e5
private abbrev JO:=jI 2958352 (n75 ["0TYv{6O2K|%Szv\\+u","%Q)lq<yEK@V6rsiB(","'*u*[*yB\\x+j`zqI\\","Sjx/z^d*YMO'AR"])
private abbrev JP:=nW 0x19defc90e5
private abbrev JQ:=nG 0xc0082a
private abbrev JR:=nKq 0x120cafb3adfe094a52a
private abbrev JS:=nG 0x82ac10
private abbrev JT:=nG 0xc0a82a
private abbrev JU:=jI 2540815 (n75 ["+/9E{F}CBB\\x5*`%kV","?Q>s|}#gb7+Ng?p'Q,","j9DHKSB5)B{ZU$ngs{"])
private abbrev JV:=jI 2290320 (n75 ["'543u'a0qg<E/[K[z","B@2pW;JLbHdj;H4fx","Ug3Z.7dM`/9|KD7d'"])
private abbrev JW:=nCQ 0x1e006fff17aa
private abbrev JX:=nW 0x19defc90e5
private abbrev JY:=nSJ (n75 ["%E3kftO'7S<=cAAip","~I#kT~VRpdx^=vxbU","_|D_B\\LFRdruW+]rp","Y#sg@]|yS+^\\etHxn"])
private abbrev JZ:=nCA 0x2432ed06ceb7f0940a9f
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem a7 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q7:0<=r)
 (q8:0<=k+i)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q24:0<=8-remG)
 (q26:g<=0/\0<=g)
 (q27:0<=r+i-w)
 (q28:0<=w\/0<=k+w)
 (q29:0<= -v\/0<=r-2)
 (q31:0<= -v\/0<=w\/0<=k+w-1)
 (q32:0<=D+k-r+w\/0<=D-k+r-w)
 (q33:0<=D+u-z-a-2*g+w+r+e+1)
 (q34:0<= -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (am:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (aq:0<=(0)-(remG)\/0<=(remG)-(8))
 (ao:0<=(-16)-(g-remG)\/0<=(g-remG)-(0))
 (ap:0<=(0)-(r-e)\/0<=(r-e)-(2)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNI
  (WD 20 (nN 0x3dd029) (WD 15 (WD 17 (WD 21 (jI 2233737 0x2a09de067f44e67e78dc9cf3d5f03e7c0727388ea5f0e9852f) (WD 22 (nI 0xc19c1682c) (nN 0x7d602b))) (WD 14 (WD 21 (jI 2233481 0x333fa2cea5fa1f3fe7abc0f9f03939c8ea5f1d30a40cfcfe) JA) (WD 21 (jI 2233481 0x333fa2c8277a3939e7abc0f9f03939c8ea5f1d30a40cfcfe) JA))) (WD 16 (jI 2101902 (n75 ["*85Y4P$e2AwH]:/","w~8WOE+W.TG\\_rT","`dc.*Z_kJ\\caK"])) (WD 16 (WD 17 (jI 2499212 (n75 ["W'RLk0_~AK+9zZt","lk}}F<IBMs?%OwM","9J43ptn]Yg5Id"])) (jI 2368140 (n75 ["&HUD6Ge<fxlM0c","h@G:K?9~PdzAM+","2Thr7[N3s/&nW."]))) (WD 23 (nI 0x82ec0681e) (jI 2560908 0x1326fba80bb7857e3c2bf1e4827735d0bd082770b2e2d3d1eaeb6c5a9f0afc7807f))))))
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q8⟩⟩⟩,⟨⟨q9,⟨q10,q19⟩⟩,⟨q20,⟨q22,q24⟩⟩⟩⟩,⟨⟨⟨q26,⟨q27,q28⟩⟩,⟨q29,⟨q31,q32⟩⟩⟩,⟨⟨q33,⟨q34,am⟩⟩,⟨aq,⟨ao,ap⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem a8 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q24:0<=8-remG)
 (q26:0<=g-8)
 (q29:0<=r-g)
 (q30:0<=w+r-2*g\/0<=r+i-2*g)
 (q35:0<=D+u-z-a-2*g+w+r+e+1)
 (q36:0<= -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG))):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNJ
  (WD 12 (jI 2290316 0x974a7228500f9e3a978ea5e9d4b8e4e6177691d4b8b9a64f9eb53c033) (jI 2285966 0x121f002c8e7a1f3c3187c630f921f121f31871092737fd2c61c658c4f9dcf47019))
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨⟨q6,q9⟩,⟨q10,q19⟩⟩⟩,⟨⟨⟨q20,q22⟩,⟨q24,q26⟩⟩,⟨⟨q29,q30⟩,⟨q35,q36⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem a9 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q7:0<=r)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q11:0<=z)
 (q12:0<=m+i)
 (q13:0<=t+i)
 (q14:0<=xx0)
 (q15:0<=yn)
 (q16:0<=1-yn)
 (q17:r<=t+2*xx0/\t+2*xx0<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q24:0<=8-remG)
 (q26:0<=g-8)
 (q27:z<=0/\0<=z)
 (q29:k<=r-w/\r-w<=k)
 (q33:u<=0/\0<=u)
 (q34:0<= -v\/0<=r-2)
 (q35:0<=D+u-z-a-2*g+w+r+e+1)
 (q36:0<= -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (aD:0<=(0)-(r-e)\/0<=(r-e)-(2))
 (ao:0<=(-2)-(m-w)\/0<=(m-w)-(0))
 (aq:0<=(0)-(xx0)\/0<=(xx0)-(1))
 (am:0<=(-4)-(m-w)\/0<=(m-w)-(-2))
 (aA:0<=(0)-(m)\/0<=(m)-(1))
 (aB:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (aF:0<=(0)-(t)\/0<=(t)-(1))
 (aC:0<=(0)-(m-w)\/0<=(m-w)-(2))
 (ap:0<=(0)-(w)\/0<=(w)-(1))
 (av:0<=(0)-(i)\/0<=(i)-(1))
 (aw:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (aG:0<=(-1)-(k-w)\/0<=(k-w)-(0))
 (aH:0<=(0)-(v)\/0<=(v)-(1))
 (uiW:0<=(2)-(r-e)\/0<=(r-e)-(4)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNK
  (WD 26 (WD 27 (WD 28 (jI 2560785 (n75 ["$*Q<|rqD_T.z)Sxj<Wa$","rUS\\$}*h\\Bz$lK342j7(","%Hn=E/v1iW~odG5#pdxw"])) (WD 29 (jI 2687761 (n75 ["$LO.4/5z5\\&1a&]2","J'Bvm)i0}xG6T;q;",":S7Akige:YQk2$zJ","vXKU`O4O=`<W?dr"])) (jI 2687759 (n75 ["+m@0(bsK1mZQZ+W$ZR","_$pSLIO.wk\\;^(Ki7I","bYPXG6n6E\\73Ux^~K"])))) (WD 30 (WD 31 (nN 0x3cb03f) (WD 23 (nQ9 0x3a97e069da00f9f0752f808e752fdb3afc59d7e787b9e8e1ef4f4f7a7bd30a40bf) (nI 0x83482ec0a))) (WD 32 (WD 28 (WD 33 (WD 31 (nN 0x3cb03f) (jI 2561041 (n75 ["%|2.],PHry|6HT`x","8i>*c4wl40M.c'~%","V2$O'.RN&512u`ZS","f3gaNTE6ThLh]"]))) (WD 23 (jI 2425616 (n75 ["+m@>vFy1NTLA@q[N>{","D07d'~>%W@?r,}d'wL","#ss$TRqbn)uwl41]l"])) (nAg 0x81c210183c82e))) (nHt 0x48b1579be1e6834f)) (WD 33 (nF5 (n75 ["&':TbNQ9L7De'pMF.v,:","^u<}8i}37HM[6}1fX}?c","P~za0oypZI@CVX?>qL\\"])) (WD 34 (WD 23 (jI 2233359 (n75 ["*JQa)*r<L4Hnf:4yvy","f+T?ykX{Lo?^]QUjG'","I@GXoz)k~cDZ*R;`p"])) (nI 0x82e834c0a)) (WD 35 (jI 263690 0x2122aa01a1e08ef7f818f74) (jI 2421777 (n75 ["&}CJujuS)~rayF>y>bH%","]6VW@Vcbh%6I3:P@W$\\*","Bie^4IS2AfnLJ::2j("])))))))) (WD 36 (jI 2507405 (n75 ["'=4MUm.U[I<|L5@6x",")?NAD]<l`DgnresEr","@w:}886<S}q8AHf"])) (WD 37 (jI 2368141 (n75 [",^F5]KENzTe(pX4","#NpavJ&~taPX*d=","_2{]mTI;T8X@jRs"])) (WD 38 (jI 2290828 0x3a978bde984d3b003e783a97a3a978bde992cebf3b3fa61487bd356bcf01af) (WD 39 (WD 34 (jI 2422028 0x3d4bc3ea5e0752f10d3b021f3d1ea5e0f52f1da6149f0d74bbbf9ef4f79cf47069f) (jI 398602 0x2450860e0a8c76bf83a75089f)) (jI 2368141 (n75 [")L=~.1Hg(+ZBC+s","ONr$Rk(0vK>#nbf","gv{|?3M{_;$~lx,"])))))))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q6,q7⟩,⟨q9,⟨q10,q11⟩⟩⟩⟩,⟨⟨⟨q12,q13⟩,⟨q14,⟨q15,q16⟩⟩⟩,⟨⟨q17,q18⟩,⟨q19,⟨q24,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q29⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨q36,aD⟩,⟨ao,⟨aq,am⟩⟩⟩⟩,⟨⟨⟨aA,aB⟩,⟨aF,⟨aC,ap⟩⟩⟩,⟨⟨av,aw⟩,⟨aG,⟨aH,uiW⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem ab {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q5:0<=e)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q11:0<=z)
 (q14:0<=xx0)
 (q15:0<=yn)
 (q16:0<=1-yn)
 (q17:r<=t+2*xx0/\t+2*xx0<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q23:0<=remG)
 (q24:0<=8-remG)
 (q25:0<=7-g\/0<=g-9\/0<=5-r\/0<=r-7\/0<=9-w\/0<=w-11\/0<=4-k\/0<=k-6\/0<=i-1\/0<= -i-1\/0<=a-1\/0<= -a-1\/0<=e-1\/0<= -e-1\/0<=m-3)
 (q26:0<=g-8)
 (q27:z<=0/\0<=z)
 (q28:0<= -v\/0<=e-1)
 (q29:w<=2*g+a-r/\2*g+a-r<=w)
 (q30:0<=2*r+i-4*v-w)
 (q31:0<=4*g+4*r-2*e+5*i+2-5*w)
 (q32:0<= -v\/0<=a-1)
 (q35:0<= -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (ap:0<=(0)-(g-remG)\/0<=(g-remG)-(16))
 (aN:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (aT:0<=(-1)-(D)\/0<=(D)-(0))
 (aK:0<=(0)-(v)\/0<=(v)-(1))
 (aG:0<=(1)-(t)\/0<=(t)-(2))
 (aC:0<=(8)-(u-remU)\/0<=(u-remU)-(10))
 (aq:0<=(-6)-(m-w)\/0<=(m-w)-(-4))
 (aX:0<=(1)-(xx0)\/0<=(xx0)-(2))
 (uiW:0<=(-2)-(m-w)\/0<=(m-w)-(0))
 (ukR:0<=(0)-(xx0)\/0<=(xx0)-(1))
 (aD:0<=(0)-(a)\/0<=(a)-(1))
 (aR:0<=(4)-(r-e)\/0<=(r-e)-(6))
 (aW:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (aF:0<=(0)-(i)\/0<=(i)-(1))
 (aO:0<=(0)-(e)\/0<=(e)-(1))
 (uig:0<=(-1)-(r-k)\/0<=(r-k)-(0))
 (aI:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (am:0<=(-2)-(D+u-g)\/0<=(D+u-g)-(-1))
 (aB:0<=(-1)-(D+u-g)\/0<=(D+u-g)-(0))
 (aU:0<=(0)-(D+u-g)\/0<=(D+u-g)-(1))
 (aM:0<=(1)-(r-k)\/0<=(r-k)-(2))
 (uj4:0<=(1)-(D+u-g)\/0<=(D+u-g)-(2))
 (aw:0<=(-2)-(r-g)\/0<=(r-g)-(-1))
 (ao:0<=(10)-(r-e)\/0<=(r-e)-(12))
 (aS:0<=(0)-(remG)\/0<=(remG)-(8))
 (aA:0<=(30)-(u-remU)\/0<=(u-remU)-(32))
 (aP:0<=(16)-(g-remG)\/0<=(g-remG)-(32))
 (aQ:0<=(8)-(r-e)\/0<=(r-e)-(10))
 (aH:0<=(14)-(r-e)\/0<=(r-e)-(16))
 (aJ:0<=(9)-(D+u-g)\/0<=(D+u-g)-(10))
 (aL:0<=(32)-(g-remG)\/0<=(g-remG)-(48))
 (av:0<=(24)-(r-e)\/0<=(r-e)-(26))
 (aV:0<=(5)-(D+u-g)\/0<=(D+u-g)-(6)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNL
  (WD 29 (WD 30 (WD 45 (jI 2421516 0xab3afc6b6b60ddc61f3cfa978f52f00ffadacf939afeed5757ceeab81df2943c1e7) (WD 40 (jI 2364172 (n75 ["'7vpTJi*7QNSt<7","omq:|R1ILaPRd{Q","d+<0S<~jBIb`N0."])) (WD 23 (jI 2233483 0x4054f6712c44ea5f03a97e9ca1f4ad0bcebfd48cf2752f836a22ba614817f) (WD 27 (nMw 0x202a799c4b109d4be03a97df5a179d7fd48ce93a97c0da88874c291b943f7) (WD 32 (nMw 0x202a799c4b109d4be03a97df5a179d7fd48ce7d30a42752f81b5112b943f7) (WD 34 (jI 2364431 (n75 ["&EI.z)mgJK)rRG@a3e","wma?#ITan;A&3M9{<C","Jyt5v5D0{b14@RjGR?"])) (jI 2101901 (n75 ["Hfc<o;$7rGEnHr","BiHcKqXvr>wwa<",":^MjS>wpQ~f5nN"])))))))) (WD 31 (WD 46 (WD 27 (jI 2098191 (n75 [".6f)Ua~LMc:KoMCrn","w$/gu0=2Mp)ZVvtCe",":=`7k:kbNG51(K7"])) (jI 2097935 (n75 ["$=+<I{gqWBtsHdk`H","@2X[yBO~y7$0S0H9i","CG_]E]Lm7[@/hzW"]))) (WD 20 (nG 0x828c2a) (WD 20 (nI 0xc2683a828) (WD 20 (WD 34 (nH8 0x9ab92384508543843bff206fe028f) (jI 2904717 (n75 ["u=\\ZZc0eI;B~)[y1lT","`2xZ1k+vUfRPr_^#/`","Cn9UaCgBNQ_V0*2Y*p"]))) (WD 20 (WD 27 (nRR (n75 ["=H#N7U)MqxPoPQX>v","6wBib(Pv1*Fcw~+%L","pzlUuLy53(z.wD#W\\"])) (jI 2237453 (n75 ["8%_?XGkY2qFi;&12","Cxl0C,8u1nIN{kO/","E\\/6|<g|,?\\z$l}"]))) (WD 20 (WD 27 (jI 2421772 (n75 ["$;{n)1htp\\](=jO","H@]T^?Lf?=_TPwa","yGCAj95)?C=g'"])) (jI 2422284 (n75 ["$;{n#1AW&O=q`Ux","?BUO)<5RWdhUo*X","Da^UNb'+xw?u<"]))) (WD 20 (WD 40 (WD 34 (jI 398347 0x11591831a8e88ecfeb80dfa828f) (jI 2904717 (n75 ["u=\\ZZc0eI;B~)[y1lT","`2xZ1k+vb6>hegr$0,","S+E?f*Yn02*,ctA#n("]))) (jI 2102412 0x207cf6e7588ba97c1d4bf0e28f31f0a838a3cecfb551e5b57e1bf1187787814f)) (WD 20 (WD 42 (jI 2552846 (n75 ["'dXNhu,Lr70HT@y'`",".Nvq/gWTKtXTB}IDH","k~pZ1ue.o4c_KMU)D"])) (WD 47 (jI 2503695 (n75 ["_xL`,Bb'cni^+oh^0mUe","4YE]RiT,vV7aDSitx*=4","T\\QxdJ*'C4eZ^3|hxY"])) (WD 49 (WD 34 (jI 132617 0x347043009d6ff74da8) (jI 2904717 (n75 ["u=\\ZZc0eI;B~)[y1lT","`2xZ1k+vUfRPr_^#/`","Cn9PyzJV+iPN&.]Lu:"]))) JB))) (WD 20 (WD 27 (jI 2233227 0x80a9f9c4b12752f83a97c04f3691ed685e787b740e1b5113a614ea919c0a7) (jI 2368525 (n75 [",sEYX+oA6G'Z^7'0k","Do0Nt`2QDzS4(h$[|","*9~1U2zgg8GKtx<"]))) (WD 20 (WD 47 (jI 2097935 (n75 ["$=+<I{gqWBtsHdk`H","@2X[yB>Z6[$kNKOzh","a.C+c%@Gyth~6WK"])) (WD 49 (WD 34 (jI 2364686 (n75 ["?8uFz<}H|2o0JryQps","LRMKNpbu;O_N4:X?*l","CK@=t>hQY?34t>aP"])) JC) JB)) (WD 20 (nG 0xc00828) (WD 20 (WD 48 (nRS (n75 ["H)Xp_AQYMHOy|SvX*/S","|UieLx+Ak,S`7%&^9X,",".?,>;fv0p$V{;+jH4Fh"])) (WD 42 (jI 2233485 (n75 ["'5@8Y1*pfT/30P6","zWA(I~~8^9uLTHH","edX&vM70GLEV,P~"])) (WD 50 (jI 2097935 (n75 ["@db*SHi'\\J3*$8)o@","2i+.vR'8W`tZeo%Xi","`Qv~Lh|T|4pTOyAM"])) (jI 2634892 (n75 ["OtUMUa$Lak'z7~|R","_?56=H4LD#1y`_pw","K=<;DT$laeSO<_y"]))))) (WD 20 (nG 0x828c10) (WD 20 (WD 42 (WD 51 (WD 40 (jI 525063 0x1265033d1b3b7e8e0287) (nDo 0x3bff52914)) (WD 27 (nRR (n75 ["=H#N5h&w+w;K4ybF3","s7I5TJnyS<`JLudF_","cPJfK/l6uVF#|`(A:"])) (jI 2237965 (n75 ["&CgKjH\\9w&`zuzu]","%/Tk&}gt/Od^zg1V","wv<BpWAh>b{5g\\Cz"])))) (WD 47 JD (WD 49 (WD 34 (jI 2364430 (n75 [")mO,'~xIjLnNPl$yl.","TDr5?U53}N[;Qx6b&>","QFd5/>a:v=c+MqM<"])) JC) JB))) (WD 20 (nG 0xc0a828) (WD 43 (WD 45 (WD 42 (nDP 0xf01d4e28157) (WD 48 (jI 2368527 (n75 ["ZPgP}GTL,>NuYg(lnM","B2T$WOR|C;$|j3s=N+","Iu8:>4hfN\\s[qNu;%Z"])) (WD 40 (jI 2774028 (n75 ["ANj]_E4JDvvAd\\=]}","r/T)D8>cBTyg\\=9k3","rB,i0{3eU\\;Jt[u"])) (jI 2774155 (n75 ["B#uFPPJvD9u:*Vu","5`)biI7aCc{nt(U","jr|,PCAOfgnk,@u"]))))) (jI 2282765 (n75 ["$311W|<zZR8@fUW\\","(Y[sdBz[{2=g<DI+","3uIrdj:d5gb&yJ"]))) (WD 42 (WD 51 (WD 40 (jI 525063 0x1265033d1b3b7e8e0287) (nDo 0x3bff3895d)) (WD 27 (nRR (n75 ["=H#N5h&w+w;K4ybF3","s7I5TJnyS<`JLudF_","cPJfK/l6uVF#|`(A:"])) (jI 2237965 (n75 ["&CgKjH\\9w&`zuzu]","%/Tk&}gt/Od^zg1V","wv<BpWAh>b{5g\\Cz"])))) (WD 47 JD (WD 33 (WD 49 (WD 34 (jI 2364430 (n75 [")mO,'~xIjLnNPl$yl.","TDr5?U53}N[;Qx6b&>","QFd5/>a:v=c+MqM<"])) (jI 2962065 (n75 ["1K@xQAVps[%X|s*8}","zag>cJ2ye+D`Ytvv5",":(qg2kKO18b'z*>}F",",8'wy25D9U$WXp[/"]))) JE) (WD 49 (WD 36 (WD 35 (WD 50 (jI 394256 0xb074281092664d4818e87d0a033fc4846f) (jI 2425872 (n75 ["'n8E:QVg0Q9IEU=`m4w","mzU{[sGAlZEO3y3=1~`","yE7gmW\\nSO3=vezQx"]))) (WD 48 (jI 2364430 (n75 ["?Sn2Wn*T1o2Dq)j;g","}HG~_mqhRn.0v7_74","9XxgV(r^kRd{tvg@"])) (WD 38 (WD 37 (WD 50 (jI 2695955 (n75 [")$`<1+[aV[m[.h7<q","[Kfnw]YZ+%Jb)[Xd7","H)nxcasM&WRFihDKU","y/xxQlm3}1D)3nP0@"])) (nCp (n75 ["q'XjL|);<[2)Dd37T~L","qBCyhepfW7#Mgty.3Q&","v:2kP:ba4\\0HaXvY."]))) (WD 34 JF (nR0 (n75 ["'Wd6y47YP'+{pU&g%Ud",":3#\\7J5?4qXw&C.w7y(","b*PbEj|g$`lpM(}QR*;","qC85)fTd5osmiBSHJPy"])))) (WD 34 JF (nDV (n75 ["0f,9<\\qFiwz$9rkw6~#$","QWi>)R^[I9eofPciF&VW","0Htw?fe]W2_%/8@hs/Uz",".{v[X}yA}MmuU'rF$"])))))) (jI 2421773 (n75 ["?+;bdyannY/XL:?","km{{xfTMiXI;meA","dXx:hK#Oy8@h1U"]))) JE)))))))))))))))))))) (jI 2011916 0x14ae86b6beddc7f3c057eb6b9eeab3c9cf5e5d4f755bc5fd4be7cbdc1e7))) (WD 30 (WD 43 (WD 31 (WD 52 (jI 2905356 (n75 ["&Z66S6Dc^i)6]s4T12","0?,/3KH|3ayNBSIFrk","K%F*Sf:49d4<?ZfZ#"])) (WD 23 (WD 53 (jI 2102541 (n75 ["ZiDR_4\\C#Z'$\\(7","zY'U@FX^46U;45[",":V=itd;~cA/1z40"])) (WD 54 (jI 2233614 (n75 ["A#G0w~LY`~,xzN~(U","Za5xqM3Q,zwiiWc0:","m#hfM#GN$Jt_Far\\"])) (WD 41 (WD 55 (jI 2638989 (n75 ["<T$ij]AHX`gW/YBq@","9C[=8>L.(y;q^P$T9","y?ke/dB[ouq*[5>>#"])) (jI 2368781 (n75 ["=bhS=e'uwyzuAxSMR","fpW:uu<ZEraXv_kV)","W:%l7Q=A3v]2?58"]))) (jI 2680334 (n75 ["*OIdAZ>?Md(E]&RHt5","3foLO2l+H{?sd`#Moz","ZnwCg#Kupvl={C1,G'"]))))) (nG 0x82e856))) (jI 1971468 0xaf86e0d6d7500e0d75b5c2ea5e779750ba978fcbddd4ff939efd4be30ddd075f)) (WD 56 (nR6 (n75 ["*4X\\C^w'AKJyZc4L$x","VPYT#ssFXV?'dW,F~8","h1lY=/iL$1[js:qP'"])) (WD 27 (WD 41 (WD 55 (WD 53 (jI 2905227 (n75 ["&deXFgJs.]d<]%.e","l'JCd^KQe^}=jokQ","z5dW3d_g{ONe/<+"])) (WD 57 (nR6 (n75 ["*4X\\C^w'AKJyZc4THW","NE4dyBLL;\\Wt$q(K6`","92GOVg()W$?MSYgWG"])) (jI 2905227 (n75 ["&deXFgJs.]Nj`GN,","zywMmWj5^BJa|5]8","}oZR;M]':vDU4tK"])))) (WD 31 (WD 58 (jI 394507 0xb00505013104b9bfa28d8ac079f) (WD 39 (WD 42 (WD 59 (WD 53 (jI 668812 0x8061a6ab9ce3f9052154020b3d01ff) (WD 60 (nR6 (n75 ["*4X\\C^w'AKJyZc4THW","NE4dyBLL;\\Wt$q(I>M","Glg_K42%Ow?*CQ{hl"])) (jI 2905483 (n75 ["&dJk7NG[1*W$?3PY","A~3AAtZG|NW(0#3,","{G{iy{{.m<|Wq6["])))) (jI 2778125 (n75 ["&}9Pp34a:3C3[$fH'?Q",">j7L0weaZ:t[Mg~=HGr","~1(/.=&UyvoIgU=`x,I"]))) (jI 2131212 0x578b381adaeae00dd4be1752fbdadae3727394f2eae5fe0dddcf755eeea5f079f)) (jI 2778381 (n75 ["d@66z*S+iRRFSJVC)'0","*CQ}Y4_GR834f*S[hOW","IExnr7iN/,Q5'o7FQ"])))) (jI 2774283 (n75 ["*J~[SB~VIS`>bBad","pp+O9{}*dd|elrOt","Zs?3IBJ`~0F/3}I"])))) (WD 44 (WD 55 (WD 53 (nMw 0x202a7a0ea5f01d4befad0bce3fea467036a221712c50752f81ca1f7e9853b) (WD 57 (jI 2905356 (n75 ["&Z66S6Dc^i)6]s5<5:","J>r[ZEt79k/K8d]<\\d","mm@>dy#Ow9QT+9yy}"])) (nMw 0x202a799c4b109d4be03a97df5a179c6fd48ce16d4454752f81ca1f7e9853b))) (jI 2262540 0xc50770977c72b8019d4be09d4be7aef8e1887ee5a78cee47f0377553a97e1d30a76)) (WD 53 (jI 2290956 0xdadaceea5e0f52f3f5b587c9ccbb3afdcafc07023f0dc5f166b86ee0f4c2906df) (WD 57 (jI 2905356 (n75 ["&Z66S6Dc^i)A#}Wrrx","(HbP{eHSx6h&$$\\l3+","w}`k@Q7@VuLUx2qnb"])) (WD 55 (nMw 0x202a799c4b109d4be03a97df5a179c6fd48ce16d4456e50fb0ea5f169853b) (jI 2290956 0xdadaca01c01f52f07a979fadac3e4e65d9d7ee47e1bb95f86e2f8b36f4c2906df)))))) (WD 41 (jI 2774284 (n75 ["2U*sk2w:~ct?xhmzH","a`9ta\\/L$zyp<<8d?","AA'c)WlN\\y'Z^lz~i"])) (WD 32 (jI 2262284 0xc296712534eae00cea5f09d4bf32485d6ffdbbadf8ea5f1d30a4a06ee8d29a706df) (jI 1971213 (n75 ["'EnS0,<fUs()>.Z","nV0ga?Ec\\~r_*N6","Jgmd%V2VxwG\\)"]))))))) (WD 53 (jI 2004493 0x2d7406b6b9dd4be0f52f9fadae0f75583c9ce2bcba83dd56e67f702df2f7043777a) (WD 49 (WD 61 (nRS (n75 ["H)Xp`yD`|j@oFqq\\K|Z","`la#Zv|7hNsnk10?9#5","WP.\\$t{5Q~[d#XA7~kn"])) (WD 42 (jI 2151183 (n75 ["1n?f5+t+k~6xjH'e;","?gH$*iy0sa:)Z;yz5","0RbKf+Rs0qU[_}(z"])) (WD 57 (nR6 (n75 ["*4X\\C^w'AKJyZc4THW","NE4dyBLL;\\Wt$q(K6`","92GOVg'k{u7YSE%r1"])) (jI 2233612 (n75 ["%KJy:I:Q{tseRA`","UgsEK;}1KrVn~Ss","si'R~g\\nWlA`w`"]))))) (jI 2000397 0x75c0b664cae007d4be0f52f9fb3260f6a683c4562b48683da9ae87ff03b9c3777a)))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨⟨q3,q4⟩,⟨q5,q6⟩⟩⟩,⟨⟨⟨q9,q10⟩,⟨q11,q14⟩⟩,⟨⟨q15,q16⟩,⟨q17,q18⟩⟩⟩⟩,⟨⟨⟨⟨q19,q20⟩,⟨q22,q23⟩⟩,⟨⟨q24,q25⟩,⟨q26,q27⟩⟩⟩,⟨⟨⟨q28,q29⟩,⟨q30,q31⟩⟩,⟨⟨q32,q35⟩,⟨ap,aN⟩⟩⟩⟩⟩,⟨⟨⟨⟨aT,⟨aK,aG⟩⟩,⟨⟨aC,aq⟩,⟨aX,uiW⟩⟩⟩,⟨⟨⟨ukR,aD⟩,⟨aR,aW⟩⟩,⟨⟨aF,aO⟩,⟨uig,aI⟩⟩⟩⟩,⟨⟨⟨⟨am,aB⟩,⟨aU,aM⟩⟩,⟨⟨uj4,aw⟩,⟨ao,aS⟩⟩⟩,⟨⟨⟨aA,aP⟩,⟨aQ,aH⟩⟩,⟨⟨aJ,aL⟩,⟨av,aV⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem KaY {i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:g=8->r=6->w=10->k=5->i=0->a=0->e=0->3<=m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1<=D+u) :
 0<=92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-g%16):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine a7 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - ki;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - gd;omega
  ·clear * - g0;omega
  ·clear * - wi;omega
  ·clear * - zero;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - zl;omega
  ·clear * - pay;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
 ·refine a8 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - gd;omega
  ·clear * - ge gd;omega
  ·clear * - far;omega
  ·clear * - far;omega
  ·clear * - pay;omega
  ·clear * - bd73;omega
 ·refine a9 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bi;omega
  ·clear * - bn;omega
  ·clear * - vn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - zn;omega
  ·clear * - ml;omega
  ·clear * - tl;omega
  ·clear * - xx;omega
  ·clear * - yn₀;omega
  ·clear * - yn₁;omega
  ·clear * - rt;omega
  ·clear * - factor;omega
  ·clear * - ord;omega
  ·clear * - gd;omega
  ·clear * - ge gd;omega
  ·clear * - zz;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near iv ii;omega
  ·clear * - pay;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
 ·refine ab (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bi;omega
  ·clear * - bn;omega
  ·clear * - vn;omega
  ·clear * - iv;omega
  ·clear * - en;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - zn;omega
  ·clear * - xx;omega
  ·clear * - yn₀;omega
  ·clear * - yn₁;omega
  ·clear * - rt;omega
  ·clear * - factor;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - gd;omega
  ·clear * - gd;omega
  ·clear * - special;by_contra! nope;have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega
  ·clear * - ge gd;omega
  ·clear * - zz;omega
  ·clear * - ve iv ii;omega
  ·clear * - high;omega
  ·clear * - high;omega
  ·clear * - high;omega
  ·clear * - high iv ii;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNo73
section ProofsF3PayNon73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem ai {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q7:0<=r)
 (q8:0<=k+i)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q12:0<=m+i)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q24:0<=8-remG)
 (q26:g<=0/\0<=g)
 (q27:0<=r+i-w)
 (q28:0<=w\/0<=k+w)
 (q29:0<= -v\/0<=r-2)
 (q30:0<= -v\/0<= -w)
 (q32:0<=D+k-r+w\/0<=D-k+r-w)
 (q34:0<=1-oddM)
 (q35:0<=H-m+oddM)
 (q37:0<= -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (av:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (ao:0<=(0)-(remG)\/0<=(remG)-(8))
 (ap:0<=(-2)-(m-w-oddM)\/0<=(m-w-oddM)-(0))
 (am:0<=(-16)-(g-remG)\/0<=(g-remG)-(0))
 (aq:0<=(0)-(r-e)\/0<=(r-e)-(2)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNM
  (WD 20 (nN 0x3dd029) (WD 16 (WD 14 (WD 21 (WD 22 (jI 2421644 0x7078464f4595ae0a21bb8c9ec61a7cf4f707e042643ee399656b32cd84077) (jI 2413451 0x383d51f1b82886f8464fb53fbe7a7b83c213203ee3d9656b32cd84077)) JG) (WD 15 (jI 2278031 (n75 ["C4[LV{VUpAb_l/rr","+m8KI3z&3M36|LnB","lm>k}W}Rd<m4|h"])) (jI 2544524 0x383c1c1ea2886e21324e0f30fb8f0966c265d564f7f1656b04b4ae0f199c077))) (WD 14 (WD 21 (WD 13 (WD 22 JH (jI 2413451 0x383d8a21bd595af1099f9e9ee0f084c80fb8f6595accb36102327c06f)) (WD 22 JH (jI 2413451 0x383d8a21bd47c6f14fef9e9ee0f084c80fb8f6595accb36102327c06f))) JG) (WD 24 (nI 0x83081cc06) (jI 2282639 (n75 ["C4TV.8#zNXr7iqgt","*GSPapwBiCWfLl&9","?8\\[_uY`F;R0Xe"]))))))
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q8⟩⟩⟩,⟨⟨q9,⟨q12,q20⟩⟩,⟨q22,⟨q24,q26⟩⟩⟩⟩,⟨⟨⟨q27,⟨q28,q29⟩⟩,⟨q30,⟨q32,q34⟩⟩⟩,⟨⟨q35,⟨q37,av⟩⟩,⟨⟨ao,ap⟩,⟨am,aq⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem aj {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q11:0<=z)
 (q12:0<=m+i)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q24:0<=8-remG)
 (q26:0<=g-8)
 (q29:0<=r-g)
 (q32:0<=r+i-w\/0<=w+r-2*g-a)
 (q34:0<=2*r+i-w)
 (q36:0<=1-oddM)
 (q37:0<=H-m+oddM)
 (q38:0<= -u\/0<=r+i-2*g\/0<=H-m-u+1\/0<=2*H-2*m-2*g+r+i+2\/0<=H-2*r+e+a)
 (q39:0<= -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (ao:0<=(-2)-(r-k)\/0<=(r-k)-(-1))
 (am:0<=(6)-(r-e)\/0<=(r-e)-(8)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNN
  (WD 17 (jI 2282257 (n75 ["x#L,#rctQgLv6ROQ<","S@Y$fj{$qgXo/aT\\m","EJ<|&)<VC`/Ua6lH."])) (WD 17 (jI 2278031 (n75 ["%{XVu'0j^YE\\NeM","bV8g,,RLm6u=;vw","17~>f&ve)(w4_fv"])) (WD 17 (jI 2408976 (n75 ["58pYn~|ba[+(NGBp2","t[0,`y5sCnw*[yh&F","@>`F<C/i3xnWxn\\U"])) (WD 17 (WD 19 (WD 20 (nBw 0xe7bbf4) (jI 2556557 0xf7a753281644264595a8b2b521c1e8aa4c259b0b0e4ba7af53331656a41c1c047)) (jI 2290318 (n75 ["&A?6xjD}{]SaN6","p(+3@a47>T,d/?","RA=YnpaAUj3h.q"]))) (WD 13 (jI 2421391 (n75 ["*##zq=_gO1Of%2b","/jTjXes:Z%A:qS3","+?OcB#b1Ci)e~by"])) (jI 2425742 (n75 ["].Gm2]0Q%tD%(v*","qIH1aGDo.@v{VqC","}&p=Q'~':;JQ#w"])))))))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q11,q12⟩,⟨q19,⟨q20,q22⟩⟩⟩⟩,⟨⟨⟨q24,q26⟩,⟨q29,⟨q32,q34⟩⟩⟩,⟨⟨q36,⟨q37,q38⟩⟩,⟨q39,⟨ao,am⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem ak {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q7:0<=r)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q11:0<=z)
 (q12:0<=m+i)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q24:0<=8-remG)
 (q26:0<=g-8)
 (q27:z<=0/\0<=z)
 (q28:0<= -v\/0<=e-1)
 (q29:k<=r-w/\r-w<=k)
 (q30:0<=r+i+D-g)
 (q34:0<= -v\/0<=r-2)
 (q36:0<=1-oddM)
 (q37:0<=H-m+oddM)
 (q39:0<= -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (ao:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (am:0<=(-2)-(m-w-oddM)\/0<=(m-w-oddM)-(0))
 (av:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (aq:0<=(-1)-(D+u-g)\/0<=(D+u-g)-(0))
 (aw:0<=(0)-(r-e)\/0<=(r-e)-(2))
 (aA:0<=(-1)-(k-w)\/0<=(k-w)-(0))
 (ap:0<=(0)-(H)\/0<=(H)-(1))
 (uiW:0<=(0)-(w)\/0<=(w)-(1)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNO
  (WD 15 (WD 19 (nN 0x3df027) (WD 20 (WD 21 (jI 2421390 (n75 ["m8FtEMd;pFf{0Fh","QL8n]xd~^q^^9R&","NOyXAL*umXmH1K"])) (jI 2368142 (n75 ["5ZL=tWJdz48TtmOY","+]&qK</0)b)c<krW","yK#%<5B{z@SwK~Eo"]))) (WD 22 (WD 24 (jI 2687885 (n75 ["@yW1=KS(#eF7?(]_","P5aK&t={t~J7Ei`,","nl[E_Mql+S<>h>"])) (jI 2417678 (n75 ["$D*vK=\\)7p3MqL0H","GkagYP?@4>neAL3G","B\\lfMxWASg&K'<"]))) (jI 2151311 (n75 ["/6_aU,m[3fjE7&x","~WW+Y&7J2z4.CbW","4#uGlC$Y}KiaF"]))))) (WD 23 (nI 0x82e81ec06) (WD 20 (jI 2507406 (n75 ["&O;DPi=)g*1>rfpB$","Qb3l>29X5D%b`*O3'","ovlmQpeIxKkC:tY"])) (WD 12 (jI 2151565 0xe0f1595ac1962284c8213235fb38b2c42bf6709d399e8f71159383cfb5c1c) (WD 25 (jI 2561292 (n75 ["&ZW1Z#V^)gBvv`","h)vO]4cg]abs_\\",",c^ZKBt'plk[R["])) (WD 26 (jI 2544907 0x38b2b580595acd099061326a59b08e0b035e5fc9695c2e0f0c983eea2cad78) (jI 2552716 0x31ce2f98692275d0d43a1a9c160696922706ee820b034f3780bc1189bc53b180bf)))))))
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q9⟩⟩⟩,⟨⟨q11,⟨q12,q19⟩⟩,⟨⟨q24,q26⟩,⟨q27,q28⟩⟩⟩⟩,⟨⟨⟨q29,⟨q30,q34⟩⟩,⟨⟨q36,q37⟩,⟨q39,ao⟩⟩⟩,⟨⟨am,⟨av,aq⟩⟩,⟨⟨aw,aA⟩,⟨ap,uiW⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem al {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q5:0<=e)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q11:0<=z)
 (q12:0<=m+i)
 (q13:0<=t+i)
 (q15:0<=yn)
 (q16:0<=1-yn)
 (q17:r<=t+2*xx0/\t+2*xx0<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q23:0<=remG)
 (q24:0<=8-remG)
 (q25:0<=7-g\/0<=g-9\/0<=5-r\/0<=r-7\/0<=9-w\/0<=w-11\/0<=4-k\/0<=k-6\/0<=i-1\/0<= -i-1\/0<=a-1\/0<= -a-1\/0<=e-1\/0<= -e-1\/0<=m-3)
 (q26:0<=g-8)
 (q27:z<=0/\0<=z)
 (q28:0<= -v\/0<=e-1)
 (q29:w<=2*g+a-r/\2*g+a-r<=w)
 (q30:0<=2*r+i-4*v-w)
 (q31:0<=4*g+4*r-2*e+5*i+2-5*w)
 (q32:0<= -v\/0<=a-1)
 (q33:0<= -v\/0<=1-a)
 (q34:0<=oddM)
 (q35:0<=1-oddM)
 (q36:0<=H-m+oddM)
 (q37:0<= -u\/0<=r+i-2*g\/0<=H-m-u+1\/0<=2*H-2*m-2*g+r+i+2\/0<=H-2*r+e+a)
 (q38:0<= -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (bj:0<=(0)-(g-remG)\/0<=(g-remG)-(16))
 (aT:0<=(-2)-(r-g)\/0<=(r-g)-(-1))
 (aQ:0<=(-1)-(D)\/0<=(D)-(0))
 (aU:0<=(-1)-(D+u-g)\/0<=(D+u-g)-(0))
 (bt:0<=(0)-(e)\/0<=(e)-(1))
 (aL:0<=(2)-(xx0)\/0<=(xx0)-(3))
 (aH:0<=(8)-(u-remU)\/0<=(u-remU)-(10))
 (aK:0<=(0)-(i)\/0<=(i)-(1))
 (bo:0<=(0)-(a)\/0<=(a)-(1))
 (am:0<=(0)-(t)\/0<=(t)-(1))
 (aw:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (bG:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (uiW:0<=(4)-(r-e)\/0<=(r-e)-(6))
 (ukR:0<=(-1)-(r-k)\/0<=(r-k)-(0))
 (uey:0<=(0)-(v)\/0<=(v)-(1))
 (aI:0<=(0)-(yn)\/0<=(yn)-(1))
 (ba:0<=(0)-(D+u-g)\/0<=(D+u-g)-(1))
 (bF:0<=(-2)-(k-g)\/0<=(k-g)-(-1))
 (aJ:0<=(-2)-(r-k)\/0<=(r-k)-(-1))
 (bf:0<=(-1)-(m)\/0<=(m)-(0))
 (a_:0<=(1)-(D+u-g)\/0<=(D+u-g)-(2))
 (uig:0<=(1)-(t)\/0<=(t)-(2))
 (bm:0<=(1)-(xx0)\/0<=(xx0)-(2))
 (aY:0<=(-1)-(k-g)\/0<=(k-g)-(0))
 (aO:0<=(3)-(xx0)\/0<=(xx0)-(4))
 (ao:0<=(8)-(r-e)\/0<=(r-e)-(10))
 (aG:0<=(16)-(g-remG)\/0<=(g-remG)-(32))
 (bA:0<=(0)-(remG)\/0<=(remG)-(8))
 (aW:0<=(14)-(r-e)\/0<=(r-e)-(16))
 (aN:0<=(1)-(w-g)\/0<=(w-g)-(2))
 (uj4:0<=(1)-(r-k)\/0<=(r-k)-(2))
 (uju:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (aC:0<=(3)-(H)\/0<=(H)-(4))
 (aq:0<=(0)-(m)\/0<=(m)-(1))
 (bl:0<=(1)-(2*k-w)\/0<=(2*k-w)-(2))
 (aD:0<=(1)-(a)\/0<=(a)-(2))
 (b9:0<=(-6)-(m-w-oddM)\/0<=(m-w-oddM)-(-4))
 (aM:0<=(10)-(r-e)\/0<=(r-e)-(12))
 (aR:0<=(30)-(u-remU)\/0<=(u-remU)-(32))
 (aV:0<=(26)-(r-e)\/0<=(r-e)-(28))
 (aB:0<=(32)-(g-remG)\/0<=(g-remG)-(48))
 (bB:0<=(24)-(r-e)\/0<=(r-e)-(26))
 (aF:0<=(9)-(D+u-g)\/0<=(D+u-g)-(10))
 (bE:0<=(30)-(r-e)\/0<=(r-e)-(32))
 (aP:0<=(48)-(g-remG)\/0<=(g-remG)-(64))
 (bx:0<=(17)-(D+u-g)\/0<=(D+u-g)-(18))
 (be:0<=(46)-(r-e)\/0<=(r-e)-(48))
 (bu:0<=(64)-(g-remG)\/0<=(g-remG)-(80))
 (aZ:0<=(2)-(2*k-w)\/0<=(2*k-w)-(3))
 (b7:0<=(5)-(xx0)\/0<=(xx0)-(6))
 (aS:0<=(13)-(xx0)\/0<=(xx0)-(14))
 (aA:0<=(4)-(2*k-w)\/0<=(2*k-w)-(5))
 (bq:0<=(-7)-(k-g)\/0<=(k-g)-(-6))
 (bC:0<=(2)-(D+u-g)\/0<=(D+u-g)-(3))
 (bD:0<=(5)-(D+u-g)\/0<=(D+u-g)-(6))
 (ap:0<=(8)-(xx0)\/0<=(xx0)-(9))
 (aX:0<=(-2)-(m-w-oddM)\/0<=(m-w-oddM)-(0))
 (av:0<=(0)-(xx0)\/0<=(xx0)-(1)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNP
  (WD 33 (nAz (n75 ["WD>F$t/5k3#;[936@Z;","qdaKih?xI)I$J:IBfI8","CE{8i9$fWPet}gQ?4x"])) (WD 33 (nRZ (n75 ["6Wl*|&xGC^JBbUQX5U%","s}i+;v@0.B[3Qr12T/y","Ypy5B=MT7Lk.;c$_/"])) (WD 33 (WD 35 (WD 36 (WD 37 (WD 38 (jI 2548497 (n75 ["$$hH$X(skwXKp(Bh","K?bW%IhJbGmvNcH>","XvUJ1kj{ZjB*lk#y","2&c;pJMB96:c@4"])) (WD 21 JI (WD 21 JJ (WD 21 (WD 40 (WD 41 JK (jI 2544915 (n75 ["3)FO@&>~v|.1a[(r^","WP^+IV*3ciHn_OyB2","zv_JRx?kmg?~PHh#9","Q&if2]yjGe:Cax*pR"]))) (WD 41 JK (jI 2966545 (n75 ["InC5`iS0vnh'0kyd,+","4:*wF=N4?^9+Od_=<*","w$/_]+?*tjs`H>gh=[",".GiWc9%aylTWw8p>"])))) (WD 21 (nBw 0x1eff81b5) (WD 21 (jI 1541 0x336f1ff76a) (WD 21 (WD 39 (WD 42 (WD 43 (nCq 0x49c33aff401b6d5) (WD 45 (WD 46 (WD 47 (jI 525319 0x9195e6fc3a0a2b04ef) (jI 525448 0x18f9ceafa82049231823f)) (WD 24 (WD 48 (nNf (n75 ["4bj^6udws)IJKf\\{","`xXm)G~rwS?fMr(K","?jg_mXtm[=,>CSo|","\\s$69F87V*ua%w"])) (nEC (n75 [",E#|vzZZ;HEmxFP5#KKk","i\\CpnnE/YeWCa'h6D('_","GH;)`VIZlbx[}&q%N|"]))) JL)) (jI 2147601 (n75 [")+UDPk^)'k=uc+C$uOZ","PDD`H4*a*}&ln\\r~QXe","MRDMVKE1{<7,hH3d{"])))) (jI 2278672 (n75 ["dxWmHE@p?e@b:$_8]8",";~l(1r~$'3;X1mQJ`.","{HoHp7*XXaSm=#\\mtu"]))) (WD 40 (WD 41 (jI 2417428 (n75 ["%*AQtZA~OFMr^Hm[Z","E5>Fzf|F+C]20[.XE","7>cW@$=^E.*02^6C|","Yt}J_C*MU*wJ1I9DI"])) (WD 42 (WD 46 (jI 2814996 (n75 ["=h&#+HUDN:O,t?)JIK?","68@dr7yp{;p7}i5iDlr","ichqPij;'Svpi*#N}l>","vgwaqsS*&@3=r5<xmPF"])) (WD 43 (nOO 0x4c967a3e604108edb15) (WD 48 (nNt (n75 [";hIr.;uUu>N*+So>x&u","]+A,MV=`Gfy]][BC]J9",";@[c=|2Mlsge7#<&CJ7","t<`xnG|[w_Wt'Ay_^e"])) (WD 49 (jI 2548754 (n75 ["$J(]:#4c.uWJ?|Vve","^D<v()MppK[NBm\\mW","QE1LA|U^o$ui?0$0)","bx}FR?eg<Pb/$("])) (jI 2540818 (n75 ["aZD?n*]B{xpNgHfa","JqbF(qZ8SE:p0%Wh","`wkIRG}5;oGMtz%|","(CT6IwZo;*kHf;0M"])))))) (jI 2417683 (n75 ["ZTmza.$rd)V(4Ij2~","OMf=%pmNEa$erPQX/","m7r5[K5,QyBtMS''&","Go$g~`e4#[Lh^+"])))) (WD 50 (jI 2688276 (n75 ["D`5B;|e}5251,[~6cTP",":+:s9sAwf^xr^283im7","L:Z&doowW2$z*?+YQpw","@Qk/VNZ;%5J0qN^s`"])) (WD 51 (jI 2229776 (n75 ["*B<NSjhI0?Co)Tn8\\fS",")5@{dM{f7cLR4oN0p\\K","6dI'9j^5G~Be#m}:S{"])) (WD 41 (nW 0x19defc90e5) (WD 28 (WD 46 (jI 2692115 (n75 ["GLH@*/i,w%#$5GsGz","BjIe%2bE}K<hfIa%a","~Hi6{pVDX@g0d@Fg@","e77AA#]G:|%O9wW|Y"])) (WD 47 (jI 2680082 (n75 ["Gr^wRmt$:64#;c>4|V","y;JHfjn|(us:QG?Wpu","/`IH[oeni4&:@3FM=/","`W{ntAn3MRk1Qq]"])) JM)) (WD 47 (jI 3101715 (n75 ["lJh[M9,Q[y.Nhgmff(iP","v:DF(gKn=,*ekH]2um[r","q<[nlSYur.*>8'xofr3A","d7}I>O8BhW8Xed12)8"])) JM))))))) (WD 21 (WD 42 (jI 2409745 (n75 ["'4udQ3oI2*aH0Q0Aif5a","=l*0QISkI)EjSa92cf\\6",";p_*4ZiltEjb}~VS_ff="])) (WD 51 (nF3 (n75 ["$Pk|Y^ES.8yRHbGG=DV8","NzTV`KI<^P[M4{K]J5,r","nMo<*>h))FdMUy$<s\\c"])) (WD 39 (jI 2286736 (n75 ["Q<R<Xgu?6p&#D1$[O","=}pGHy]711UmPxUo2","${lv]x'Fa;f>\\}Cw>"])) (WD 40 (WD 41 JN (jI 2421524 (n75 ["*orE'y'sjG5P*ETzj","d6$rd$:K7QUrzE?^%","WK58'B},+04xB+'o?","LQ`3|/W@*{U,p#49X"]))) (WD 41 JN (jI 3097363 (n75 ["7piz2oE*%5CwU%@Jn1%W","b1saOuK#]tkZ**@;jYo^","_)(v}`ZWa~21S$87A6wU","(SJc::l*6B9P\\Zh1|\\rG"]))))))) (WD 21 (WD 24 (WD 48 (WD 52 (jI 2540560 (n75 ["7;JnWvBe1FB,<(%LwKx","7XHdV/@cTF+EuZ%66u&","cw384wxLW[Zfs.UoVd^"])) (WD 53 JO (jI 2414095 (n75 ["*C/yZKP#Gl9E7'rXqX","E.MIR`o'xwRRI.U`Cx","\\|n?Q\\n8/OkAe11o"])))) (WD 43 (jI 2409744 (n75 ["5|P_fk'Q>Y/,&fPnSy2","NS?aQ^y}$8LE\\$R5%Q|","QV7]cnQX?)0O5MVL~]"])) (WD 39 (jI 2409743 (n75 ["[w[>>zCT=&sL`(x'D3","Fm4YUqR'vjfV7e=)}`","&WX;\\/k~x|fT_B<6"])) (WD 42 (WD 47 (WS 14 7 0xc0cc12185e30da856a152c33) (nW 0x793f1c2023)) (nEC (n75 ["$`T*@ONp\\;i)xrX@z(IG","?zBe}rwJfb'yw~U>SL<@","=s*b{SV1BMp}{bW|w0lh"])))))) (WD 28 (WD 48 (WD 52 (jI 3085584 (n75 ["$`=^(7\\r>RM7\\3$cJ(","fG0)1YJ+95+TpQn)Mb",";(YRg}z)jvK<]4$26y","ygP.nz;HRnuGLoS"])) (WD 53 JO (nNB (n75 [".L#*EGv)sWE80C{zn","KO'{($fo1X]iMXX/H","J4ie9wGJITIq]XD>7"])))) (WD 43 (jI 2409744 (n75 ["5|P_fk'Q>Y/,&fPnSy2","NS?aQ^y}$8LE\\$R5%Q|","QV7]cnQX4>MBi|;B&]"])) (WD 42 (WD 47 (WS 14 7 0xc0cc12185e30da854a15ac33) (nDo 0x3c9f50158)) (nEC (n75 ["$`T*@ONp\\;i)xrX@z(IG","?zBe}rwJfb'yw~U>SL<@","=s*b{SV1BMp}{bW|w0lh"]))))) (WD 42 (WD 47 (jI 394759 0x5260eb7f44c2e9f38) (nDo 0x3c9f50158)) (jI 2548752 (n75 ["'G]mdZfv8vHy:__|=gNB","9VN>%o5NpE2j[D&.it\\)",".;ekU>(j9vQ?:J+nZp4"]))))) (WD 21 (WD 51 (jI 2283025 (n75 ["Sh@1mSaK(.\\OgsIS*{E0","AC|jZXuD)+2bv9A;<Q&}","Y|pxv;m[h>Ol4%HG(gL"])) (WD 40 (WD 41 JP (jI 2417683 (n75 ["1PEVBY@R|<|IVYK(+","M:(.VC#YFVj;l<KR^","6`myk?Py{_&9#rOW3","M6l,N]*THS#C#[Qr"]))) (WD 41 JP (jI 2831123 (n75 ["oz=d$]PQZISMb9\\630)","V>K&ngY3zXc,JJ*kGK}","hx1nVF}KzjuabiI>{d/",".9==kZ\\iTtsGYlPt"]))))) (WD 21 JQ (WD 21 (WD 54 (WD 55 (jI 2229777 (n75 ["Sh@)6_UTl2vj'4{Ko.Fm","[$zX<'0i4u&C[^0J~)|i","qY7E*11b|^}Al+6zqxg"])) (jI 2962960 (n75 ["<XOCudVa4]$QKug>c","oAXFVt3(M]rOX=5hP","&U*9oy~R7tCKGA%Ic",".$>l#KZN5%d){3hX"]))) (WD 42 (WD 45 (WD 46 (WD 47 (jI 525064 0x49f1bcdea58ede053dc157) (jI 525448 0x18f9ceafa82049231823f)) (WD 24 (WD 39 (WD 48 (nNf (n75 ["4bj^6udws)IJKf\\{","`xXm)G~rwS?f`kun",";BD6daTMpGT)/0c#","Sj0G8D,4uaR}Ke"])) (nEC (n75 [",E#|vzZZ;HEmxFP5#KKk","i\\i?PoJ\\Np*7{>.?=JMy","Eeutdr$p:\\O7zn,Z=Y"]))) (WD 47 JR (nW 0x793f1c2023))) (WD 47 JR (nDo 0x3c9f50158)))) (jI 263690 0x50c83e08ea7f458b811b2a)) (WD 55 (nF3 (n75 ["$Pk|[ij%4sszh6K0?g?/","}94ty%{mU0Ts4z&cWwp2","MbnjZTjA>Zrq1s7`tV="])) (jI 2962704 (n75 ["+iI+TQ'aC:Hs(+>eC","R=Yt1nRk=]HG+|p^_","LZu]4~Xkj[^,52UFx","p,q8.sI>]_ji|qM"]))))) (WD 21 JS (WD 21 (WD 42 (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (nDo 0x3c9f501b5)) (WD 51 (nF3 (n75 ["$Pk|Y^ES.8yRHbGG=DV8","NzTV`KI<^P[M4{K]J5,r","nMo<*>h))FdMUy$<s\\c"])) (WD 40 (WD 41 JP (jI 2417683 (n75 ["ZTmza.$rd)V(4Ij2~","OMf=%pmNEa$erPQX/","m7r5[K5,QyBtMS''&","Go$g~`e4#[Lh^+"]))) (WD 41 JP (jI 2831123 (n75 ["&F+O,8V'{9|XN')M,s","4fX<pN).@k{cUW2dfL","UI<O^>=wt|zfkncT~L","$xI*t2)+Eo=lFI+8Dn"])))))) (WD 21 JT (WD 39 (WD 51 (nF3 (n75 ["$Pk|[ij%4sszh6K0?g?/","}94txx[|=VM}1hjHvQK&","p&.@T7'Z;}`w*+W6A'z"])) (WD 42 (WD 45 (WD 46 (WD 56 (WD 47 (nCA 0x2432ed1d8fe1285609df) (nNb 0x1140478e67b1000cba015f)) (WD 57 (WD 47 (nAU 0x6762774ff921609df) (jI 3085587 (n75 ["5em/'Mm7Z3aZ|k_pDm_)",":.u2Xh:&k(=[V1UbYdln","onz<rPvZ\\gfq_16J25$9","o_#92t9^#lE,/yflw7&^"]))) (jI 3085587 (n75 ["5em/'Mm7Z3aZ|k_pDm_)",":.u2Xh:&k(=[V1TQju\\9","D],cXpx<aFU$&DpA_g(U","wVYe=\\?}}#$$<XYsRfGV"])))) (WD 24 (WD 48 (nEC (n75 [",@&MWd/z[P,4nzOiWt*8","sL+jW9&LYtc_KhUO&z_8","MYbWBqy3z`SQJ~Xi32"])) (nEC (n75 [",E#|vzZZ;HEmxFP5#KKk","i\\i?NCTl|ur39qXx&qp[","AXZ/8+}ymaF1Y\\4Owq"]))) JL)) (jI 2548879 (n75 ["6jTIY&sxtiWXNh,ta=","J3aqrfe8ZON)Nl1Kn%","P;@dz&_X_RA8iKvBAW"]))) (nF8 (n75 [">OL}x#x<@|hjlDB#CDF","Z}<iN]??4d\\LSao=g0{","r??o&bQ>*`@E+%4c[x@"])))) (WD 42 (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (nW 0x793f1c2023)) (WD 51 (nF3 (n75 ["$Pk|Y^ES.8yRHbGG=DV8","NzTV`]oK+TtVO~;[\\2==","Ds}U+1{Utu~A$z:YNGE"])) (WD 41 JP (jI 2962704 (n75 [")2ndZ`\\p~o{\\oN>;T","=|q9LAzWV:#SBv#zg","d(M5qhXj.at<7h(Dj","@9FpyXZ4Wap*H)UW"]))))))))))))))))))))) (WD 45 (WD 21 JI (WD 21 JJ (WD 21 (jI 2544911 (n75 ["%%mY~+gp(Ondb>j%~=",",n][7E[6g/xQ3]U\\z9","vY}y$+s9h+yl9x'N#8"])) (WD 21 (nBw 0x1eff81b5) (WD 21 (jI 1541 0x336f1ff76a) (WD 21 (WD 43 (jI 2540815 (n75 ["+/9E|Z&2i=,f'~42MM","P\\'&+yeP<xT?Q[k*HI","b'O>WbQZP~X*$o(IX("])) (WD 24 (nNP (n75 ["Y<?dSo(LeHYT859vS'","+^s]EQv.ytJDq,r0f6","m|99zj`WvoN.T@8pq"])) (WD 46 (jI 3220495 (n75 ["2yzTEP*g8U7t&u?#","p+ASC`I4vu*N6,QY","|Gh7R*;,zi#F(J8{","D9'<qlaBebgrt+ow"])) (WD 49 (jI 2548752 (n75 ["&ZRJ:)\\eC5yfiF2PAb#","X?<C_80qA?@Fd,7xdc)","DI[PWJqYhe1aEyImi"])) (jI 2540559 (n75 ["hSVd8az^>]{+(:$@Mt","UTv9R{x(G+4Fe=^5<)","T;eCVXDUkH22CbDF"])))))) (WD 21 (jI 3085583 (n75 ["?O;X*|4g&(@Q(v_f","0($QdiO>Qx]sJS89",")jGTQgmXqYpqvsJ9","B}'v^,.?Diy$sGP"])) (WD 21 (WD 28 (WD 48 (jI 2958351 (n75 [")Hhe}qu/~{vegZUf","+D7`7z;7ppL'CctE","'/S/_tmjgmUKyD;?","LM+D6Z#jOy]u~"])) (jI 2409486 (n75 ["]0j_A\\l_Q|`JG^V:","1R/`^NwA&HeJ\\GX>","Qkzl]K|SO;E|8?D{"]))) (WD 49 (jI 2814992 (n75 ["0%^vAam+WT]&~QRl","Wf`(~;$I~u*6:}S>","z:OdkodQ6lOaNOA0",",q)}d4m'XVL5JCM"])) JU)) (WD 21 (jI 2958607 (n75 ["$.qE$BaJ\\'l$+\\,p","U?Z5`J@`nBJX.xpM","1#5GVuBcN(C/L_'Z","|`=WGifluO6,x+"])) (WD 21 JQ (WD 21 (WD 24 (nNP (n75 ["Y<?dSo(LeHYT859vS'","+^s]EQv.ytJDq,r0f7",">l{,pY/R#6VIJ/I[;"])) (WD 46 (jI 3220751 (n75 ["%\\>B_EnES%==K^sWA","E$pR6]{o&SoUnkO/]","gJ`:GFaCQ#o'_en&$","|laAKtBV2ei%l&"])) (WD 49 (nRt (n75 ["%~q]Kc+U(1`yIWJ;HcC)","cuW+cGS0sOBW30O>z5+?","[nfOeqQ]b5HdJ?AE2n="])) (jI 2540815 (n75 ["+/9E{F}CBB\\x5*`%kV","?Q>s|}#gb7+Ng?p'Q,","j9DHKSB5)B{\\95AYZ5"]))))) (WD 21 JS (WD 21 (WD 46 (WD 47 (jI 2954255 (n75 ["@)QY=LUVnSc~met5","GTX;LqW'{,rhS80F","I,8(s4'4Nd}Jm|wd","G/kb.rM,g@SBO"])) (jI 3085582 (n75 ["%N['Ip.~|Cr>67y_oY]<","lV^JzUs[[Z9=*/UEPBH%","`C)>i^I,nD6`ywBiUjj8"]))) (WD 28 (WD 48 (nRt (n75 ["+S}#|0IyvhjqIT+jwAxd","s([M+|k+>S<My$g/5)y'","IF7?tCQYj23>jBa`ui"])) (nNP (n75 ["70:[Q?ihIe';g>o[cD","82^8BoTov7vP1ky(`Q","w$`SQ4Av=w_Y/hMNWw"]))) (WD 49 (jI 2819087 (n75 ["5OG'_M_Oj)u7\\s\\N>CQT","hmHJpc@1+Z;}jA0)N|?&","B;hMT\\>+%n^bGSC0o["])) JU))) (WD 21 (nG 0x82ac0a) (WD 39 (nF8 (n75 ["$_VNO3u4aCdn[En%;p_","1a[Y8i}L_so`mdgzp57","|fk%,]]}CT:iZ}TYo*r"])) (WD 46 (WD 47 (jI 2954511 (n75 ["'tHe&+N@n5gP%YHO","Z4oaWQiJ:8Moo[fr","{>`_e%Sus%rgPErd","7fuBAh,$\\nlhVc"])) (jI 3085326 (n75 ["@F%Vl.l,CDJ{r+r{3N4d","Xj,%IlAx]P]@}s&h?:6s","{Dwqg}=X]>pLFIMg(0w"]))) (WD 28 (WD 48 (nRt (n75 ["+S}#|0IyvhjqIT+jwAxe","=.\\A9/PjlHB22%hOl&AA","rIP}]KL+OwE%uN]DlE"])) (nNP (n75 ["70:[Q?ihIe';g?%yXm",">k`j~^k|5TNQ6omAfO","o2)a1y1bz#k|IWxm%j"]))) (nRt (n75 ["',ilow/|Gx|'^}=,I&C]","I$OYOsXZ='>NAwtR5[<b","(J.'H+at5H7VnGLp[7#"]))))))))))))))))))) (nF8 (n75 [",O''[Yrv?iNAF)Oh*x>","_y@dTT1H9D.dw;L~jJb","VpE^?I}Ir.7h+mdw_Y"])))) (WD 28 (jI 2278416 (n75 ["L1NRRtD(v}'#p]PAo","S08kkJ)tP^Su1l8c3","A+XeW.(1Qq7vVEo3F"])) (WD 44 (WD 45 (WD 49 (nNB (n75 [".L#*EGv)sWE80C{zn","KO'{($fo1X]iMXX/q","oFx;gpy}HZ]XbfKDR"])) (WD 58 (WD 59 (nB8 0x347aa6391fed39255f38) (jI 2807059 (n75 [">*$]uX_[4,tMW<`1&Xp","=h)g:E&euLKf]@z9tq+","9t'mE#m#A}/b3<)}*Lq","45X#[Y#MOi.^CjTCw"]))) (jI 2553360 (n75 ["0GP$e7GtR,fT(ibI6qcJ",")AYy0ZSJ0pU;?rEh_T,<","0<5$:h.WlRVP&M@#g.("])))) (nE5 (n75 ["$_T27.+uI<OI~3/.","6dB,6G\\$r/%,s/{s","4ssY+pZq\\nU+h.@[","xT>o.cD0aL+<'8"]))) (WD 45 (WD 37 (WD 49 (jI 2413587 (n75 ["'x&hY=10vpObT\\TW","X8I~}Ep=umTs}}yr","'vWS1xPHz2>H4{%,","/0tItpvig4WNvcT"])) (WD 51 (jI 2544914 (n75 [":}.L>r)uYnO2F?]V'","U12456A###N1LHy'p","ed3gDevs`cUotDXg=","`FFH}dqU`z_75Q"])) (WD 41 (nW 0x19defc90e5) (jI 2282640 (n75 ["$HCz31F~R<zfJ2\\m;I","tP@qqmjVhnW%Cd5M9_",";eizTl`2:5p'TA*x{"]))))) (jI 2552849 (n75 ["%3`}*hjbH9vmtOcp","u#X8)zbr7s9ZQ7qL",".I&3L?|yhPko\\f:1","nN1ei@2'l{sDh"]))) (nNF (n75 ["&6ML_/u/[7>%i(/1e","#Q@PL4&&V]a3z(bU&",">=;#>MIMJvM*pqp^/","]aD;wpI/4TOrq1D?F"])))))) (WD 45 (WD 39 (nHm (n75 ["RsU3C4J(=ng'ODy8x~:G","+DZ^<u)HvEm@EuM6.(3#","GHufS4:u65]m).:NODk"])) (WD 46 (WD 60 (jI 2954512 (n75 [")efCC)2wAdrr)tNJ0","%Kipvceu$OLUQr'u\\","je4Z?dLgbHk~*6vS\\","=%7Q}\\#A[^pc?H_1"])) (WD 61 (WD 62 (jI 3085583 (n75 ["7AJX][$j12*P4N^$","YOKi95_$R,*:av8N","fxGYy7R(>ms9[YmX","sjqWHX?N?@'H?[]g"])) (WD 63 (jI 2954256 (n75 ["'jn@IpZqF=kz__'+N","^kbQp:[iXsV:wp+ua","Q(6@4G^)oec;Lnqz~","jN;gn[v:L5;d9pm>h"])) (jI 3085327 (n75 ["$8)=#xQs?w6%a@UV","zk=yuzxwKj3}vV$r","rU95E4.${A~V>Q_&","_;Q/sG\\_Jh^]H6M7"])))) (jI 3220496 (n75 ["$>##\\R')2`'6Yw{a5@","?}p5OD>{X:UHRX(#'h","3P8:HdR<.,I%_Y{avH","H.\\.^oXFx:k%Hs#"])))) (WD 28 (jI 2814992 (n75 ["5,FvBjC'rG\\g^[u=","}>JAc:&8ZtEg6N3&","M~h(FB$wr/bj8\\/>","3sYC@C5wHaXVlc"])) (nNf (n75 ["+&V:^7b=Y<@TW:g^","mA<|`HNAUEHNw0%g","si%ko:JtjHt7brsY","TiJ<2,y][$$0CJ["]))))) (nE5 (n75 ["%@v8n?V,=X2{xp6/%yos","VwM6+5&jjPaXY1`A$)AO","BhDl3d^$T,QdPp_}.J{7"])))) (WD 33 (WD 35 (WD 51 (WD 64 (WD 28 (jI 2233871 (n75 ["jL.wPd,>KP0)eeJ(&P","8BN,Sk\\8*935Isv?|D","U*<zeMpe_(90#P;nV:"])) (jI 2422287 (n75 ["U6DEX@zT+3f[@J%+<6","WqO(4hZ,da}}`6n9<7","iV'rN}$kh}vk6wd_D"]))) (WD 21 JI (WD 21 JJ (WD 21 (jI 398861 0x28704e3c0c0482820aa0e8239dfeee6a) (WD 21 (WD 49 (jI 2278542 (n75 ["*.:Yhxw~uRj<0vY|",".D/9z]e4Rl9H/%\\n","tsiYS/#JU5kM.]"])) (nNO (n75 ["$_s,Oxl%v4[Ys_(Q","7_l|1,1uvjR2M8>$","vSpqsuUj<S8dm8,3","ZnS}#XX)jc`^<X'"]))) (WD 21 (nI 0x82a880c2c) (WD 21 (jI 2229776 (n75 ["(Hy9)8VojbygK`M/B<~","kJ36[G7QbzZ%?%rM5hi","vmnWzLc`EMV(`<q0:t"])) (WD 21 (WD 38 (nJ1 (n75 ["^:XQmIL^^Xzk2THd","i|X8B]VJDoi.)g6G","2PoyQ&Cc1;PGCK=u","XUFl/_$xWW&lE"])) (WD 65 (jI 132618 0xc107020081c6ff6ddaa) JV)) (WD 21 (WD 44 (WD 49 (jI 2409743 (n75 ["O,,&9Ts+lp(icQMM7r","/MsdN<62lf]zB'b2{s","/f[D1&6W=JU]R#XN:)"])) (jI 529169 0x9587184a75a952c707d2067ce20279c08f0237)) (jI 2549011 (n75 ["5tk8fuxJ]M6:T]>>b@","Fz:qA9kyLWq}9F(ZLB","rx,3]_u1btwIk]xG50","]:XlYIDEx~n^5|m?>"]))) (WD 21 (WD 38 (nF3 (n75 ["$Peg9:6,#Ha34s4B~1Hx","PH;JT+fH~sffU#{Hbwt,","%r{mClcdh(lM__x|=OR"])) (WD 65 (jI 2545168 (n75 ["+CHm+s{y/vP1izv%$KK&","WjwNa~j~Un`bn{L@m?YY","0)rxc3B@L\\}6%ll=5x~)"])) JV)) (WD 21 JQ (WD 21 (WD 44 (WD 66 (nRP (n75 ["HgEt[m;/SK1XT~_x","0q}zMga}tU^Q0#r}","=H@.7JwlK(*(k(CA","di1$latAYbZh7E"])) (WD 38 (nF3 (n75 ["$Peg9:6,#Ha34s4B~1Hx","PH;JT+fI1D(d#A@D=cFN","#VP*qZ7|s<)|57ku&b^"])) (WD 36 (jI 398603 0xa38c0e0c09ce7cedd909b5055f) (WD 49 (jI 2364304 (n75 ["$3R.%=NZ%xD*?dA[nU,","A''t&|}vN[^2q]|7;}3","f*z~Aj{}kaZ9ZIBd`:"])) (nMv (n75 ["BgtzIKoOCS#VUA3bDN+","RY%hukp$ab>W,wiqv@[","PyOt~R3Eol{<mXJtc"])))))) (WD 66 (jI 2417939 (n75 [");+_<$#ktXE^sAath_","(9sn)+bXLQ;5Jv^ua[","b.Cg>+Cm\\\\&Q87L?JR","kScVJrs{3@r,'=W"])) (WD 36 (jI 398603 0xa38c0e0c09ce7cedd909b5055f) (nRh (n75 ["$.STz<7q0<~PuTc3cC","dJTO#{lZf/?v*}\\@?j","f=7'L{_a`1iRQvH_.r","wcX@Jg)kN$H%MJaX["]))))) (WD 21 JS (WD 21 (WD 42 (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (WD 49 (jI 2278542 (n75 ["*.:Yhxw~uRj<0vY|",".D/GcQC+XZT7c8tb","I\\6|ih(MAT1%@Q"])) (jI 2557200 (n75 ["J/WK=s(>|kOt**V5:nmz","s'~*1'`+C:ugNi}1Wa?#","M)fUD_JrOVx9@ucvZ{P;"])))) (WD 38 (nRD (n75 ["&0)2g3wIE<A0.p4d?Ej",",`J+YC0`kW],Iv)~G`^",")9yk:Ve'ex(6%'q0FZ8"])) (WD 65 (jI 2544912 (n75 ["SN.;IY6_GKNEPlh9~8?u","ZNz94U+qWAg&^:IP/(kA","#3V*XY1w2uFH4?~4i97"])) JV))) (WD 21 JT (WD 66 (WD 42 JW (nF3 (n75 ["$Peg9:6,#Ha34s4B~1Hx","PH;JT?.$Q8f<msF8UfW%","f=yvE>At#B^AmOk(;9o"]))) (WD 56 (WD 40 (jI 529676 0x28e11cf060444acae2fe4d29ab30a1f) (jI 2696468 (n75 ["FitJj_qtljq4<ZJ*4=Ux","&T8ZCok@g.yuf3*<s#YV","TT:~aPba6/\\[a@X'3*B2","nb*]nZc)o]TV9/Fv/"]))) (WD 39 (nRh (n75 ["$.NE:nC9bZ^0~vhZxd","BoImV(ZF$A9wkK_h)I","P[d/H,YM4,/[INK[|_","md#7KdmAP%QJ9)ECh"])) (WD 47 (jI 398347 0xacef0c1742a72e1fc03bf3c85ef) (jI 2549011 (n75 ["5tk91CI#`u{msxX3C|","2eTIKwvd(AIE2P4X?8","&i>lrluM,Z1kiI;=\\z","M^HP27oG)f6u`Xp9M"]))))))))))))))))))))) (WD 21 JI (WD 21 JJ (WD 21 (WD 37 (WD 40 (WD 41 JX (jI 2544914 (n75 ["9_a/%tWsq%>U.T;Bx","K.te.&t~HznKY?W~u","ckjVjRV#zm/k#(n'=","?^:6[fg;##;JFl"]))) (WD 41 JX (nNj (n75 ["$.,k5]A[fJz>.87n5`","`_t:(XuRrnS:;8~Ec4","1fZb+65bv#r]ns0mTG","|j\\3s.}2@Q5,.uNoq"])))) (jI 2553102 (n75 ["%u?'e.'^S9F#Gu5V;","Bh@sC$A]3m=)0E0<F","\\v[&LGz%APG%F+7[."]))) (WD 21 (WD 28 (jI 2278286 (n75 ["*5=yi^)fG3w~RNx","><*A)4pXo]p'=yN","QaD]nwla+|1]/;"])) (WD 44 (WD 49 (nRe (n75 ["%+X$i6E>lhrn|jE^^P+#","T{k(G5zFanO;p=V@aK3K","iU5?J)^7}vmBB.aZHLYc"])) (WD 67 (nRe (n75 ["S/ve\\JB>7hxxL{an","+0Rzl<KksTj[~j/W","s.VV#k82xJjWLQ#s","dV~ky\\1(mJ`8u"])) (WD 59 (nAg 0x83b216183882a) (jI 2831890 (n75 ["q8[B?M{TH<c663<v(ZE","_nOz=~<14sq,au0IH1G","CPU'm+whLtnYwiIn7ei","HytLSMn5KBk:_|R9"]))))) (WD 37 (WD 29 (jI 2278286 (n75 ["$jn#q59}M(]DB}s)","{+yf56%O~7\\OKjOS","wvOB_niFW*nX7w"])) (WD 49 (jI 2413841 (n75 ["k/V[;8Mhqqk,D?v^8t`X","P_pS/3f1I}.LTj|}`RNN","njI3B`HS_%MjK5oND}?G"])) (WD 41 JX (jI 2552850 (n75 ["3{/Pw~dp*cZkv9.?z","\\IMEkjCV2m1p\\Um;1","g.Gz42QGGohf7[eeD","np=1ET~%hoC&ZV&"]))))) (jI 2552848 (n75 ["<|x'IaL*uB_6?|@1M`4N","8\\D`AIhv@9pzy*m(&aD#","cO[i6k/i6)mngC=I8^"]))))) (WD 21 (jI 2545166 (n75 ["+dz9.EV8[aWO|dv?aZ","u?R4qF^%q8]drqpov'","#]?)@rcd%}#|[f8b"])) (WD 21 (WD 37 (WD 47 (WD 40 (WD 41 JX (jI 2544658 (n75 [":oJfl.q}\\L$Oqn=:","DfVdS0AxNPoPd>qh","5IF`G\\ZT)N}^NNN4","mhH`fMe2u}<X/,C"]))) (WD 41 JX (nKI (n75 ["(qV~A?b&=%j@&~~5i3",",T{p/gXz&mJ]C2/[k1","ymei)VW(1x&R_>&Kkj","9K>:46KPLAm;$.[i"])))) (WD 44 (WD 54 (jI 2499726 (n75 ["'rpPX}@kz0JQ6)Rz`8","JvOo0JZt`'iW64S\\[@","YA7AF[J/#jLa>bTZ("])) (WD 42 (WD 45 (WD 24 (nJ6 (n75 ["$Y)gxs;Gie+frVE&O>x","`d'm=|%@>*e_o4`khWj","fF.<1/bT{#?QW.4I5"])) (jI 132490 0x92023adf182a2a095)) (jI 263309 0x5344550f00e5fb086337b015f)) (jI 2557070 (n75 ["$9nT8t>A.Nv=F5?Fs","|B8Mf8^5nc$pBX0wT","VcR1=Ad1)G>ohfYH]"])))) (WD 66 (WD 45 (nSE (n75 ["$4SuI<C[_cDQdt>:m\\","nm}HcFl#n]^;}sQg}q",".U'KbvM=F$]mbiDp?\\","g,*Q=G2cxP\\J%17`"])) (nE5 (n75 ["=s9)H|X1t>E?y2&Y","17AZuD?joOxpz}Z5","c.9xUXB9d67a%rg(","vFTFM$](mk{Ev1t"]))) (WD 68 (WD 39 (WD 45 (WD 24 (jI 2831888 (n75 ["$KNSd<E|xNAU]{,M%","XXoaNA\\C#H7(BjN9a","i/;>mDeI?,~d\\K=6N","guvp&9h=^WA*3?"])) JL) (nHm (n75 ["D\\(B5>vq}FO0'(JS","VcxblEce#NfM03c|","A3hOQ*^&]T)tQdIt","Pu%:HLp`oAlW)l"]))) (WD 29 (jI 2278417 (n75 ["%TxBNHBUO;A5U73tAu?","AZZrI0%W{~4flupL\\v%","+IMI;$P/@gH<'wg6+"])) (nK 0x83a60fa221831058))) (WD 45 (WD 24 (WD 46 (jI 2540941 (n75 ["$4T9SIVy'7Vz7Aww","IN}$fp@HH5pr)S^U","3iwCB9/h_;|[Af2"])) (WD 48 (nF6 (n75 ["$BCM$fjnwysGnsr","l,N[5)O=2FY6OX.","=l'Alay(hndpS#'"])) (jI 2426253 (n75 ["*^uZ47%d#?A9`@k","Ph;ng^Szq&\\\\TZJ","Or/'fNxyr1mDVm"])))) (WD 29 (nF6 (n75 ["$BCM$fjnwysGnss","uN5bS|on[?f\\w~m","TqG.ch,]Glg&|3&"])) (nLZ 0x24f27cb944095))) (nRR (n75 ["K9s\\,(W6Cz;<>9A\\2","qQ7WQO^uk_b{H{;FP","~H`0F{;9tl<xJ4t)h"]))))))) (WD 42 (WD 43 (nCq 0x49c33aff401b6d5) (WD 44 (WD 45 (WD 46 (WD 47 (jI 525064 0x93e379bd4b1d6e782a7) (jI 525448 0x18f9ceafa82049231823f)) (WD 49 (jI 2823181 (n75 ["0rV}IH|JFG>eX1@|G","9WfdTd/K5PUqaHsyF","U}M/~?gfqvjc@1~=i"])) (jI 263051 0x338952763f336c06f80af))) (jI 2143502 (n75 ["6(r[{y+RbKiQ]nb<","){hN=<BX_gOi;Qk=","kR`J|K9VHwy;yx"]))) (WD 45 (WD 46 (WD 47 (jI 2954255 (n75 ["Kw5G4^faj|tfyPv*}H:U",")h]GN@MEccB)}_aQP#e8","yLwi31a%(b4Ku@>K}Iz$"])) (jI 3085327 (n75 ["'y,G?x~')3n=0Wis","F$rg{XURO1q3IcL;","Q~*A\\1QXc7FaBrAp",";TZP&ij[4{LW1$"]))) (WD 49 (jI 2823183 (n75 ["5d?G=#i8qeBdfdLe,yT","0pa6bksMxd%9&4J1jVb","F62`.U/#6aY2x9AB)@"])) (jI 2233485 (n75 ["(tYAl7h3<KxQp4d","Hm}HOw[J<=[epcS","]xUTC[L59^84V@`"])))) (jI 2147600 (n75 ["5PK([0Cz`RM9~<EHi8","l<z,7.}Cz^V%.0B.hf","hptF4\\x\\vuYK:tV9"]))))) (jI 2233485 (n75 ["(h(th]>2iD1{M|s","iT5@'aK?[=BN;so","Pfllx1^Mc|/WpSg"])))) (WD 21 (WD 37 (WD 41 JX (jI 529803 0xa2c09008e0b803b1f873cf5)) (jI 2233614 (n75 ["en'_VH2x=4yfMg(P]","7`Yig?GXJeT'OLN<<","zio&dg%MB6W<U?TW"]))) (WD 21 (WD 24 (WD 48 (WD 39 (WD 52 (nRg (n75 ["DpGn@j7EC/shl~r6=1","QpOT^1<wAXSN^7{,~L","NIdB:CG&6MFzp^X5"])) (nE6 (n75 ["1`B\\O}+QsfcdreDyT","5NpxtK%]7LeE&tILo","Fb'^C=kJS.KS7<RcR"]))) (WD 52 (nRg (n75 ["DpGn@j7EC/shl~r6=1","QpOT^1<vzs.r|`Rvy+","Ipcux.?[X()'?N{>"])) (WD 53 (WD 58 (jI 3097614 (n75 ["%Q/|KR(qu&*t[rU]tr^\\","ruEt1X5(MGenT6vF~Fpb","~ty]<+}~,QcSId'UQ'(m"])) (nCT (n75 ["EBA$H(U$E9m/i<BZ+R|K","*v{T0MmC$6fdE<n[>O_F","9B3Euz>hZ|S>a|gukdpA"]))) (jI 2413966 (n75 ["xJ^~M+2+HT,DvSp5","4gDO]E*M*n+C6CEc",":#wY;_A760n+W)j"]))))) (WD 39 (WD 44 (nJ6 (n75 ["$Y)gxs;Gie+frVE&O>x","`_zXE2Dbkpf/nBX#QEm","e7W$5kDpdhGQ.soYX"])) (WD 68 (WD 45 (jI 2819600 (n75 [":y&9y|zi/d2'F6Ils","Q)zJ+T7l6s<Q#u]w5","qW#JWsF3*V+gCF)|`","Q\\*(oe&W1]#|Xq"])) (jI 2413709 (n75 ["`a9H$Ao*lFu3O.Q","6sF#?hDG{F\\XqV9","KR%i=d?`:tU~WA"]))) (WD 46 (jI 2557326 (n75 ["J?>f$TnTSuAIWpimN","#/^L^=Huvh]Mk$Jba","(riuF,G@v+~GQY_Y"])) (jI 2426253 (n75 ["BYYFdp.n$6D+MB'","9r>?3j5E)~ge4zF",")ghA+#9RXtuI9@"]))))) (WD 47 (nBw 0x1d5f8335) (jI 2413709 (n75 ["`a9H$Ao*lFu3O.Q","6sF#?gfW_`{]6h}","}@=Jt=4\\v49.41"]))))) (WD 28 (WD 48 (WD 52 (nRg (n75 ["DpGn@j7EC/shl~r6=1","QpOT^1<vzs.r|`Rvy+","Ipcux.?[X()'?N{>"])) (WD 53 (WD 58 (jI 3098126 (n75 ["$f1\\1w3f.YUp;Wf~","Q4#Q7m8O<?bcMe9<","Gr7#vEL&(sg*~z9*","#zM&@,vnJ0c&`"])) (nGF (n75 ["4i81}rs|5{t&`|7]H","^PI`bm&,2a,xndGU}","2Bh}mogwA$+Nh&z(m","1/+1\\s|84V>q#h\\"]))) (jI 2413454 (n75 ["(=37U.o3@Td#V)N~","^`Fs0`TPauP7bF|(","F#?Y,|1%*a;(Y;e"])))) (WD 47 (nBw 0x1d5f8335) (jI 2413709 (n75 ["`a9H$Ao*lFu3O.Q","6sF#?gfW_a\\LX{6","A?}}MHL#Ft/&[@"])))) (WD 44 (WD 45 (WD 49 (WD 54 (jI 2819342 (n75 [";WIMQ;'+y,UC9\\QzfF?","7c.z't<'P2ioSM=Dk,L","x]r%D+vrY[\\uSER;JP"])) (WD 47 (jI 2954510 (n75 ["2&QU\\>Er1cos*@dxA~\\F","}k?jP)Gk:=i{+^`UQELn","DHq@;q)[d?K*5]y$JxA"])) (nGB (n75 [")+$o~ZYm|iYwP>>{R={","}Vv(>72Zi=2R]4)%cY%","NlE]RFH/|g5uD<Pj2Lq"])))) (WD 67 (nRe (n75 ["S/ve\\JB>7hxxL{an","+0Rzl<KksTj[~j/W","s.VV#k82xJjWLQ#s","dV~ky\\1(mJ`8u"])) (WD 59 (nB8 0x347aa6391fed39255f38) (nKF (n75 [")M[`f{FBSHs%)7_&w","M70{B95rm4EX0+vto","SZe0)MQSl#Da80$dY","ZgTt[Tlci**~8M/"]))))) (jI 2647186 (n75 ["0g?VH/=.xaWB_)gn'","H4+.,w{.ikM+J}S9;","zuHQb&bL<IW9h{ryA","bjE{Qyk8NyVmEM=<n"]))) (WD 49 (WD 45 (WD 69 (WD 47 (jI 2954256 (n75 ["7A37C`5z(s%_tdHR?","Ql23yN`'5qhcRGXRw","GupzG&Hxnj9o}4[d:","ClwkCD[iItGWUfi"])) (jI 3085840 (n75 ["Xw?faa4G|5R5bzl?$W","_&j[E>F}eO({cy3P}^","k7_:;9W4CY3R$Uv7sd","Te#O.#IkGB('Ga0"]))) (WD 48 (nNf (n75 ["4bjrii'm*}g[w(%F","VM6U\\rIr{LUjXkkn","Tsb5:.NP[%C*5G;l","hQsezZ.RAs:5=2"])) (nE7 (n75 ["$+MI0/8$2uZ|yH+Qs\\EL","u|nl)hpOZS6yvs=%|W,S","YZ>:2q_%R8._.Uq1sBj]"])))) (jI 2413710 (n75 ["*JHB3]665%]Vj~n5","t)=<avcsLUcUQo}c","XX(bVc,phwz%6532"]))) (WD 37 (WD 41 JP (WD 29 (nG 0x83a862) (jI 2552975 (n75 [",OC6VI2C'/(ny`fq[{","(pqYO'o//rSD<l.]ry","vgNcs_yt'HF8OUBMqs"])))) (jI 2417680 (n75 ["gE{;7{)XGV3VA8EX2s+","[^Hidq^9yoJ2<Tzt=7#","QR3f9M1RIfD0$cd_^;"]))))))) (WD 21 (WD 37 (WD 47 (WD 40 (WD 41 JX (nJ4 (n75 ["(Q25Upr;=M/I^.58","y4=npLV;LTBkHu)>","?M~MIW`s|ZNn^h}r","z9?SEy4dm8^DQFB"]))) (WD 41 JX (nKI (n75 ["(qV~A?b&=%j@&~~5i3",",T{p/gXz&mJ]C2/[k1","ymei)VW(1x&R_>&Kkj","9K>:46KPLAm;$.[i"])))) (jI 2688144 (n75 ["$q{hjVfB3T*d'>'j`.Nd","TQ|&dhRPn)BU9)**N~jY","9Bc$Hjsw>J#{XxM,4,0z"]))) (nE4 (n75 ["qj>YNoyK>*F]n_6`Y","g1xWt3^M3U<[5\\QKt","<L4m5WFFmKzap&IU"]))) (WD 21 JQ (WD 21 (WD 44 (WD 37 (WD 39 (WD 54 (jI 2368783 (n75 ["$_Y+L0<eR_9$cNXKS.p","1N\\MZe~0Yde~`}I2,^u","K~.6S3MbXf(hN,ykUfe"])) (WD 66 (WD 42 (nCQ 0x1e006fff17aa) (nJ3 (n75 ["7%Q/$yDl`W3N@~UMf%","O[h3*sLh/eayb3,_x'","F$b<jM/zWFz?jCG:\\K"]))) (WD 45 (WD 47 (jI 2954254 (n75 ["$jG[Etet1R._Dn)'<,2z","k2*Dl75qoMZ@hv#_2:1T","pdS\\]LcJUTLq>[q~;r'"])) (WD 24 (nJ6 (n75 ["$Y)gxs;Gie+frVE&O>x","`d'm=|%@>*e_o4`khWj","fF.<1/bT{#?QW.4I5"])) JL)) (jI 398221 0x22a86a231cae00bf25b21f29011f)))) (WD 65 (WD 55 (WD 54 (jI 2496016 (n75 ["%v3iqn,]5#/.;eZc","TaT~}W8i9\\va@gO_","XJarL:GH`2JWb$@(","i.p7GXFiYn78r_Q"])) (WD 42 (WD 45 (WD 49 (jI 2413840 (n75 ["$)B1Be_yH?|R|wlE\\4[\\","&&dxT/GkKAH{*l5KZYsQ","B8ZE4%W:R]dG<J'xV`"])) (WD 67 (jI 2696337 (n75 [",;vk,}(:DL9%t:1#","YNMlzkc<x(|bC:<X","c7[f%pdsN@>F`23`","eIBTbh`^hgSeuxt"])) (WD 59 (jI 2688527 (n75 [":Gee?=N~Qd7/t=},]&A","(k~(qcFrSy[x)rlEJr:","CNpt^+5Flq@hUOvF*f]"])) (jI 2831889 (n75 ["7f=ry/0o&q_MzBO6Bt","(by<D3^piQz<%az[>0","P_Qv:?%aW6+1(t>9J&","ze|KgcR9TTAN;%="]))))) (nH7 0x9483409343601cbe52b032a22011f)) (jI 2544912 (n75 ["SN.;ZE7,^){Azy%+9R>]","N3CT9Em*ZBqdI4TQdnU:",">u[N{A|FPEoW~IW_|6y"])))) (WD 45 (WD 66 (jI 3221006 (n75 ["`.S0:kZm^xG,7S5]","(s}#pLLWgiA@7]3+","v1d)Z>xDV~rrG)^.","OO7<Nsg+3._2wy"])) (WD 54 (nRx (n75 ["/mLfp/`B'BKa:X*'2*Z","RuXW6CCA{HP~Mjy)FwA","DtDde${Bv^NJD;HpBJ"])) (WD 47 (nKQ (n75 ["%Naak#,YT2&5|yCW3ur6","^\\,bnzD(<y`l@efAci6W","Qx5'Z{T1Kp3wkAtjYdq8"])) (jI 2499728 (n75 [">V5`9BqGvQ:T9<\\EZ6{I","*[|36(o:9f@:0u_UWxB<","wu>lXa<+@8`3Q,'>l*Y\\"]))))) (WD 29 (jI 2544529 (n75 ["KafAN8P>3ie@X_A;E>ML",":sm{etFpE&XbH#lF/4Y[","iAWEEW,_)fx\\tuE];w"])) (jI 2765711 (n75 ["H(au35>]Nl'V=#N^Q]_U","[S|>R*U|l.A}^KSczx=|","%hYgkLn&FOl;u~G=YT.0"]))))) (jI 2556815 (n75 ["&W{g2:p,3=$.0Lb~a&/","M<lK[=^sBDG/%B^\\?+E",">K2L+5:]NH,5RU0P1"])))) (WD 54 (jI 2778638 (n75 [",%+8uAK*G,En&fg7i[^=","hbZ{?ht+2d4)Jx}VN>{w","p[^sT$pN4xRK2?07;vW["])) (WD 45 (WD 46 (WD 47 (jI 2954509 (n75 ["&YD({OqZ'%R16y@aSxo","Q7OrBWkR?F02H1Dv8Xk","GBsv\\Vi}kE]976;$w"])) (jI 3036300 (n75 ["$mn1.W8$3gd_C)I`2G","V|e}~'}1t2rqcU5Nxj","U^XXC|3cVqnY^^W9Z"]))) (WD 49 (jI 2823437 (n75 ["V1ijA[q'^wj>UX_`6","?mY9S{N52.kZk^yS2","W@s;r:.J#R{?'d9Yc"])) (nE4 (n75 ["qj>YNoyK>*F]n_6`Y","n#D5:?t,C%K#U<Y4H","|x~h]xF}^QOL%5J0"])))) (nE4 (n75 ["'u.dV%Ypfy|^+a:I^","a'.Ce~kI=_{2Wr`=^","C(Kx_LX<^Zw189ha"]))))) (WD 45 (WD 46 (WD 47 (jI 2954512 (n75 [")efJItk$x61<bkr3C","wn&A2S&n[)OHrAZv=","Cko;.EldVAlOg}s`I","La:\\I}6QKRO+6Dp&"])) (nSE (n75 ["'jjltC|eGgFv~crM|","Uu'5e.71iggnFcK'4","&)NO~Qy*]1IH]x@K%","I5>x@MejkLpOfllC&"]))) (WD 24 (WD 39 (WD 48 (WD 52 (nSJ (n75 ["6wG?t)kEe2(#?$1:u","K3?xDh$$Rb^\\nDH@R","aKq*>zw`B1=m>\\f$3","`RF>Sq5Cz89(R_L#J"])) (nHx (n75 ["/P}ik5cd6fl9U7khQ","iO%gDopOiq4',D/^o","&Un5oi%*>1O4?QqG}","~S.l)A`R^/iA>$uR"]))) (nEC (n75 ["&>X+ipN.{gd^DS.gY}ZF",",WazZs0~~q<e{PYYq=>b","Od<0hdy\\MYUhk;&bG|E"]))) (WD 69 (WD 47 JY (nSE (n75 ["'jjltC|eGgFv~crM|","Uu'5e.71iggnFcK&y","k3@>()C||9',C?0z7","2pCYuk[:N/r7+;YPL"]))) (WD 48 (nGE (n75 ["D`\\(mH&jV?Ip[U}nd","e@Hw`v'e>@)_6Gkd/","C_]G;$1O',o.d7oSF",">7LxnMQ=ffBwxkU"])) (nE7 (n75 ["$+MI0/8$2uZ|yH+Qs\\EL","u|nl)hpOZS6yvs=%|W,S","]=,%?+njj?vL<VSPYBrf"]))))) (WD 49 (WD 69 (WD 47 JY (jI 3085840 (n75 ["Xw?faa4G|5R5bzl?$W","_&j[E>F}eO({cy3P}^","k7_:;9W4CY3R$Uv7sd","Te#O.#IkGB('Ga0"]))) (WD 48 (nGE (n75 ["D`\\(mH&jV?Ip[U}nd","e@Hw`v'e>@)_6Gkd/","C_]G;$/$mkBx@Y=a3","X#Mb[fOhNnbd'`["])) (nE7 (n75 ["$+MI0/8$2uZ|yH+Qs\\EL","u|nl)hpOZS6yvs=%|W,S","YZ>:2q_%R8._.Uq?X,3+"])))) (WD 37 (WD 41 JX (WD 29 (nG 0x83a862) (jI 2552976 (n75 ["%@|sC7IwKKX\\XTS(`xb[","jw[QkUx%n/pH@u_a6fy\\",")U'Z=KThmG[10']axT"])))) (nEC (n75 ["&<rre:,Hir|:4IB{P=U)","78N]Va`rl3No2)ifG2b=","&ggjz2=IkC)XPn`W=8\\"])))))) (WD 37 (WD 42 (WD 68 (WD 36 (nNY 0x1440c48f88defc05be8a75c2046f) (nHo (n75 [",Bna]HRkzrnT*s.O","DAMu&i,PqdlQ&F+:","}Zk~:d1`<6nxhHtj","LW{hvH?%1j11r<t"]))) (WD 39 (jI 2290832 (n75 ["erJj~6SDY(wD/]5Yc5","1)%@?7/fC&mL4+_1KN","|L$(rTJ487a7@;1O:"])) (WD 70 (nH6 0x9483402386c0377c812eac4a22011f) (WD 36 (jI 525320 0x4944e6fd01bfa28ac09046f) (jI 2422031 (n75 ["1e1iF)%>:9|TnSxvUC9","L29atytwEHLG{Krip@y","n@<t()(&5A*^lDuaH:"])))))) (WD 65 (WD 39 (nE5 (n75 [")OMRR#ao\\w<lBV9S","(<}Peoev4:r1KLaS","L&7I4{Y*SY=fTa}p","NL8,Qqy:lze{d"])) (WD 55 (jI 2544914 (n75 [":|a6WjtR#K0X;(QR|","_=UNq@d`o,%bzPt4[","S~dg}~C/gH;<aUrO~","J[RQynU+i^DIZ2"])) (jI 2409745 (n75 ["&Ef;elhRJqAb`iQLO_<e","D_Dvb<6Sr/LR}~[Z$GLi","PTof,8Y&j)OnrX4*(omW"])))) (nNR (n75 ["%6%R'g>75p5aT;QG4","*NHr[|m]~`,|%HiWr","Mx$N:?YzF[G2i0Sj\\","Iw4F~4J&)gb~'V>"])))) (nF8 (n75 ["$`TK,?Jc<V6uFOBlMrM",".}mzR&KPh#{+khI~XUk","9&V*BphDJZ(3=zy\\pqy"]))))) (WD 21 JS (WD 21 (WD 66 (WD 42 JW (WD 37 (WD 40 (WD 41 JX (WD 45 (nRE (n75 ["/UPO.ZkN,`N_=vL_","&,6`\\0=GvbaF)Vr|","1NZz#nF)/B]Qs\\vM","^m:oLjpaRDi7A"])) (nNi (n75 [".99oq(U_Sy=*mP?G*L@,","]KK/$SL+:Vvlt+r``(=T","i'Y?9s2/?EgMZjpvYS))","Sab,k6}x..G<10^Nv"])))) (WD 41 JX (jI 2831122 (n75 [")nr2^jY0u+;8^=.^EA","|z[#*F,[b>t'Q$[oft","X1J59V^TBwBYG*{&Z`","5uV]HI6X%dO~IJM_"])))) (nE4 (n75 ["qj>YNoyK>*F]n_6`Y","g1xWt3^M3U<[5\\QKt","<L.7\\4(&,*#)cYZd"])))) (WD 47 (jI 2544910 (n75 ["R5MFTg<Go8q>yryk)k","5j92Hw=cY:7sG)|\\=h","waBIp9JG+UzB+j=Zt"])) (WD 28 (jI 2278286 (n75 ["$jn#q59}M(]DB}s)","{+|1/$r8~K@KJefv","%C0g5Quz4Ki$QK"])) (WD 44 (WD 49 (nM9 (n75 ["h{n8ZgBkk_k]mwY&Iimm",")jo_zg{OLf,Z12mi#<9l","'srW7.}rX+\\CyT;CTH"])) (WD 67 (nRe (n75 ["S/ve\\JB>7hxxL{an","+0Rzl<KksTj[~j/W","s.VV#k82xJjWLQ#s","dV~ky\\1(mJ`8u"])) (WD 59 (nGv 0x3a5fac2595) (jI 2831889 (n75 ["7f=ry/0o&q_MzBO6Bt","(by<D3^piQz<%azZ0g","0DizYoOn|?z6(4yrt'","9.|$KkUpIVTSP`I"]))))) (WD 37 (WD 29 (jI 2278542 (n75 ["*.:Yhxw~uRj<0vY|",".D/GcQC+XZTF9M8/","5wX]qBX3[y1Koz"])) (WD 41 (nW 0x19defc90e5) (jI 2549010 (n75 ["0hz769ay'{~p*9ZIf","DG4p&^'T`2$$ZqsBq","=XJ$<wg&`T<9Re\\h9","UJ+4l0?i)0|f~jvz;"])))) (jI 2552848 (n75 ["$W(;%D=;:1>L{(S;Yl$%","^2ump[#\\3fJ}x0y):A`N","'}jT~R{lOS^e.L>}>&"]))))))) (WD 21 JT (WD 45 (WD 46 (WD 56 (WD 47 (jI 2544910 (n75 ["%'r.rb8]VFI>MbQCWO","B@;};xcN|v8W>l$V)k","o%C;LjpQ1cI.a}$c"])) (nNb 0x1140478e67b1000cba015f)) (WD 57 (WD 42 (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (nGJ (n75 ["6RY>E{Dt.f_#>VL~k{","x{ZGM?.>6'9tRs37<r","ncl<L\\sc.kFR{*:e)C","tZn'%]lqNK(P5r%$.3"]))) (nNQ (n75 ["&6Sue*}YL401E*xp","~dKBv/(BRUy<I9@O","T]NG\\Vj<x[#R.OgK","Y1Oec?HVBx']?B["]))) (jI 3097871 (n75 ["$c]zum~}Yh0DJq=ee","(>M_kp<$x_~2qVI,r","GoO}w%`0yHwOx>PKE","s`p%)mnzr2*p3k"])))) (WD 24 (WD 48 (WD 39 (WD 52 (nRg (n75 ["Dqfvoy]/9.kT1D$v({","@DhS(Jho=i:AcO(N=@",".^j*@;#MZmmmC<]D"])) (nE6 (n75 ["1`B\\O}+QsfcdreDyT","5NpxtN[4>AhxlpT|e","KSUb8ILHq9uIV&S/x"]))) (WD 52 (nKQ (n75 ["7hJK:#pd996#F}5&x`1I","X\\kd)pwc3MYnRT'%`*Wl","bWKKtDJFi=C'{Z=>hEov"])) (WD 53 (WD 58 (nKQ (n75 ["7hJK:#pd996#F}5&x`1I","X\\kd)pwc3MYiD4Y(^(c;",").#7lX>dD`k4WBesR#\\C"])) (nCT (n75 ["EBA$H(U$E9m/i<BZ+R|K","*v{T0]z]aP?udX1EVkTw","wWbN\\XyVz\\sH+d6K~u=r"]))) (nF6 (n75 ["&l)zQ4gE1?O~^`;","0p,]=EP=v+$'_41",";&V4O69|ZYo'Tq"]))))) (WD 37 (WD 56 (WD 55 (jI 2413840 (n75 ["$)B1Be_yH?|R|wlE\\4[\\","&&dxT/6=q}_~?S3s)=~w","ttUC]3XYgy6[`aVi;~"])) (jI 398477 0x8548350863a9ee0ad224289b015f)) (WD 55 (jI 2413842 (n75 ["S.@YwJ^V'`|5/(ny","1Ly44g$X{hkPED,Q","'(YIJ0JiC#Q;<iOL","_5{+%jZNKa|2XE4"])) (WD 39 (jI 2422159 (n75 ["%{6LN|]LOe?&0cu0z","+}URqnFYVmJ7FL^Bt","QF7THA4WWM:<LNA<"])) (WD 47 (nNX 0x3206f8e757d3102e7) (jI 2425998 (n75 ["7M5~ux<z>S>.z_oM","@xPK(v7VBI1>$}f.","to<^`Ic[&pQ\\EfA"])))))) (jI 2549005 (n75 [",t6KWT_/#oQ3D%sj","54UwPZpfz}JT{J9G","zJViqI:f;Aa2$h/3"])))) (WD 28 (WD 48 (WD 52 (nKQ (n75 ["7hJK:#pd996#F}5&x`1I","X\\kd)pwc3MYnRT'%`*Wl","be`Cr\\A|WL%?D+1ZGWM,"])) (WD 53 (WD 58 (jI 3098126 (n75 ["$f1cMz1$c;uxS]<E","~HS'F1e5:X4mC^hs","afmb^6,gh?MW*{Ou","?O_]%XzJA6pd3"])) (jI 2827790 (n75 ["+RuYfmD#/91HcD*Nxl~","at.VN/r52Mn&KSnl.lI","&aLzgDi.Jxl?es;Rg["]))) (jI 2413966 (n75 ["xJ^~M+2+HT,DvSp5","5Rb|:1d(aLpt{qo4","u\\ORlPluY]jgtSY"])))) (WD 47 (nNX 0x3206f8e757d3102e7) (nF6 (n75 ["$BCM$fjnwysGnss","uN5bmwbw`}i)wqQ","p\\xFlO)B[)([Q0f"])))) (WD 49 (WD 47 (nKQ (n75 ["%Naak#,YT2&5|yCW3ur6","^\\,bnzD(<y`l@efCk\\t]","#=uchC=OF3Z4W\\zPDsNC"])) (nF6 (n75 ["$BCM$fjnwysGnss","uN5bkMYlVOb'Or\\","&4xx^X<^++$2~59"]))) (WD 37 (WD 40 (WD 41 JX (jI 2290964 (n75 ["O1t7?UVrSR..y\\vq:","YQ6@I.GA(LsmK]$WY","9N[ttxcCX?MVVy/0A","0`~{pJ5V:7XlK^R3"]))) (jI 2561297 (n75 [")>O(wMeJRh%D6N&5","of'+R%u{b?MW:If#","$vS>r1R'qt1A0{NL","Q{^.ZX:d.?BR_tt"]))) (nE4 (n75 ["qj>YNoyK>*F]n_Puj","Qbh'y6aQ4wCWM5}=x","fJD[st\\a%Zyl)zL}"]))))))) (WD 66 (WD 42 JW (WD 37 (WD 39 (nJ3 (n75 ["7%Q/$yDl`W3N@~UMf%","O[h2_ve[&2CyHH\\eW,","7hd~{*wn9y,yUy`jBu"])) (WD 56 (WD 41 JX (jI 3097746 (n75 ["=h$uKb_n7$RRmX?d}lu","{$08H1=,r}CT<00Nfs;","skqs0x;;4,W?rH^kkuL","(oxwmmeJXs=%gnyyc{"]))) (WD 57 (WD 41 JX (nNi (n75 ["%T@$E|>mPaq3Wdr$ATR3","ThWGKy9a;\\dhO6]QK4]p","cC$6T(5JsA~&puKA=We}","h;;kv6[gf)jor~v6;k`"]))) (jI 2409744 (n75 [",v{P~P$Na,As<nS[B2X","`#:9VLV'$s)\\.SdkcE4","9ln\\nxvr]Av#qf;u%sl"]))))) (nE4 (n75 ["'u.dV%Ypfy|uB?])6","(KzI1g]tc@ZcX[dUU","X^e4g[Ku##/'a5xl"])))) (WD 37 (WD 70 (jI 394378 0x22881a393e4c7258e84023f) (jI 2688527 (n75 ["e)3v)Z$)ARJ@NtQ?[HZj","{L)az:61:<Y_Bp1Y`Dai","vru}d(#)E.6soV3TgGe"]))) (jI 2561167 (n75 ["\\G4AWUhZV'f=kQnc4'","in3C5Je`Tg.b@jEG~y","Az*aE5`:g|)s7'sq|"])))))))))))))))))))) (WD 45 (WD 39 (WD 37 (WD 46 (WD 72 (nNq (n75 ["*$\\fzlLVUk7NAi_(","QnGrcdxYZO}^YtCo","zTp~P5Zd99&g](Qg","[wmc#6:3(y(F4"])) (WD 61 (WD 62 (nSI (n75 ["8GjuVy:[CEYici\\65A","17vWBnstghGI<#eURc","\\nn2C\\d>6LVIm<?s]g"])) (WD 73 (nIB 0x11c8121c8096fbfd1567c0184dc6) (jI 2827407 (n75 ["F0d0B4)%,/yGLC}\\1'L;","oTXWAVmb>+e6h\\3jh/?`",">4f3:eRijaPBLZGiP}"])))) (WD 62 (jI 2548750 (n75 ["0,SE$]Xn1um5BjHbQ]","4j:%V5at*5@{:MQZ|w",";7>Xx>M?9K5y_YdFj"])) (WD 74 (nNq (n75 ["$fyTroGJeYFd)Yyc","`_kpo&E5voS::<Xs","J.o3wy>7u|:;WDFr","&9/Ym6NPyb{sC<`"])) (WD 75 (jI 3097485 (n75 ["$<yi&CGWH*Q\\)I>_V6U","WvAQx#U1sn.ZC,sYlx/","n4oYt5Of<toe%~i.(H"])) (jI 2814991 (n75 ["%uCSi{0kT5k8hAy{","rub&'ipIo$RP1Fiz","vsjy$VJ{eE0]P<ya",".9Zm;8c&lN5OV"]))))))) (WD 24 (WD 48 (nE6 (n75 ["'mP$'e03Z@E{}P|wu3","0PryH#7}4+&b'g5N#'","`)l5nI2bh:EQFDT*"])) (nE6 (n75 ["'o~#@KO=s|:2BKz&A_","Bz:`R~egq5,))0MwRx","u+WlOlhixHm{RpZa"]))) JL)) (jI 2413838 (n75 ["$dUY3y`ssR?YzcZFn","oNa^k(dbuR,vX#v+{","ry9zCpItJj+[m\\:/m"]))) (WD 46 (WD 60 (nNr (n75 ["[V)6EShYt>++6vMm",",9gTO4}s};Gz&`D1",";c&kR)Q;bW&.]#9%","bm~N:1im;;J&g"])) (WD 61 (WD 62 (nSI (n75 ["8GjuVy:[CEYici\\65A","17uP1J=c'>L+>#`WSH","H(K3+.TIiz\\L6n>Ywv"])) (WD 63 (nNq (n75 ["$fyTroGJeYFd)Yyc","`_kpo&E5voS::<X5","fOoR_CpCdN#zp>F)","s{A%F{B#/[UF[Ht"])) (jI 3097485 (n75 ["(1mU)El@@$Hp@<nuMO","h)5C}|f~'=5cA*J4s\\","PWx+}4[FozZUMhwC/t"])))) (WD 37 (WD 77 (jI 393739 0x406614a100ed25bae80fe00ee1816b) (WD 43 (WD 42 (WD 75 (WD 62 (jI 668812 0x4030d3564e6d7e84b0807fa130425025f) (WD 76 (nNr (n75 ["1g4mXGPec^u1)eSH","'*h,5E]7Od)ikH'[","@JhCVzOH[x>T@&>}","0LY#e}c`d6D'>?E"])) (nED 0x44e3f820738123813f))) (WD 78 (nNq (n75 ["$fyTroGJeYFd)YtP","4r1=24v<e<3vO^`@","M@Uz|O`k`/>w&)(C","S8H4oBNzjHzX;ve"])) (WD 79 (WD 62 (nT 0x727f408f4f004103a7) (WD 80 (nB7 0x790a05c84b6ff5200cf803fe0605af) (jI 656012 0x221631401f137fc42820d104c4962097))) (WD 62 (jI 3094031 (n75 ["$#j|L1*dnb)2S@)#h","4t.B]OMvmtl9WTSHz","@3q0Bj=S\\k?T~^yGH","Hk`1_h#>|+XRs0\\ht"])) (WD 81 (nIM 0x244480d9b4ff806a8553a54) (WD 82 (nED 0x44e0f4408b8123813f) (jI 3220494 (n75 ["ywh$JYHJ&M&PjO1X","H[6M[5B<E3=e~m3w","eojLBiQyDscupJ'[","zzzi)0nz0I$,H"])))))))) (nE6 (n75 ["$55kQa/rx$@VL..99%","ba2iUs:y_&7lt+KT\\s","FlcgB&wP3VnV0[XX@;"]))) (jI 3220494 (n75 ["ywh$JYHJ&M&PjO1X","H[6M[5B<E3=e~m7>","c;LcF?;TFR0$62/<","n6MR@GD$;cun}"])))) (WD 62 (jI 3093774 (n75 ["%{ma;fYl4a2Ua1d,","gQq\\Gb/c7/pj5`8Y","'42hrZteSpmk3}9t","8j>ZwG?+MBSUV"])) (WD 76 (jI 2905357 (n75 ["&RF($WGP0@&xr4(^H.qD",";K0balyzGn$*Ck$A+^K6","%BlsjwW3&u5&SFz@6]E"])) (WD 75 (jI 3036044 (n75 ["8Xv)O:B>9fIe:PFVAh","vJ*%hP>5hGEgz:_b(`","hxiSouQO$jnF;&=NZ7"])) (jI 3220493 (n75 ["%d~/F9bI>Amznj;Rf:r$","o4kGke\\kRUh<sFkmG]{|","7qGzDYdt?L00m,B60%t"])))))))) (WD 28 (WD 48 (WD 83 (WD 60 (nNr (n75 ["[V)6EShYt>++6vMm",",9gTO4}s};Gz&`D1",";c&kR)Q;bW&.\\~;%",",]DX=~40F`%31"])) (WD 61 (WD 62 (nSI (n75 ["(&{8VUDVmV|}%_(jmFl","xPdPzGD,JMgscX^WNAB","K|NuI?2sV&B90b[&Cd"])) (WD 63 (nNr (n75 ["[V)6EShYt>++6vXC","F%<\\q)uZfC4WBlA2","j1[c{zq{kJ<0s}%Z","2Ndl?GJb)\\kIp"])) (nSI (n75 ["(&{8VUDVmO$WNA?fwa3",",IOtyQ8I}5/\\t[5nbtp","b<NkCh^Rx=.|5|t\\@m"])))) (WD 62 (jI 3220750 (n75 ["$rI6NvrXm%`eaSLs","Y>dig,I]e}I\\>SM(","/JL7.]c?8[qvqge>","N(4RE[/z>(Wl@o+k"])) (WD 76 (nNr (n75 ["[V)6EShYt>++6vXC","F%<\\q)uZfC4WBlA2","j1[ce.Y|:#bl_6*Z","}WzR7Wa:K@$|g"])) (WD 75 (jI 3097485 (n75 ["$<yi&CGWH*Q\\)I>_V6U","WvAQwxr[1Inf>w`Q8BA","JP+vfAQ/4x`bS80<B}"])) (jI 3220750 (n75 ["$rI6NvrXm%`eaSLs",":0ttCC$>mw[5&zE9","T/*5]:4yvQ21ZKK}","#\\yhPDe{sEa<P0WC"]))))))) (WD 53 (jI 2815248 (n75 ["+CGKFt%HURX_pXFE",";S'(5XoSn&jnV/7e",")|~OAwf]x?RJ|diK","`%u.L(nPr}}[+Y"])) (nE7 (n75 ["$+MI00kvWg6QIB_>mO/V","&B1ldjT(=o;t.*#KX?0B","PES5xuvB+$9(a/0hF2yK"])))) (WD 69 (WD 84 (nNQ (n75 ["lRRp%i_'>Sua73kI","QsvHD(3Zy>Qi4~Jg","kFhC.,('m9{$R5U]","D?,#()j,YxAKfW:q"])) (WD 61 (WD 62 (jI 2954767 (n75 ["2MvO_u9+2g~^h2JT","UJ+9y7N|BD~d5+6;","<Ppiu7HWrv5f$qcM","TxHz:\\|kVuPKH:T"])) (WD 63 (jI 3097614 (n75 ["\\3dK;,ck{fB}ACa6","uXNBqTl'bInR~qB.","80OrIN?EmLPa0p2z","s_k\\PN.XQ][)6"])) (jI 2540429 (n75 [">shd,Rb(wXB&`]:u","K5WZgT{9.aXT:R{l","h0V:XdX^OY0P<8"])))) (WD 62 (nE6 (n75 ["'o~#@c#4UIuJ`2wQ2=","Xt{zLl8^,k^U:=w_[D","^PX<f<rzH7HFU{N\\"])) (WD 85 (jI 2553361 (n75 ["%0`et|y(b:^L/fX@","v1:nO{qR6{+A\\M_2","SpLt4*Ic/0]A1@Jp","pL0kpmnO.R|3Qz`u"])) (nJ4 (n75 ["+*oq_fN#^~R]Due1","_Dr[63v@bC#?b.${","=K'UO00y5&f%$bU6","t'?,QoH9fWzq}@o4"])))))) (jI 2549262 (n75 ["HS0EycC/b}Y}`F\\'OT","Q;K3]HCB:i^K&d:TR{","8J0_efrK=RocP~82"])))) (WD 44 (WD 49 (WD 62 (jI 2815246 (n75 ["$*',^FO13p=rfhW(?U3","ln0?6jhCzp|eE(B{e#]","r,%(uHg4x[@lX\\Wb%m"])) (WD 54 (jI 2815246 (n75 ["$&MXsb|OLU]`@r&A?TC","_MU|p64`vm6M8kEV_12","s:4O$a*L7jUSAaicegG"])) (WD 69 (WD 63 (nKQ (n75 ["7hJK:#pd99=XnSJyur|K","CMZ<a=Bjm.Q%+QT&H@E'","}06'Z%Qw5EV'fFo3x2MQ"])) (WD 61 (jI 2831248 (n75 ["+Ya*(0mMPsb16fW:","PERzsEj**vclkWkx","ZDIL<7]onm,i[mwy","RVd,y|g5G):~azV"])) (jI 2815246 (n75 ["$*',^FO13p.S>4d_;b>","iAQ^Bg}$>w<;|x7&W^S","Eu#)J~{r)Hc@dq'Ly<"])))) (jI 2815502 (n75 ["+R\\Mld*3rs}9VY9FJEH","%pIOTi;10'yjy>~[Y8+","E:k&%c&Am/W}pA6.qf"]))))) (WD 62 (jI 2413839 (n75 ["J'~:&seZf`=JDxYPo;","%j;m]APmvnH/At8Q\\\\","a{A(*fDcY/+0GCu2{D"])) (WD 86 (WD 87 (WD 61 (nB8 0x143e359fd731791d6138) (jI 2815503 (n75 ["EGA<U&~SrFEY0Ktl:(GW","nsYiI^b)EO~Ig\\4[0Tk2","{MGmdus9rw/9hC^SoJfE"]))) (nGB (n75 ["$|E6[<rG+zFX@O/d1[0c","1T%M+GdxxieuZB*i%pHT","#N_v_'hkSgsw&$AS/X"]))) (nNP (n75 ["Xu:0F>52PV@lf|P.nyp","ZXr&1Ju%=FjezOK;ow+","TQxYIEqX.kTf3MM>%)A"]))))) (WD 49 (WD 62 (jI 2815248 (n75 ["(s&u)_iMu,%xd<@G",":}Kje6>tMX$GsLzu","~U5Br)uQANjz[.xG","yG#o:sYfzk(SHYY"])) (WD 69 (WD 63 (jI 2954768 (n75 ["o9wjQ'@6t5)W<@2~]","|L\\ua,I<?r~eNpB9,","oSFxCxZ}{N{y%[Qq1","@Bs,D42(C3L6^E976"])) (WD 68 (jI 2561296 (n75 ["$083=7XCZUo5:0n~Wm5,",",|\\@0`6}Y*rL@bSZ6irx","2*H*K#s8h2=IoZ{ChK/8"])) (WD 61 (jI 2540429 (n75 [">t@1gVFbVMf;7)kw","s9'l:6@LJvirv`Zv","IEvZ(|^D1J}rsq"])) (jI 2815249 (n75 ["/P:kXTp|vE6a{JY9K","D%QsQxl1?1>%9{|fE","='p0U:B&*z|bn=DHc","nPHe[Z.ewz1O5e?u"]))))) (jI 2815504 (n75 ["%&N16sF6dET3jW=#","[eVfLcWs:'Zo8p^t","O0asv{TA]1dj@_{y","'[%~GB5xLK~2{Ofw"])))) (WD 62 (nE5 (n75 [")OMRR#aoc08x>j79","E{8<>X1o?(Oprlgo","=^UT=UKdotS|^f?f","w}8v@UJ_dbLo#"])) (WD 86 (WD 87 (WD 61 (nB8 0x143e359fd731791d6138) (jI 2815505 (n75 ["*~Lo{YWB?r&|$X}s^","jTy2~KJfPVJE8gI_'","sU~O11|tn**#Qdems","e/?0Ax]$q7z=ajw:R"]))) (jI 2549265 (n75 ["&0\\r6OcJ(<KB=JO=","m`aYDl)7+&f$kjI:","AdzMVpSw;36kb3<Z","A9=6Od^7V02+37wY"]))) (nEC (n75 ["mZR_o+JhwVs)Cvt#+?j3","Z?m0,5`ma|N`&i{IFacn","Ti4J)zIK]iZ~d`N~K:m."]))))))))) (WD 37 (WD 65 (WD 39 (nNB (n75 [")'o;rLs[kgP5UK51V+","\\/5Cj0&x>Ue0p#Qm5S","k1O9WB5fsdUSPyO9."])) (WD 46 (WD 88 (nDX 0x4c00a05008e4096bffab64a15011bf) (WD 62 (jI 2418193 (n75 ["F[YQMoGgSY7T=MrE","1aRO8R&%$T48wSGA","s$Zt;QZ~A_3*}|2:","L[*iXpEi(.J7){"])) (WD 89 (nDX 0x4e40a011c812d77f57c143e15011bf) (WD 42 (WD 44 (WD 90 (jI 263054 0xc170f01a7f800d7008782681011f) (WD 61 (nN7 0x26901483046bff60c7e780ef8f054f) (jI 2417425 (n75 ["'*#NU.Jl[g>RnZD?","co+=EBtV8&uw<U(V","dhl0k=#Je4mprF/&",".@RU{_OJ>^|m:D"])))) (WD 43 (WD 61 (nCu 0x85080d200d801a8fad87c09022204bf) (nE5 (n75 ["I)_XgZv@1*.28^iYus/Z","XCm]txwM,+)MX&I@fWne","Oh.|=4@^7ZhBp6EEcBqe"]))) (jI 2151187 (n75 ["<M)T'1y$1+x;&F?<","$CUJ,s3/]&`}kyiJ","&~~M21z<c~0?(~}D","2JW;<OPE:~FU@"])))) (WD 63 (nNq (n75 ["*$\\fzlLVUk7NAit1","'GM'LQ(rE|?Be.}S","ODf&|$~zJ9IRH{?+","ybrV`kf`}im2'"])) (WD 61 (jI 2544525 (n75 ["$sb@|Nh;nUQE>+}P","fD}X7SQK/T?MFA7m","N'%z)9p((*L/wG"])) (nE6 (n75 ["$55kQa/rx$@VL..99%","ba2iUs:y_&7lt+KT\\l","/61*+(4Y;7~'n4S(\\k"])))))))) (WD 28 (nE6 (n75 ["'o~#@KO=s|:2BKz&A_","Bz:`O2L[KidYsjPK:0","wo9:GC|j>LjK{/rU"])) (jI 2684175 (n75 ["+8Xcs0k1e)sE?d8tDI\\}",",)xgpRDmVPkrs<Z|J1p?","j}ByEN6[b]m:bP7MrO9"]))))) (nNB (n75 ["$Q8]n%TvfUXlXnMzy{H","x)qM$E&DDghuqUBTgP3","ugsP@F@J;(.;<SwKp"]))) (jI 2413838 (n75 ["'u.dVao?cIR3mjb:s","h38#B%*W|2$V62p.n","on3Ivxcw$wdil|)r"]))))) (WD 35 (WD 42 (WD 45 (WD 21 JI (WD 21 JJ (WD 21 (jI 263687 0x32d84eec7f29aa) (WD 21 (WD 28 (nNC (n75 ["aM.QI5(D*rLeFt=t","se`R(&7'NeyU.%K/","3nw:r#|}V}^cEf"])) (WD 49 (nNC (n75 ["aM.QI5(D*rLeFt=t","se`R(&7'NWZja:|e","W_31'`rrAsEjk#"])) (WD 41 (nNO (n75 ["%A}Y|K[Ahw0Pe({a","w?)^Rd:*&4>H/l0*","}Qe|27GMB,j6Xp#T","o]PG?>v}xARjzVc"])) (nJy (n75 ["/S45T#*Y#3e;}fipQ^a","H(s]iSA|,tROdtr1z@)","_Q,.CF'V*44nbn5K5"]))))) (WD 21 (jI 2557197 (n75 ["'MW@'JecB0H0rd}g","r^(mPXtU1:,MkfxQ","/|+?,v9~8oP:f(C."])) (WD 21 (WD 43 (nCq 0x49c33aff401b6d5) (WD 24 (WD 47 (nCV 0x48194fb3adff01d00a54) (nNC (n75 ["aM.QI5(D*rLeFt=t","stt(c$X2JZgI.G4B","'9T*]a1;L%@_?$"]))) (WD 46 (nFE 0x53d6fd41b0e0663b0) (WD 49 (WD 47 (jI 3097869 (n75 ["%SYN0nT;R8r|?Hj,jWm","0,Z&)>s2TL_R?H81L$c","A$3lxqAov+I+Toi;/M"])) (nF7 (n75 ["$Cv8o<'+br[9$zj2",")K+>&n)W[G'lEfM&","y*[vfFJ_8s)s9OR"]))) (jI 2233614 (n75 ["fNQWR}_j`@Oc;ZZ6_","'#Alj~FPof.7Vl3O*","5.r~$6m(wS]C>o[i"])))))) (WD 21 (nBZ 0x4832b6828baffe054a62a) (WD 21 (WD 48 (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (jI 2499853 (n75 ["7jiz+:jaG7VH^]4bJ","gV9,45`sVFeJ:^qku","z2@p=8<kFPLSq@U(6"]))) (WD 28 (WD 39 (nF7 (n75 ["$Cv8o<'+br[9$zj2",")K+>&n)\\Y^_,lo3r","\\J1vC_F0qcGf.3R"])) (WD 47 (nBw 0x1d5f8335) (nRU (n75 ["Bf(BOin2M.nR(jP}","u@>?q:6nW]$dI;C~","sEddEEskkV@%ad"])))) (WD 49 (WD 39 (nF7 (n75 ["$Cv8o<'+br[9$zj2",")K+>&n)W[G'l5z,G","n&bczU^2SF&rRZc"])) (WD 47 (nBw 0x1d5f8335) (nRU (n75 ["Bf(BOin2M.nR(jP}","u@>?q:5X=fkj$LWv","Y:_yS2\\kifVX_b"])))) (WD 41 (nNO (n75 ["%A}Y|K[Ahw0Pe({a","w?)^Rd:*&4>H/l0*","}Qe|4U]+_DdsstAI","'v^ML2qPf##2)Su"])) (nMv (n75 [":YP]+~/&z1}@Z'W+Ean","J5|t+elg4fB~jpJm2I)","GDpTCy:VPJVeL,>Ye"])))))) (WD 21 (nG 0x82a854) (WD 21 JQ (WD 21 (WD 24 (WD 47 (nKq 0x120cafb3adfe094a52a) (nNC (n75 ["aM.QI5(D*rLeFt=t","stt(c$X2JZgI.G4B","'9T*]a1;L%@_?$"]))) (WD 48 (WD 49 (jI 2819597 (n75 ["Fl>$;H3vB$C]OnW<YP","`u~u*t?j>lFPLf%1Yg","uI'jm,x<=A%QZe(s"])) (jI 2549005 (n75 ["&ML(WF1$xE\\P~G^lz","of}klZAoI6<hzw@1/","uC.K{}pXp0820?D"]))) (WD 49 (WD 47 (nKq 0x120cafb3adfe094a52a) (nF7 (n75 ["$Cv8o<'+br[9$zj2",")K+>&n)W[G'lEfM&","y*[vfFJ_8s)s9OR"]))) (WD 41 (nNO (n75 ["%A}Y|K[Ahw0Pe({a","w?)^Rd:*&4>H/l0*","}Qe|4U]+_DdsstAI","'v^ML2qPgc3_w:/"])) (nMv (n75 [":YP]+~/&z1}@Z'W+Ean","J5|t+elg4fB~jpJm2I)","GDpTCy:VPJVeL,>Ye"])))))) (WD 21 JS (WD 21 (WD 47 JZ (WD 28 (nF7 (n75 ["$Cv8o<'+br[9$zj2",")K+>&n)aYtPo.\\38","D&[[#e>0]x0IUqv"])) (WD 49 (nF7 (n75 ["$Cv8o<'+br[9$zj2",")K+>&n)W[G'lEfM&","y*[vfFJ_8s,mHCX"])) (WD 41 (nNO (n75 ["%A}Y|K[Ahw0Pe({a","w?)^Rd:*&4>H/l0*","}Qe|27GMB,j6Xp#T","o]PG?>v}xARjzVc"])) (nJy (n75 ["/S45T#*Y#3e;}fipQ^a","H(s]iSA|,tROdtr1z@)","_Q,.CF'V*44nbn5K5"])))))) (WD 21 JT (WD 56 (WD 47 JZ (WD 24 (nJ6 (n75 [")B>}fnV6Cjykmkc~W.n","DuL)K(`fk]#I\\ug=Fs^",",Ke)tWq547zkw;enH"])) (jI 2557072 (n75 ["+v[{0t3g5wXx'XY6S|b","Gb\\;V*#+#Vm#Lvvx'[F","?7uV'=9pyy=FAlY`7w"])))) (WD 57 (WD 47 JZ (WD 24 (nNC (n75 ["aM.QI5(D*rLeFt=t","stt(c$X2JZgI.G4B","'9T*]a1;L%@_?$"])) (WD 91 (WD 29 (nF7 (n75 ["$Cv8o<'+br[9$zj2",")K+>&n)aYtPo.\\38","D&[[#e=`(XCi0.l"])) (WD 49 (nF6 (n75 ["$BCM%*~_>OMLVo)","dd2:g;&[n##?Gru",":.b(n8hZ%l%nn4l"])) (WD 41 (jI 263695 0x28191d0904090c156b7f810ffd303476130) (jI 2233742 (n75 ["$KVnE04tI|I`~d`<A","17,tJmCYVc6^Oep=/","M'khLQ~9<;@}^?g"]))))) (WD 28 (nF7 (n75 ["$Cv8o<'+br[9$zj2",")K+>&n)aYtPo.\\38","D&[[#e>0]x,OF}p"])) (WD 92 (WD 49 (nF6 (n75 [")G$l#o$AMK\\z5N@k","BpQ07.<(^`e8eeY8","T_rQeT:$nJ>1[<"])) (WD 41 (jI 2552853 (n75 ["RFzmjI/v67k^+>DJT4q@","9]?V/,`}A2dn(+$qeaQc",")Rzdj/jx`${?_lpw'(^G","UEvD&9N.](GVYIzPW/"])) (jI 2282640 (n75 [").LYMstLQV58,@|.+b",";?_vhi^lQ&2I#D1Wt<","Ts)=u%x:\\}HM)&,#*P"])))) (WD 41 (jI 2499855 (n75 ["'fvcM4zy.6L>`<=48o:R","=;`Au$),VH00?HkL^LGQ","?^doMNU{``^pe?G2dxf"])) (jI 2622483 (n75 [".+]m&A=ozxPU3cm}*4%","=DAS^h3fWEhkm~4sL&A","H6Ee6xKz?7Ta><Te169","_+$PUTMU:wvty=[6"])))))))) (WD 28 (WD 43 (jI 2557199 (n75 ["1('_'y%FvsB$c.>#kVH","AWYc,plnT}\\wx=j:')q","Ck$PiK)atoZH7yayK"])) (WD 39 (jI 2413839 (n75 ["&aeg5FF);TpbEtL`bQ","<Sx;<(TX\\b(}~*.2Pu","OwK<ym(&rV^G}*|WA>"])) (WD 47 (nCV 0x48194fb3adff01d00a54) (nRU (n75 ["Bf(BOin2M.nR(jP}","u@>?q:6nW]$dI;C~","sEddEEskkV@%ad"]))))) (WD 49 (WD 39 (nNB (n75 ["MpN^;oS7wdO.9h$+vG",")<oC~^o*pjB.56)}<J","91uzdKgZXFbeGP53j"])) (WD 47 (nKq 0x120cafb3adfe0946d38) (nRU (n75 ["Bf(BOin2M.nR(jP}","u@>?q:5X=fkj$LWv","Y:_yS2\\kifVX_b"])))) (WD 40 (WD 71 (WD 41 (jI 263694 0x52363c140812182ce0ff338781d738) (nJy (n75 ["/S45T#*Y#3e;}fipQ^a","H(s]iSA|,tROdtr1z@)","_Q,.CF'V*44nbn5K5"]))) (WD 41 (jI 2499855 (n75 ["'fvcM4zy.6L>`<=48o:R","=;`Au$),VH00?HkL^LGQ","?^doMNU{``^pe?G2dxf"])) (jI 2831379 (n75 ["%\\X&>R#A61a?R`rEN}bQ","$a|Q(]7PslV2*IvS]Onb","vuEvQVtBD;qD4oVATH3D","C*uWSk89{?VvqC{6IR"])))) (jI 2499855 (n75 ["'fvcM3L.w+Yl8:#e:s>{","^[1lPk1f;nU^uFH|l&%n","gr$f)T.De7OVGF{Mcrx"]))))))))))))))))))))) (WD 38 (jI 2229264 (n75 ["$/Ls3pya|hdt7p.R;8","']5[e},As'I?_[$+>Y",".Bky)eZp4AT#+bCt>2"])) (WD 39 (nE4 (n75 ["r=X\\pBZD<Q{%8:UbY","\\<OwvVj/'%UyN%W:U","+F\\Ub&H#|?QRy?fk"])) (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (nF8 (n75 ["JYEN[qv{\\Mtw/b0L<75","tYl5o,;z6ucCo}(wK$_","z)]~|b#gA>D(]34~C9+"])))))) (WD 37 (WD 51 (nMv (n75 ["<LZZ+8~cP$$\\MOoLf:p","M])>yFt^+X~{x7gq8sX","#8xlj:QuZQ:]b~wf8"])) (WD 41 JX (jI 2368526 (n75 ["vg2=,>Fu_i&_4f(Eg:","pE%^2)\\(|L_j#M9`o)","9F*z+Kw=xaykwtru"])))) (jI 2368781 (n75 ["?_D_UCGC=oan?Bf'L","R/{I:aIQy>5@))IUK","A[CP?D%,x6N}1^r"])))) (WD 42 (WD 45 (WD 39 (jI 2368782 (n75 [")i^:_x?y.X.Ej#>mBM","p?#5Kg^vfN(e~eU4ME","Zj@%/.#u/_n_(QJ?p"])) (WD 60 (nIM 0x2418a5501b393ff08d06ac6) (WD 28 (WD 46 (WD 61 (WD 62 (jI 524936 0x77330c501ba1324e09f) (WD 63 (nIM 0x244480d9c6ff802a9d06ac6) (jI 3097613 (n75 ["(,6KZW'YDsYjEKzD51/","xZrb~>MeL\\LCo3_7wFb","}}Pfg`;G4dM11fQ9k+"])))) (jI 3093774 (n75 ["SK{TZS3l~Ti)kDN)","KfD.6qHK%hL:%w`8","Azfjcxyp5csRYpGd","MtGcwsxKo?AC`"]))) (jI 2831629 (n75 ["+mdG2wnw~CmX4Hvd<i","Kj`DAoi7~04axt;;{f","&e=]0@O7uls,EfeZ"]))) (jI 2958605 (n75 ["&>6@.aV<=n7k@e9Lnz=","UrKPBUy[q)_3k)xX]Dz","}Dqzs3]k'm$0w_B,N"]))))) (nE4 (n75 ["r=X\\wdn%O#n3U\\Z11","<B$WqG+r;`'pG'z%t","%d_Snp6FGr*v}Do8"]))) (jI 2368782 (n75 [")i^:_x?y.X.Ej#>mBM","p?#5Kg^veji0#(CL_X",",nR*e:T=Fq3r$[r|S"]))))))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,⟨q6,q9⟩⟩,⟨q10,⟨q11,q12⟩⟩⟩⟩,⟨⟨⟨q13,⟨q15,q16⟩⟩,⟨q17,⟨q18,q19⟩⟩⟩,⟨⟨q20,⟨q22,q23⟩⟩,⟨q24,⟨q25,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q28⟩,⟨q29,⟨q30,q31⟩⟩⟩,⟨⟨q32,⟨q33,q34⟩⟩,⟨q35,⟨q36,q37⟩⟩⟩⟩,⟨⟨⟨q38,⟨bj,aT⟩⟩,⟨aQ,⟨aU,bt⟩⟩⟩,⟨⟨aL,⟨aH,aK⟩⟩,⟨bo,⟨am,aw⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bG,uiW⟩,⟨ukR,⟨uey,aI⟩⟩⟩,⟨⟨ba,⟨bF,aJ⟩⟩,⟨bf,⟨a_,uig⟩⟩⟩⟩,⟨⟨⟨bm,⟨aY,aO⟩⟩,⟨ao,⟨aG,bA⟩⟩⟩,⟨⟨aW,⟨aN,uj4⟩⟩,⟨uju,⟨aC,aq⟩⟩⟩⟩⟩,⟨⟨⟨⟨bl,⟨aD,b9⟩⟩,⟨aM,⟨aR,aV⟩⟩⟩,⟨⟨aB,⟨bB,aF⟩⟩,⟨bE,⟨aP,bx⟩⟩⟩⟩,⟨⟨⟨be,⟨bu,aZ⟩⟩,⟨b7,⟨aS,aA⟩⟩⟩,⟨⟨bq,⟨bC,bD⟩⟩,⟨ap,⟨aX,av⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem KaZ {i b v k r e w g a z u n D m t xx0 yn H:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:g=8->r=6->w=10->k=5->i=0->a=0->e=0->3<=m)
 (floor:m-(m-w)%2<=H)
 (fee:0<u->r+i<2*g->min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a)<=H) :
 0<=159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-g%16)+3600*H:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine ai (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - ki;omega
  ·clear * - so;omega
  ·clear * - ml;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - gd;omega
  ·clear * - g0;omega
  ·clear * - wi;omega
  ·clear * - zero;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - zl;omega
  ·clear * -;omega
  ·clear * - floor;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
 ·refine aj (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - zn;omega
  ·clear * - ml;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - gd;omega
  ·clear * - ge gd;omega
  ·clear * - far;omega
  ·clear * - far;omega
  ·clear * - far;omega
  ·clear * -;omega
  ·clear * - floor;omega
  ·clear * - fee;by_contra! nope;have lim:=fee (by omega) (by omega);omega
  ·clear * - bd73;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
 ·refine ak (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - so;omega
  ·clear * - zn;omega
  ·clear * - ml;omega
  ·clear * - ord;omega
  ·clear * - gd;omega
  ·clear * - ge gd;omega
  ·clear * - zz;omega
  ·clear * - ve iv ii;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near iv ii;omega
  ·clear * -;omega
  ·clear * - floor;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
 ·refine al (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bi;omega
  ·clear * - bn;omega
  ·clear * - vn;omega
  ·clear * - iv;omega
  ·clear * - en;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - zn;omega
  ·clear * - ml;omega
  ·clear * - tl;omega
  ·clear * - yn₀;omega
  ·clear * - yn₁;omega
  ·clear * - rt;omega
  ·clear * - factor;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - gd;omega
  ·clear * - gd;omega
  ·clear * - special;by_contra! nope;have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega
  ·clear * - ge gd;omega
  ·clear * - zz;omega
  ·clear * - ve iv ii;omega
  ·clear * - high;omega
  ·clear * - high;omega
  ·clear * - high;omega
  ·clear * - high iv ii;omega
  ·clear * - high iv ii;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - floor;omega
  ·clear * - fee;by_contra! nope;have lim:=fee (by omega) (by omega);omega
  ·clear * - bd73;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNon73
