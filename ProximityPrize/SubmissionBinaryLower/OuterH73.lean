import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.ContactLog72
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
section ProofsOuterH73
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem K7p (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
 {kind:TerminalSiteKind} {m:ℤ} (atx:TerminalSiteAt D x kind)
 (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 0<n.secondNumerator->n.finalSource=0->n.leading=0 →
  2*n.terminalDenominator+n.finalSource<2*n.secondNumerator →
  n.determinantRoot<2*n.terminalDenominator+n.finalSource →
  (2*n.terminalDenominator+n.finalSource-n.determinantRoot)%2=1->2<=n.middle:=by
 intro n hg he ha hi hk hj
 have out:kind.isNode=0:=by
  by_contra h
  have h1:kind.isNode=1:=by cases kind <;> first|rfl|exact False.elim (h rfl)
  have no:n.finalSource=if 0<n.secondNumerator then 1 else 0:=pr.originY1 h1
  rw[if_pos hg] at no
  omega
 have t:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
 have d:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
 have non: -kind.lowAllowance<=n.firstCoefficient:=pr.uiX
 have cl:min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)<=n.crossPolynomial:=pr.cross_low
 have cu:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)<=n.firstNumerator+n.secondDenominator:=pr.cross_upper_first
 have fd:0<=n.firstDenominator:=pr.first_denominator_nonneg
 have cc:n.secondNumerator=0\/n.secondDenominator=0:=pr.coprime_second
 have wr:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=pr.wronskian
 have il:kind.lowAllowance=0:=by clear * - out;cases kind <;> simp_all [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode]
 have dq:n.wronskianOrder=2*n.terminalDenominator+n.finalSource:=by omega
 have om:=atx.site_values.1.trans out
 have mm:=K82 data input x om ha
 rw[←dq] at hk hj
 change ord x (ext A.terminalK)<ord x (ext (planeMap q)) at hk
 specialize mm hk hj
 change 2<=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOuterH73
section ProofsZhPaySb73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=nI 0xc12c1c832
private abbrev JB:=nAg 0x81b218287d874
private abbrev JC:=nN 0x7f6037
private abbrev JD:=nK 0x1c1ae0661290e086c
private abbrev JE:=nK 0x1854434216b835c20
private abbrev JF:=nK 0x1c1a43f70310e1c20
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem a7 {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q5:0<=e)
 (q6:0<=1-e)
 (q7:0<=r)
 (q8:0<=k+i)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q12:u<=z+k-r+w/\z+k-r+w<=u)
 (q13:0<=D+remU)
 (q15:0<=1-remU)
 (q16:0<=k-a-2*g+2*w\/0<=2*k-r+2*w)
 (q20:0<=1-remA)
 (q21:0<=remT)
 (q22:0<=1-remT)
 (q23:g<=0/\0<=g)
 (q24:0<=r+i-w)
 (q26:0<= -v\/0<=r-2)
 (q29:0<=D+k-r+w\/0<=D-k+r-w)
 (q37:0<=c)
 (q40:0<= -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c))
 (ak:0<=(0)-(e+u-z-remT)\/0<=(e+u-z-remT)-(4))
 (aj:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (ai:0<=(-2)-(a-remA)\/0<=(a-remA)-(0)):False:=by
 exact ugQ.sumFalse
  (jYI i b v k r e w g a z u n D remU remA remT height c)
  jNk
  (WD 23 (WD 20 (WD 24 (nN 0x3d9031) (WD 19 (WD 25 JA (jI 4461451 (n75 ["<<=lK'#dg>A=c9&p","jzGgFn|zTgW9bIj}",",rraW+U_7|>bZAwb","Sr4B7`h{LspWKMe"]))) (jI 4596751 (n75 ["(##d:<mdH,sfnux{|1E","c)|%YU03poYzE[5VRLV","4;svAh[s]*UA_u7%u.5","EasR/3lh,>PSqsy0ZZ_","IkW*T.Z%3ECf}en"])))) (WD 24 (nN 0x3d9031) (WD 19 (WD 13 (WD 25 JA (jI 4592780 (n75 ["$En=n?[1u5r^?(At4g","27ju{lE)i^:^+O6UG5","CmSsR]RpLvxcIcb6iK","`1Q;Jm[YG'Ynx>G<G"]))) (WD 25 JA (jI 4592780 (n75 ["$En=n?[2)a\\^/TlR[R","jfkWY?@GW*5/10QKX?","qQ^)q;idy+i\\q<wbf0",">Xv]i.?4f~m$$RdFs"])))) (jI 4596366 (n75 ["2_I.f\\N~Dm5r~lqJ7","l[g7j6fag1$J'6^/k","nc^lV6oZ*72s8].xU","f%i~B2))wBvtF8;x|","@DwsU{_`'0$9G~"]))))) (WD 19 (jI 4461200 (n75 ["2oUB}mYvOw,J5z0>kv","k[c7\\;$K``v;~0{<n$","/8^[}6[LdqTUYyJvgv","o?~|Rn@q;IST+QX~p1","^Fksh/~>Eps;(\\$_Lk"])) (jI 4461198 (n75 ["/:d4CID1&Eia7d/`%|G]","r^E>f\\:[g#N)&hJ$~m{R","I[dIj2B4rsZvz.NN@Q,U","h>bi`cj&bwV9T4G_l"]))))
  ⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q4,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q8,q9⟩⟩,⟨⟨q10,q12⟩,⟨q13,q15⟩⟩⟩⟩,⟨⟨⟨q16,⟨q20,q21⟩⟩,⟨q22,⟨q23,q24⟩⟩⟩,⟨⟨q26,⟨q29,q37⟩⟩,⟨⟨q40,ak⟩,⟨aj,ai⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem a8 {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q13:0<=D+remU)
 (q15:0<=1-remU)
 (q20:0<=1-remA)
 (q23:0<=g-16)
 (q26:0<=r-g)
 (q31:0<=2*r+i-w)
 (q37:0<=c)
 (q40:0<= -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c)):False:=by
 exact ugQ.sumFalse
  (jYI i b v k r e w g a z u n D remU remA remT height c)
  jNl
  (jI 4460942 (n75 ["Q}=E[u(B^M^<34W(^a$","ya+X=c/~y:6XD1F2Uf'",":kCv5d^usYU8R(y'x%o","~K,@`Jg@l>$|a>eH"]))
  ⟨⟨⟨q0,⟨q1,q4⟩⟩,⟨⟨q6,q9⟩,⟨q10,q13⟩⟩⟩,⟨⟨q15,⟨q20,q23⟩⟩,⟨⟨q26,q31⟩,⟨q37,q40⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem a9 {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q5:0<=e)
 (q6:0<=1-e)
 (q7:0<=r)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q11:0<=z)
 (q12:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=1-remA)
 (q21:0<=remT)
 (q22:0<=1-remT)
 (q24:z<=0/\0<=z)
 (q25:0<= -v\/0<=e-1)
 (q26:k<=r-w/\r-w<=k)
 (q27:0<=r+i+D-g)
 (q30:u<=0/\0<=u)
 (q31:0<= -v\/0<=r-2)
 (q37:0<=c)
 (q40:0<= -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c))
 (ai:0<=(0)-(e+u-z-remT)\/0<=(e+u-z-remT)-(4))
 (ao:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (am:0<=(-1)-(D+u-g)\/0<=(D+u-g)-(0))
 (aq:0<=(0)-(r-e)\/0<=(r-e)-(2))
 (ap:0<=(0)-(e)\/0<=(e)-(1))
 (aj:0<=(-1)-(k)\/0<=(k)-(0))
 (ak:0<=(-1)-(k-w)\/0<=(k-w)-(0))
 (al:0<=(0)-(i)\/0<=(i)-(1))
 (av:0<=(-2)-(a-remA)\/0<=(a-remA)-(0)):False:=by
 exact ugQ.sumFalse
  (jYI i b v k r e w g a z u n D remU remA remT height c)
  jNm
  (WD 23 (WD 16 (WD 24 (jI 1030 0x1921eef882ef) (WD 25 (WD 26 (WD 27 (WD 28 (jI 4723724 (n75 ["9ruo?{1~vF\\>cRTUIKp","_N0+q_/\\\\qgJpA7y?]o","(;KJOo'Twc,5mwXz:rz","rNM&38T;>Rfs<4j,"])) (jI 4592654 (n75 ["&a5\\@.$R[U}tg3Aio","8p$WHotYYL%_[h4Vt","Y?K=^76)ed%QT0Kwz","7QD%HS&m[UAr_,wko","c`B[GoeCoQif0=g/"]))) (WD 29 (WD 30 (jI 4723725 (n75 ["BNn:r%M}\\1=J/M8]_w43","CUA(<S]/$F,iF6DOuSry",">5Zf^d20kC=aE}YYI?Zo","O%ZRcIf4.OV[\\<}<Q?t{"])) (WD 28 (jI 4723470 (n75 ["u|wP`\\_IXFQe#h39V","UwqNkO3u<P>h3Yn+0","330}4rdJhn9oz{mq:",",/~3P&2bM)h(C#]\\'","@EXgP(>ORzT\\y4zI\\"])) (jI 4592653 (n75 ["$uZm{'D8)fu[(4MfN=$n","zu(9pgl|p5|2$Z[Y2uN1","pp0#eKJS)e7/v6aoIB.m","=/I/kY7D#?~Bk#0`7*"])))) (jI 4592655 (n75 ["]1,9+p*T9pnsDn^.mu\\","QJg7P;ZX:(v9`?*bn)c","3^ah+A|lJ^H,F\\#i~p|","P>~G|drqF&@=a?go|BE",":>Oo:dyiqf{?)S:g"])))) (jI 4596364 (n75 ["3NK;0n~Z+=<MLeM~3d","l<xe83Rpu_w`.'u]iO","jpb,/SlK^@F)N<0.%Z","z?~LQZRc$^:2/64il@"]))) (WD 31 (jI 2435 0xbd21f) (jI 4596876 (n75 ["ae_Hd[{C)%T'A%Ld6i","O}*ASCg`k,N?vwP3A|","L*fo_oEWQpkoE8fhx|","Jos_0mLTF]';E+]KzC"]))))) (WD 26 (WD 29 (WD 30 (jI 4723725 (n75 ["BNn:r%M}\\1=J/M8]_w43","CUA(<S]/$F,iF6DOuSry",">5Zf^d20kC=aE}YYI?Zo","O%ZRcIf4.OV[\\<}<Q?t{"])) (WD 28 (jI 4723468 (n75 ["9ruo?{NG/SOzweI)Ul8","M6~1S9aE2#JE{ku`0%P","|3K?x0XH}P1b23TG_(h","`FLTHu??%9OX}X9L"])) (jI 4592653 (n75 ["$uZm{'D8)fu[(4k%P9Yv","VymhGS<z'(]YY0WCC,/I","'Zh,Z9%<j(z,p<y7w^F`","cPnQM:<DbAjzJ^{zeZ"])))) (WD 20 (WD 24 (nN 0x3db031) (jI 4592652 (n75 ["*sHa=H(/FG.+^5zoI].","=dzpwJ|+BPYfmA'P`9l","8$FDM*\\.3uHAwR^1/xs","QDtKd}Q]y2hML[)Lt"]))) (nI 0xc0c828834))) (jI 4596749 (n75 ["$BEkGu=tv},E'Xc#*WmA","E@5Qn+H$9T~}6,vF^#;n",")&M_gI:(@%Y&KAgQ2J$l","^cK$z62*P%CCqqoht\\="])))) (nDo 0x18487bbf7))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q7⟩⟩⟩,⟨⟨⟨q9,q10⟩,⟨q11,q12⟩⟩,⟨⟨q20,q21⟩,⟨q22,q24⟩⟩⟩⟩,⟨⟨⟨⟨q25,q26⟩,⟨q27,q30⟩⟩,⟨⟨q31,q37⟩,⟨q40,ai⟩⟩⟩,⟨⟨⟨ao,am⟩,⟨aq,ap⟩⟩,⟨⟨aj,ak⟩,⟨al,av⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem ab {i b v k r e w g a z u n D remU remA remT height c:ℤ}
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
 (q12:u<=z+k-r+w/\z+k-r+w<=u)
 (q13:0<=D+remU)
 (q14:0<=remU)
 (q15:0<=1-remU)
 (q19:0<=remA)
 (q20:0<=1-remA)
 (q21:0<=remT)
 (q22:0<=1-remT)
 (q23:0<=g-16)
 (q24:z<=0/\0<=z)
 (q25:0<= -v\/0<=e-1)
 (q26:w<=2*g+a-r/\2*g+a-r<=w)
 (q27:0<=2*r+i-4*v-w)
 (q28:0<=4*g+4*r-2*e+5*i+2-5*w)
 (q29:0<= -v\/0<=a-1)
 (q30:0<= -v\/0<=1-a)
 (q31:0<=height-16)
 (q33:0<=height-g\/0<=g-2*height)
 (q35:0<=height-g\/0<=g-3*height\/0<=c-g)
 (q36:0<=c)
 (q37:0<=c-g+height)
 (q38:height<=16/\16<=height)
 (q39:0<= -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c))
 (aL:0<=(0)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(2))
 (aJ:0<=(-8)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(-4))
 (aM:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (aZ:0<=(0)-(b)\/0<=(b)-(1))
 (aD:0<=(0)-(remT)\/0<=(remT)-(1))
 (aw:0<=(-2)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(0))
 (aC:0<=(-1)-(D)\/0<=(D)-(0))
 (aY:0<=(0)-(i)\/0<=(i)-(1))
 (ai:0<=(-12)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(-8))
 (al:0<=(0)-(e)\/0<=(e)-(1))
 (bj:0<=(0)-(a-remA)\/0<=(a-remA)-(2))
 (uiW:0<=(0)-(a)\/0<=(a)-(1))
 (ukR:0<=(-4)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(0))
 (uey:0<=(-6)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(-4))
 (aA:0<=(-2)-(a-remA)\/0<=(a-remA)-(0))
 (aT:0<=(-4)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(-2))
 (bf:0<=(0)-(remU)\/0<=(remU)-(1))
 (aB:0<=(-8)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(-6))
 (aV:0<=(0)-(3*r-2*g)\/0<=(3*r-2*g)-(1))
 (aQ:0<=(-4)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(-2))
 (uig:0<=(-1)-(3*w-4*g)\/0<=(3*w-4*g)-(0))
 (aX:0<=(0)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(4))
 (aP:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (aH:0<=(0)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(2))
 (ba:0<=(-2)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(0))
 (aj:0<=(8)-(r-e)\/0<=(r-e)-(10))
 (av:0<=(-1)-(k-2*height)\/0<=(k-2*height)-(0))
 (b7:0<=(0)-(g-3*height)\/0<=(g-3*height)-(16))
 (aO:0<=(10)-(k-2*height)\/0<=(k-2*height)-(11))
 (aG:0<=(16)-(g-3*height)\/0<=(g-3*height)-(32))
 (uj4:0<=(4)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(8))
 (uju:0<=(-1)-(r-k)\/0<=(r-k)-(0))
 (ao:0<=(4)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(6))
 (ak:0<=(-2)-(r-k)\/0<=(r-k)-(-1))
 (aW:0<=(8)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(12))
 (ap:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (aR:0<=(20)-(e+u-z-remT)\/0<=(e+u-z-remT)-(24))
 (aS:0<=(2)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(4))
 (aF:0<=(0)-(3*k-2*g)\/0<=(3*k-2*g)-(1))
 (aK:0<=(2)-(a-remA)\/0<=(a-remA)-(4))
 (aN:0<=(0)-(remA)\/0<=(remA)-(1))
 (am:0<=(0)-(v)\/0<=(v)-(1))
 (b9:0<=(2)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(4))
 (aq:0<=(1)-(D+u-g)\/0<=(D+u-g)-(2))
 (be:0<=(16)-(e+u-z-remT)\/0<=(e+u-z-remT)-(20))
 (aI:0<=(-1)-(3*k-2*g)\/0<=(3*k-2*g)-(0))
 (a_:0<=(0)-(3*w-4*g)\/0<=(3*w-4*g)-(1))
 (aU:0<=(-3)-(k-g)\/0<=(k-g)-(-2)):False:=by
 exact ugQ.sumFalse
  (jYI i b v k r e w g a z u n D remU remA remT height c)
  jNn
  (WD 33 (WD 34 (WD 35 (WD 36 (WD 40 (nDP 0xf01d9f4011f) (jI 4736018 (n75 ["<z%DVpyysT9U8.0{%e1","Dg*X#jo%1ZBv`6WrOU+","b;Me{Z(?gD?UoT4yt|0","|i$$TM#<;^M|:%+}d.:","K;}CaJC(C`*OrAc~W8P","B:r9jj}%q{2ys{K}Z"]))) (WD 37 (nCW 0x22057d2a289428b44d2eefd146460217) (WD 41 (nAq 0x44e92b291114144d11a5d9f94a2c042f) (WD 38 (nCW 0x22ea500cf5112851689a5dcf868c8227) (WD 42 (nAq 0x44e92b29111454469763e8da190c042f) (WD 44 (jI 524937 0x42a02353bbc300c82a408f) (jI 4858642 (n75 ["5oM@%D4=%ZmiEL~@o;d2","gwZvO8)9*]O%?@U43'DU","B;H`H8)Zx%pzgM<,sMf?","3]9yFi76{Cn,qCeuDJbw","g+G<Js7%=%v$Xz?H/%mC","3O&5pDJk=/f}@KU"])))))))) (nDc 0x2217149460e1e2f9088a042f)) (WD 38 (WD 45 (WD 46 (WD 37 (WD 47 (nI 0xc1ec1085e) (nKn (n75 ["<c=;tgQ#GuPrxZU\\tY[5","8iTVoo/hXus<N^:aN.E;","Jz{:1aHXYlvBG#N_tZta","OTJl&/cX$v1k9=m]~Z+d","XsF~HnoNo|HtOYR'^Qdl","?<,$1@M@h*R,~S=6"]))) (WD 49 (nK 0x1862422217381984a) (WD 42 (nK 0x1c1a42221730a984a) (WD 50 (nK 0x1c0c42270690c984a) (nK 0x1c2243261530c485a))))) (WD 51 (WD 42 (nCv 0x341c0cbb1fa9c099f) (WD 48 (nKn (n75 ["$+qj..rZu<(QqW;@?7|{","ih<vZ.8^@Dc+P8G{El\\7","|$RV6gXIN1u[D,Jb8{*K","qr7ugdf>sM=$fz'A9zzO","SlM4/T'meuW>5(9Iq;y@","L];k%XIm2V|~aU%"])) (nBL 0x21810cd854))) (WD 40 (nBI 0x20d517152048616c49d4f8cc1a04cf) (WD 53 (WD 47 (jI 4858768 (n75 ["'`=zq&E'0gP_AQ+I*","@E/+Jc0)Gg+Oj)K'w","_ySRIFPi1~~.Si7gQ","Z}`*Uybc`nvnNzz@%","7fzWB.vx:l=driDdp","z\\%.,Yudnn?)~F&p"])) (jI 4859023 (n75 ["7;['jOz}W7@0|`qdWyI","_%{koNGbA[=8EVeA&Ub","%OrvB}cxqgq#?Rj@,Dr","c$hDJpPfQkgT*#P`&MI","XbVh4q0.}R/t%?Jo7a?"]))) (WD 44 (nAg 0xc2c219b85486a) (nSd (n75 [")@30YN|qtro6}]0*{]e","GNoR1(f.9isOrj;Gznk","3KO/YY=Y{PR/>8m.,AY","M#$)ZO=w/3}vBv:R77W","?foXHMAT,|U*iHq6j3^","'#pNG+$ta:mE%xpuW"]))))))) (WD 52 (WD 48 (WD 49 (nCW 0x22e808fa88942eb44d251cdf2b460307) (WD 46 (nCW 0x22e8067a9511285d689a4a3a3f0c82e7) (WD 55 (nBW 0x142242830e73bf8a1c0c1f) (nDf 0x85221ac6074e5fc5808402ef)))) (WD 55 (WD 54 (WD 37 (nEM 0xc2561bb84fc104367055099c2b) (nK 0x1c0c42d706b094868)) (nK 0x1c0ce1021b3834868)) (WD 40 (nOV 0x452c50455c4395e202789128137) (WD 42 (nK 0x1c1a42d21a30a9c20) (WD 44 (nED 0x232ac74bd8408167) (WD 54 (WD 39 (WD 46 (nAq 0x44eb2929905d344691474fe468dc04cf) (WD 37 (nP 0x309485c436613b0a9c16) (nK 0x1c0c42d612b834868))) (WD 36 (jI 5002254 (n75 [")+M_$>{}?xT#W4IMVL%","d7WkvVe5SQ=g(6q1D;l","J8id'&ZgUkx^p:=Yzw\\","Y.\\UsA%lyJ9^,x85~v:","F;~JBP6^p)h#G,/(\\"])) (WD 37 (jI 668940 0x44751a320511a21a5ccfca68ae03414091f) (nK 0x1c1ae06216b094868)))) (nK 0x1c0c43621a3841c1a))))))) (WD 48 (WD 54 (WD 37 (jI 398602 0x125387032e67e0c3955095f) (WD 55 (nHt 0x2392c92743f096060f) (nDf 0x85221c46074e5fc6441e025f))) (WD 56 (WD 36 (WD 58 (jI 4989967 (n75 [".2T,kde'%/fL\\Xb[+x0V","FVG1..ao&8E'$'2>0m5e","NUK7030,9G}pwfPc=X*|","=i|I9Fs~S:)I3H_{P,Yu","ORb._8*)6;EqAEDP;|n"])) (WD 27 JB (jI 4990224 (n75 ["Wf'_}A_Qwp:;|ZfuOR","7KG?U^MrOMBmK%>jh$","z<,aZ8I`N[,oys\\,|i","bJ`<g]W{[^+W#\\7Fzi","j,/z&Q{@kyYU?,@.(F","xkF=>oA3^_HNC&i3"])))) (WD 49 (nK 0x186243621c3819c20) (WD 58 (jI 398088 0xd013e35619723d43a7) (WD 27 JB (WD 28 JC (WD 28 (WD 59 (nOV 0x4514b1acc1d38fe414013e80e7) (WD 57 (WD 60 (nKY 0x10d3111110eb93f90a18890c1f) (WD 61 (nOV 0x8a29635983a717c0a8a0187) (WD 62 (nKY 0x10d3111110eb8ff90a38890c1f) (nOK (n75 [",tu,eja#b[bdSNtsalZ","]'$cx8UImxoypJp0NJ@","SNFXdKI<<5sZq'OvFl8","75U;Btri1^b|Mi..1S%","E$L^R`Q,;N9DNEQ58"]))))) (WD 63 (WD 37 (jI 398602 0x1a0e065c3fc58f50955095f) JD) (nK 0x1c1ae0670810e087e)))) (nCx (n75 ["L^`wJKFQx]P4,%o.RHc#","o:NocA[/h&DIm}%.eZN*","Wr8c3B*4#.R'nWmG6\\i,","UT=qCMD6OJ6_uGOOf^`=","Y7PO?Cj=/xVaRAOUedu"])))))))) (WD 63 (WD 36 (jI 4990224 (n75 ["Wf/TZ7f>}4]XoJJzv>","6mmis&_S^ZIvJ)?~cR","[X[YNvHJ%/K@g9%S(y","3}Mvz9ltwUm(]>pNSa","\\lq_nG=w>0[G;_vF1<",".V?y*O>@tl\\|[f*R"])) (WD 64 (WD 58 (jI 263177 0x8e246c9271ff093074f) (WD 27 JB (WD 28 JC (WD 28 (jI 4728080 (n75 ["&DB3)j:L}iIxHGq6A","a3@3/lb]$MBx$f\\>:","bZs#<*)Z|K..VzS3A","sI+_WNA`LgCy/p$Zb","N0@c]x_dd+<1vz2oE","f}QbunVbZDOaSJFNe"])) (nGS (n75 ["?W|SnPD5d:?Z#90\\\\$","w~D:]6%vX|sGaQ+Ssr","S#Q%MKEvc5lzVibArR","@1#N/yM/oB3.u*YAxD",",Ys.vTeyJL@YSL17Y4","0,`e{|GL'Slp7\\4#I7"])))))) (nDf 0x851a0c358c0e9c2f8e1d030f))) (WD 65 (WD 66 (WD 67 (WD 37 (nEM 0xc25218384fc154436213821c2b) (nK 0x1c1ac25220b81887e)) (nK 0x1c1ae10221b818882)) (nDf 0x850a2c388c0e9c0f8439030f)) (jI 4727824 (n75 [",Ne$2vB7&z1xbf>Oc","(XL;Ke_~9+q$mt9%B","1j/RCr{,g6TWodK6p","(js&x:8:e$Xfc<miu","AGEW.\\=6/Tikl7jTj","e{F@Nbba4#4]Q6Y^"])))))) (WD 57 (WD 40 (WD 54 (WD 55 (WD 42 (nBs 0xa14184c30bb854b042c2b) (WD 37 (nEM 0xc2521310d9c15c37704384fc2b) (WD 49 (nK 0x1c0cc2561890b4872) (nK 0x1c2243661510d1862)))) (jI 533131 0x400dc6505d721cae30017c5409b)) (WD 64 (jI 263177 0x4764924738bfb404be04cf) (jI 656521 0x8dc4e571d0e2fba49ae11826f))) (WD 55 (WD 54 (WD 42 (nBW 0x10e6448939df83b31c099f) (nKn (n75 ["<c=;tgQ#GuPrxZU\\tY[4","2kOVeQT<E^pGwT=#Dx~]","gOsz:+3G})<~YRE;Ii\\p","T#|tfI5$}C>k<3|oF&97","}Y+}]55~u/V]QD(#m^xe","8(.]H{gG`$nVN'^U"]))) (WD 44 (jI 4858770 (n75 ["ivXAMw_+<4CFyKm/~m0","QEV[Nnha,%FyIb\\0(Ni","=*{Q2e*_>d;2+}`mpC]","3yrTUh_c8,lUa;IT0+V","%G&Z(JYce\\>g{M3:%$T","\\/2V,8a&EtqmuXbd?9"])) (nBW 0x10e64491399f83ab2c099f))) (WD 43 (WD 42 (nDf 0x850a2c581d397f24144d026f) (WD 54 (WD 44 (nA1 0x46d18e9790c718157) (WD 36 (jI 4858768 (n75 ["'`8{DR7NPQM4yfGm,","7[Spb~'krZ2T.X6E0","1PRVGK3huo27|\\yxd","NcZV/LI&QeP``JlY$","b=S~z{p?rj(zU`M3#","7DZ11BXl'u/jK}8c"])) (WD 37 (jI 668940 0x44751a320511a21a5ccfca68ae03414091f) (nA1 0x46748e97b0835812f)))) (nA1 0x4650a474bc0a4815f))) (nBn 0xa3a3f0e063affc4a099f)))) (WD 54 (WD 42 (nCv 0x341c0cbb1fa9c099f) (WD 64 (nEM 0x42670af84486ce08620382bc27) (WD 43 (WD 68 (WD 55 (nIN 0x2123238cfccc42169710a9f) (jI 263050 0x8ce518e870d8908157)) (jI 533384 0x13431ace0f8e38012e8137)) (nKn (n75 ["<c=;tgQ#GuPrxZU\\tY[5","8iTVoo2TB9jy}>#?B^?=","[Lmkle+XVPt\\o~pT0e;L","o9&J0F\\}xbOed;~5Hsh\\","E2JPIEWQc/>eDPQ)l>hq","MfJCRJc6c_IEjY,|"]))))) (WD 42 (nCv 0x341c0cbb1fa9c099f) (WD 56 (WD 64 (WD 24 (WD 63 (WD 49 (nKj (n75 [",);s#`2VOxv_<:Q8*AA","M1=VFw's;d?9_;K@_0K","q7+=S&[&P4_*9V7FWc=","ilBRe@~iwMBsv$7ON.w","XPD.{?s4PA6W/<[[B;?","83akD|l^Oz~;\\D"])) (WD 37 (nCQ 0x5078684a5) (nK 0x1c0ce0d21b3094870))) (nK 0x1c0ce1070690fc870)) (nFA 0x41c642444e2ff8f231bb0)) (WD 43 (WD 44 (nKA 0x218a58e4fd228702cf) (WD 40 (nBs 0x6130c2ea142c2ba163c0c) (WD 55 (WD 49 (jI 4858897 (n75 ["0u<Zd{oNqsmG9Y,.+d","F;~9Z]g^DT^TjxP(o/","U=K~Tsf3O1mz^y#7Wm","qr\\{>c::>mfkskT+5W","W3SEgCyf_H(B<}XUJo","}W69L@B<T1OYJzw?|S"])) (nNa 0x218e48e4fcc3c024102af)) (nA1 0x4650a474bc0a4815f)))) (nBn 0xa3a3f0e063affc4a099f))) (WD 24 (WD 43 (WD 44 (nKm (n75 ["1;:_C8+^DULNAnqT27_y","984BxvFCb=ga3~^&riE=","A63#/\\_XijB=By:&tu[|","fpbnIz%kh;h]\\hJ90B?4","&Nkao?$xxE;a2Qd.=UW?"])) (WD 40 (nBs 0xa14184cf032858b0acc2e) (nKm (n75 ["1;:_C8+^DULNAnqT27_y","984BxvFCb=ga4#X1$`2/","dQb<Rr3cB@]r9FYYSj;S","@'a}FHSeP*N(R$A|H>fj","#gD*NY@e.yESS8oTKoIf"])))) (jI 4998160 (n75 ["/:~e$jWlJPuCBr4<+:","+6`1DVV|U_Cby`aE.~","1n8pO3Db7<W$=m5.|]","L~jJcKvtEnh}tVJ>u6","Pkv%LjNruhh_2w$D\\[","l$ZTIgfG'kYZPg~\\"]))) (WD 43 (WD 40 (nEH 0x28f6777fc0d3730) (jI 4859024 (n75 ["$^2[ujA/9b6GC?Y>I","t|7Nd5W$hOL#L6tke","uUM%|2uic:8eWH.5'","K\\ZU[>A~iGU1&C:H'",",>O%n2CYdtW(Z)Z2V","r*n3qXJ|)UYs_j_'t"]))) (jI 4998160 (n75 ["/:~e$jWlJPuCBr4<+:","+6`1DVV|U_Cby`aE.~","1n8pO3Db7<W$=m5.|]","L~jJcKvtEnh}tVJ>u6","Pkv%LjNruhh_2w$D\\[","l$ZTIgfG'kYZPg~\\"]))))))))))) (WD 35 (WD 45 (WD 42 (WD 52 (WD 40 (nDP 0xf01d9f4011f) (WD 36 (WD 47 (jI 4727695 (n75 ["[G)_iJ4Nl{232S>Iz>(","Ifwce1;,R=FbK7kcm/#","LbBM7M}u1Z'_1TQr0mz","/0MHsQ`g,lut<KL}N1%","ql`q)Hkh(>R}:uj%"])) (WD 44 (nOK (n75 [",fy@:m/d{|rQ:62&/m`","`bf|_+l$y&Bln#K_=L&","dG*,d9T2t&nE_V(fg9}","j1y;/$T`G%,1ApIcyCu","$;Z(/zKwTCx7oomCY"])) (jI 4998161 (n75 ["$w?C^D8Oh;qSpsrbTgs","c{G>>b~jTJYMy6uvw.)","Vx[ma4NtLT%cBRCyIx^","S]ROA}Ycst2X7km7I',","&sb@(U4Bz_RGL>D8X2f","q]lld}+<'`%FXcB?ND"])))) (WD 37 (nCW 0x1102be95144a544d2eaf954404fa2960217) (WD 55 (nIN 0x2120a1d6e6ff128da2c08df) (jI 664715 0x48850910a4e5fa388a408201021f))))) (WD 55 (nIN 0x212322a2e6ff1986a2c08df) (jI 4859025 (n75 ["0c89.MhKAay6oXRZ4[","K5L.:y0o$..g)ZPRZS","7'1MyLhZLE}g2O(=d\\","ZT4`B8`4a3#tN>hneF","*\\fF\\Xe@@kUW32o_TN","TSm2+P:uY6puYVotVc"])))) (WD 43 (WD 36 (WD 44 (nKo 0x10552d53bbe0c344404117) (WD 37 (nKi (n75 ["H=u#:Ii%~aR*S\\@0)3<","ZW:/E%=]t4Aa4HVCjQ(","y`v.U6cS}C6Zn?>C~>m","oi$;qDK7Ynq:tg;>r56","l~Wu1ck24HV6pMXJD_x","~>T0@/JpWqP'1K"])) (jI 525194 0x82ae229def021a052404117))) (WD 44 (nKo 0x10552d53bbe0c344404117) (WD 37 (nCW 0x1174047d6428b44d2eaf914406fa2960217) (jI 525194 0x82ae229def021a052404117)))) (jI 4858642 (n75 ["5oM@%D4=%ZmiEL~@o;d2","gwZvO8)9*]O%?@U43'DU","OCWnci[gHHa8`4hG7%PX","2XWg)#][L5<2qR4,mkB'","2IYe@:mVNQH6#ZbtSnf>","XLoY03)\\)du~;#o"])))) (WD 43 (WD 44 (nKo 0x10552d59075f888a88811f) (WD 57 (WD 40 (nDP 0xf01d9f4011f) (WD 49 (jI 4859026 (n75 ["$*@~;':H%3I>`wVu.aeT","YT6H:8mx[Q/egYF{UV>g","KBEE|.gOdO9yiP`XAa;/","rq_#Kwlt<BV[CN:FI}8b","v_inD,EyTJg)<h2Me%14","w7NF]M8.IB`P82."])) (WD 52 (WD 42 JE (jI 525194 0x82a944453b9c4c08688811f)) (WD 36 (jI 4727696 (n75 ["$49\\8]V\\]#3J+blLtCG5","3'<#&:u,Lr3gXtF\\h_I2","?[GG:#~|2)pz9CD3r{IS","qpE&v;:Q4P>mo&$aKaH^","K.mQqu<Vg|o4&pkq7yC"])) (WD 55 (nBn 0xc1110939ff81ca98808df) (nCs 0x94cc482431cbf104a9c0127)))))) (WD 54 (WD 40 (nDP 0xf01d9f4011f) (WD 51 (WD 56 (WD 36 (jI 4866960 (n75 ["=^,>~d:4zQjXN5S=b","P=&.mT{'nU$v)k464","fF,CKHb3h8;6w_7I3","FIgNz}f(\\V%?hY;`1","CliL3Ca]cgrol:kId","NxZ}tRs.;@?p$+ge"])) (WD 55 (WD 69 (nKB 0x8da624e2bf640c716060b1f) (WD 27 (nAs 0x203621b243e6229c27) (WD 28 JC (WD 28 (jI 4728078 (n75 ["(+8>63T&PmWps1y]~0","+p:7PlEtgv6q[<~/ix","/`>PHy:;dq3f[mgv<~","_NL&[/ctVVLATA^O/n","\\Uh]y*KLCw%k<M++}"])) (jI 5133583 (n75 ["E(PuYitK&p}>2zt;^","3N/m@1SJb>nG2|xVz","tMe(p^M*2||~SLW#F","&6Xw<CUgECd275]0M","Qk)^T=9vn(>/J\\c3F","8~X3t>XBFo.yX]cG`"])))))) (jI 398600 0xe0550eb97fc71a3c091f))) (WD 37 (jI 398602 0x125781972bf064c6a9c085f) (WD 70 (WD 49 (nA2 0x1201830600a5) (nK 0x1c2243861890d9c0a)) (jI 799627 0x22a89788cd5222c9bcf403fb012e85810f)))) (jI 4859024 (n75 ["$^2[ujA/9b6GC?Y>I","t|7Nd5W$hOL#L6tke","uUM%|2uic:8eWH.5'","K\\ZU[>A~iGU1&C:Gu","k\\o<|1pJ0K{9Kpc6(","OJuY+I59&[DXw2w}`"])))) (nB9 0x205494211520e778d42211023f)))) (WD 56 (WD 54 (WD 57 (WD 49 (jI 4732177 (n75 ["ca#xGh%K2ViPVws\\%r","`5~Wq_GnqYP<Ct}}UI","ggiNqi'&vZg/+t}DXA","lgxmO0+;(RZ$lfY;a>","C00dX^YZ&l>Z3KrQiQ","}B${h?g>T\\7Mka>,EF"])) (WD 46 (jI 4858897 (n75 ["&53%`E)^RP`*\\%h''6{","o/1w*CSc7a}\\Z_rk10A","q7XAKwa$E%PLRCT_]Jo","r4yg`IrKrXo|sd33[V]","P$I5`<\\5zrc$=QVEi[p","'INE?u%vqyx$x0z"])) (WD 37 (nKn (n75 ["$+qj..rZu<(QqW;@?7|{","ih<vZ.8^@Dc+P;1ZjX`K","IUrXY$P_A@V}'hz^T:cu","D%)fAmPC??gf(w)N5&//","P2JiN9|bkbIjNXuh1((W",".[UhR]dY)1g/gJg"])) (WD 42 (nK 0x1c1a42d61510e584a) (WD 52 (nK 0x1c0c42d21a383584a) (nK 0x1c22434618b0a886c)))))) (WD 36 (nSd (n75 ["$V~uc>J6gwy%[<.m&7:","}]=vAO}suKuTk7m3S2|","#q8Q;:@YowG~3d3Jg)?","9]/7X#H`&_k%l:O_q?p","VzMSh)]7UU5g_miw<1W","Mdp@VTiwH;s^}]kR]BE"])) (WD 42 (nBn 0xa3a4e063affc0e8a085f) (jI 4998032 (n75 ["$J,o]:z?dDe3:sTIE<","|J#VKp&u]mLu)SPoy7","5PkHK5Og5Aao#]vYRO","P\\o|i1\\t%Qb[M8,Y>B","\\%yba}qo_Q{)8MP(@W","v8wkh`Ta[5^v?&"]))))) (WD 20 (WD 40 (jI 787593 0x20dd2755d344e7f93b621c20821f) (WD 42 (nBn 0xa3a4e063affc0e8a085f) (WD 57 (WD 71 (WD 72 (WD 73 (nDS 0x40c142c703f8080100b8366) (jI 4859153 (n75 ["V*/f2mIfcQqKe[d,9b<","<kuz]yXfS/zYaTEv,,&","gCf^Mc<}(<^%ALRS[/l","Ad35MC,/CHPH2RHo.MT","k(zMR:qjonJ*,I|;<](","{KI0FhTx,k6<;x9vu"]))) (jI 4867089 (n75 ["(Lbk_VUs<B~[?UAWH#z","s,>a`Es0'}cJ?)GX<\\i","dzQGYZ19]`Jvc3Dj8k~","OCMwsTA&1+LV2/Njign","{YJ*t,l,bb3{x%\\SMw~",".\\A[2K;<cB]ob<y>C"]))) (nEM 0x4217033835846e13e2390e5c15)) (WD 39 (WD 55 (nIN 0x232123a4f80c72b3a2c08df) (jI 5129105 (n75 ["z{$(rDNGW0y[t`>mx&d","@K1[.3gP7,%:oM7]@cd","~\\KJ>Q+'+m&I0+U%Cna","%^=j7>+Ys2~~I7{WQ7b","u~8yaZ5u_GK<|a*(u~2","h^BVXN9oMX\\TB}o;t"]))) (jI 4867469 (n75 ["+~(+O19P.p\\D>X%}J","[4Vd)eL;yvQME%>3h","]<{cF=|'o<?PVUv~l","gd/U5l{i)Ash6nG#'","4Cq\\1i1?c4s/W+w"])))))) (WD 40 (jI 4862866 (n75 ["$wi.Io0id5`9K(@J$r$","xz5Fobb@>xGvFnIh.AN","Z<%4WM<JDMAjT[j:%*0","otcP4;5C[&>A7=H,YCF","?hTU7r7&;/7'Z[uHAN>","&Da%./lQs7(&IPcO8;)"])) (WD 57 (WD 71 (WD 72 (WD 73 (nKC 0x1061458e07e040203d8d4) (jI 4859153 (n75 ["V*/f2mIfcQqKe[d,9b<","<kuz]yXfS/zYaTEv,,&","gCf^Mc<}(<^%ALRS[/l","Ad35MC,/CHPH2RHo.MT","k(zMR:qjonJ*,I|;<](","{KI0FhTx,k6<;x9vu"]))) (jI 4867089 (n75 ["(Lbk_VUs<B~[?UAWH#z","s,>a`Es0'}cJ?)GX<\\i","dzQGYZ19]`Jvc3Dj8k~","OCMwsTA&1+LV2/Njign","{YJ*t,l,bb3{x%\\SMw~",".\\A[2K;<cB]ob<y>C"]))) (nEM 0x421703308dc1ae13e2390e5c15)) (WD 39 (WD 55 (jI 5260687 (n75 ["%$Vwsr*8l;4jzgv`Kp","V;/KU2v^Ppc@LAAkLL","<Z\\u:+s6+S[1)ug=^o","Cd|UH3%|K1)8)'fTHg","cAmUQs]bNh:A.;6K8o","Wkp}nD,VQ`L.H"])) (jI 5129105 (n75 ["9Q~9zvM`%B}9khC{JbF","JFp*6@z<l{p,_k,Xjvv","wiM(4i>g(6,gcc43Ct0","QPJc#2(<EE^Xqc^;d{\\","2\\;a?69ek]YHu);_jES","tJM94`jo=d,i9TZNct1"]))) (jI 4998541 (n75 ["'L\\_n`s,_*zFKl*eR","p9LWc\\^wCdhf*<3|?","P{RGZ~)$xKIu\\=1TM","6azH[[#,fOI]t~Ku>","xy1&43w#tbadwV4Ra"]))))))) (WD 20 (WD 36 (jI 5002513 (n75 ["$wrZ}\\u?G_qni;9gZeP","'#nQuOh(3\\`+4/|%_m,","|RFb`~_%>SC&mQS@@GP","Kj%B5x6W'O6_n?I$|v`","m40PIUz7,\\|d]Yo5>R,","HH]\\yCWo3S[ZX1J@NvR"])) (WD 42 (nBn 0xa3a4e063affc0e8a085f) (jI 4998543 (n75 ["Ru=z<rW3iEB6pm0+0cJM","HNZp7%S)\\CyCIynVu.cL","iwNs,^/aF&=DKT_e,r6F","9w4A1Xs2|zstRWj8{n{g","GAtN@H3E8^kxZ~kNbT"])))) (WD 25 (jI 4998288 (n75 ["QH<8,W7:0elSEtWI1~","&wU`DW][~ZaRD^6e#k",":uvkvr)N+zR4@lX}<1","\\62+(3/_kUH$?QyP71","?D|e?{oH(.D)QgAN6y","m7TIfXtTezKurH"])) (jI 4998289 (n75 ["*f6pz1,UMs*s[{%NwDq","kX:/J$,=(0;`#3GhT@4","gqo'=H@_>[K'7tS3fYp","$jf?Xh\\O0ZRBMfeOMMs","wD`E2vB0J7)`~iib~1L","bccp4jXG6~Lqe|W2"]))))))) (WD 42 (WD 69 (nDc 0x10ce2b8a90e17d41afc691a042f) (WD 27 (jI 4461457 (n75 ["vC`yfq[S&If'N9UiJl_h","hKx~#Bap+,:WfOG)l(ff","#)nM__t)2}zx*O^K:X5x","?v}yW^4&yYa;P=3#@+au","KyA9<ilE8DXfE=h?$6*Q"])) (WD 28 JC (WD 28 (WD 57 (WD 49 (nDd 0x45544a1873bf17ab79a434085f) (WD 52 (nDd 0x44148a250c3a7f8cf9a434085f) (WD 64 (nBW 0x1422428338ffcd3b44085f) (jI 533640 0x244393f1b05196d05021f)))) (WD 47 (nI 0xc1e85ec10) (jI 4728079 (n75 ["KJXfBlX#L.Y]~l=@%n4","kT\\B.)c3%^rEMWoy$#Y","b$e_>9f>EDeV|%$.@x#",">Yy9B1uVOr^(1xR9@bv","Zn097DL?.o&<A7*{oed"])))) (jI 4596751 (n75 ["$JljTjP;n~VZyrx56_5","0{?6`\\B0fgS8=C5uSnE","$icH*h[f[?NJk}eMbcU","eB{(|}7(g\\kI\\UAC`]h","5l3dnAQfL[@gR{d:b"])))))) (WD 24 (WD 43 (WD 68 (WD 44 (nKo 0x82a96a9c5e405fc1868c4117) (WD 52 (WD 69 (nOT 0x203381518a221c0ff56304481a42) (WD 27 (jI 525707 0x1d304504114e27d40588040d14fb) (WD 28 JC (WD 28 (jI 4601230 (n75 ["V~&Nku%N.WY\\o~C~/","5gU^Y3]cfx\\9:AAq+","pegu>E{AgI=D*|?hj","<pD:d1&F<6{.6OO.N","C&|fSd,<6H0_^a?hj"])) (jI 5002769 (n75 ["${dVKE=i9>T+IP8iY(ZU","9T&p_;PyH1S,6gQK2i*:","ly9hBJnO$AklyJwm)j}r","'?Rb7QMVa8r#gp+DYmKB",",?;<~^#qZ&kbWYdh2'%)","d<yt.Vu%^K?q\\:W"])))))) (nCU 0x402a1c04a0a9c5fc8f12200e0d26))) (WD 45 (WD 37 (nOT 0x20aa8250300e1c1ff25a23d43a42) (WD 55 (jI 4728082 (n75 ["%43iE3,~wKNlSOn6IucQ","B>VfI<1YP=bYn$GF~$P2","5=>BZ/u<4Lu_4n{/m`.g","0Ro^5LJq@,8T@]beSozH","c(W7CQJ?jP0uR=e\\Rb|Y","RT0pel&pjTB#K@4"])) (jI 534152 0x422071383fc3228c0800a1))) (WD 52 (WD 44 (nKl (n75 [")7BRK+YZ1*8oL>vg}Ny",",@iiESd9,7P9w@98%QS","F/{`wCZ0;|p9vk91}h5","6Pb?w)*b6xGoM=gGK#:","9Cp/m:0`vsv.1(>dib?","`)tr[7e'Q+N{j<_.w"])) (WD 55 (nGS (n75 ["=YPooJXv4VgZ)2[d=@","mM3@GaMtIiN3xt<i|j","9b<*Y|XUA6m5C~>{5K","hz_9Kgv_Jvvq[c|jbl",">|Oc]ol(Q6K=4bi?dY","%k(&fC4@J{rPS1m&}6"])) (nP 0x20dc84244470310b0c2b))) (nCx (n75 ["Icd~JQE,>*/Mg`AJYN3S","X/.(M''>8Hxo;HlSPcHD","?V\\AW.g7[(W}@TPVF1w6","`GO1>b1G,3<}(*KF^r&d",".SD$kVe~Ng0o0Ic0lzz"]))))) (WD 56 (WD 63 (WD 55 (WD 37 (nBW 0x13a3429c9fc7d7971c085f) (WD 54 (nBW 0x1222c6853a3fc12b4c085f) JD)) (jI 263431 0xe1f39dfb71e0c085f)) JF) (jI 4998416 (n75 ["&za_bp+lpsPcP8[y@]","R6d7/.lh_gqw1yx,]1","*QwxRZHe8u^z$%'kQp","oIl*`j?}TlaN.v)>nm","{1R,T<U6]\\k(P5oV5c","=pQ>;rco(U#RxsT|2"])))) (WD 43 (WD 52 (WD 49 (nOP 0x10aa84a2f3a3fc4556c8344630) (WD 69 (nOT 0x203381518a221c0ff58640d08c30) (WD 27 (nCq 0x6e850e14703f40c7b) (WD 28 (nN 0x7f6037) (WD 28 (WD 54 (WD 71 (jI 4466190 (n75 ["M1,ujFD)BSLey'1{@","i.Y;XSABQ#M&dl,?~","1iF3Y$<+{c:B=QL$u","I.ez0`m\\Q$r,Ztq>@","r(ow\\ZXxEt#S`(8%5"])) (WD 46 (nO 0x482110485adf7f18864a2b0) (WD 37 (nDP 0x24874812f) (WD 45 (jI 262789 0x23bfd0140ab) (nK 0x1c0ce0d61290d085a))))) (nK 0x1c0ce1021a10d9c1a)) (jI 4732177 (n75 ["e_P\\Fmle9sHGfhX*uk","}s)tkPTW'[,o`nC)n=","?r\\cgHe(rf]dUoxkx;","?V[2jLG2Zzi]ry3JPY","c\\b$V0I:UU=+H'fK@K","[_~R{nD3Wz]F:~{0sF"]))))))) (WD 54 (WD 55 (WD 74 (nKk (n75 ["H,YVu*@Q@v5x~J\\rfh","E7U\\,ryf=fdEaB@cT8","uj<.*16_hssVNpM~Ou","Atm%u\\*,~XZMuUnf9(","0%mh6L]SADaSimA[S7",")q(zLP[DTtt6.I+`c"])) (nID 0x1e506373ff3442230)) (nKc 0x854e25153a5f2444e023f)) (WD 56 (WD 64 (WD 74 (nGS (n75 ["=YPooJXv4VgZ)2[d=@","mM_qY{ZNN+]#tCbT)A","G:IRPI;^%`4)Bb8Q#I","kgi{;^vZtL(R9DT>\\}","76Ss;O{y%mFKemLl%1","3}06bmTMlaQiLs3XpB"])) (nID 0x1e506373ff3442230)) (jI 263305 0x8628248e4fd2548026f)) (WD 74 (nCx (n75 [",AMwe$Jx|~vEtMk[6","K8)C_&'Haf*R5:4)c","f00mwp4~36\\?Kae84","Fs'1=ce]1X&,D~vq%","=KA;:+F~X/P+iUmd8","/=O[^iJ/A\\*6=1H2"])) (nID 0x1e506373ff3442230))))) (WD 25 (WD 56 (WD 63 (WD 55 (WD 37 (nBW 0x13a3429c9fc7d7971c085f) (WD 54 (nBW 0x1222c6853a3fc12b4c085f) JD)) (jI 263431 0xe1f39dfb71e0c085f)) JF) (jI 4998416 (n75 ["&za_bp+lpsPcP8[y@]","R6d7/.lh_gqw1yx,]1","*QwxRZHe8u^z$%'kQp","oIl*`j?}TlaN.v)>nm","{1R,T<U6]\\k(P5oV5c","=pQ>;rcnu7ZCJ[hX'"]))) (nI 0x832856c1c)))))))) (WD 34 (WD 42 (WD 75 (WD 35 (WD 36 (WD 37 (nKi (n75 ["+|Za#UMj\\Kd9.@b<0Ym","`\\|:xfAo>3f$keCW?6N","+QO;UXYM}IOTEs`oD&`","S0@QBQ)'@4JL]HKFey)","@2+$vntQ1/}WiYtfxhW","w(y<^oT,w[[fZ.hP"])) (WD 41 (nKi (n75 ["+|Za#UMj\\Kd9.@b<0Ym","`\\|:xf>nNqkksON:JA*","[eB*1#{IO2OE6e8jM>j","}Z4`a%AooIn(b6:fhq}","[3V'4~LIKt,]BB&*t9_","A[kx>}32r{OMrC))"])) (WD 44 (nOM 0x20561520ec7c109a890a021f) (nKi (n75 ["+|Za#UMj\\Kd9.@b<0Ym","`\\|:xf>nNqkksON:JA*","[eB*1#{IO2OE6e8jM>j","}Z4`a'lsugIo/hkou<z","$5S/bZJhw[ACaxo=_$_","O=Al}7eI)OH}JJ%)"]))))) (WD 39 (WD 76 (nKy 0x22c534741454288a2a234b6dfa18083eeda048f) (WD 37 (WD 27 (nAd 0xcc6e3fa48182061b) (nKi (n75 ["+|Gg`GR4sp|'i]?/>Le","nzjnGLcp?tYo>aSyO~,","&o6'A@?d>pl;4W<Bk+z","NuS}*Gz1aUb8ZM79pX:","pclM2^]JI|h9GC.zRJU","}*$#*czC(By0l1Ro"]))) (WD 41 (jI 4858642 (n75 ["'I?dR5%`sx#SH^t<>L)K","3V8JQcEI,)Sj7\\+uopM0","uVbUoUs.F<UOdkocE}\\e","nwi(Lf6'{|A\\.~[/~;Wg","%zJYOz~rQ,gL9('KJhwI","h2rzuN.F5a5OImgN("])) (WD 44 (nOM 0x20561520ec7c109a890a021f) (nKn (n75 ["),k+UZ/~psq&iCzWp9cL","(f?tp%RYJ'YRz&[yY3$$","t|7P]%$F.;b3>SG4plBX","AUK8]+M+(]nK<8tJy{@(","@pw3}8f'TZO8MV)ZNBBk","EeveXSVtw>t0n%aZ5k"])))))) (jI 4736017 (n75 ["$Y|oE'.^[]jHOXYq^h","<+WV^:RD=VEu%:8Z8Y",":5oOI)sB\\Bqj`L`>rA","qA)+ePD:RWa2Y0:J_U","Lj<_r{JXmEdm80I'hy","JYXS#Oz#oi~Qs}bj%G"])))) (WD 77 (nDc 0x10ce2b8a90dd7d4d020fc69046f) (WD 27 (nAs 0x2036211243e704989a) (WD 28 JC (WD 28 (jI 4601105 (n75 ["%#8i\\IPr,90d@<31?9","7OCZ(%%:7N9;r|(@:l","F5Xf^Cb=KoM[W>qSxc","o9b'chZwijMW|Y3Gnr","QN5MB<*P9GgY?|h~8@","vt\\yz2+Kxn$4+M##^7"])) (jI 4600850 (n75 ["(p9Fq9:\\U#RAyGf@~q(","^oi1v5;3hHqn9;_0kr|","BwG?kI'u5d}]oQ<)c8@","Vz[%N9$q(0%z;uHX+|:","<)PS]e2b|7QVUY7.kvO","jC2fqz1fU0fgcLjB2S"]))))))) (WD 20 (nIK (n75 ["%0u`OWNkeux@jzDBGLPS","vzCFN>u_g_>%W~Kg}6Da","u0'KkS)6b+LwzSUb4U:7","7>&ad:GP`dh.(jZ;D``T","zWHoprJW+',SqKBe&;eZ","j\\))RhSFlz(jleOiH"])) (nG 0x854828))) (WD 24 (WD 47 (nIH (n75 ["'wu^+x*b=AK%QeshBJ&","ha.A)U3.*KT@i@mo<Tc","|K+NdZ~Mh&ODiRH7UX&","=_^0dMo@|5C&h@8:$G1","T,|SB;)>vHl<Z1,"])) (WD 37 (jI 4736273 (n75 ["$.hT${)N{0VkG'b0SkI","Ry{B|vN?9Rvw5UNGmYi","fHYO'5YZ%E(S1OZD8N>","S^'3N%r<c^VN=)M.'~v",">5,z9Uj^%wR'8+Lfpu%","U=]sFqVkcew{6/"])) (WD 41 (jI 4736273 (n75 ["$.hT${)N{0VkG'b0SkI","Rz2$XJ$6b=aer[mk>QU","J{J\\8f8bb7Qf\\E><<g>","H@=c^r+K%krZSYV+^^7","VTB&1m$2ml`~}B,n>FU","eF3Uj2p`MMri$s"])) (WD 68 (WD 76 (nAd 0x240c246e7fa203a5) (jI 4871441 (n75 ["'^hm^{K=t,36fEk^Zww","N3fVIN8poO*RE?'\\8QQ","_+ptpeFMwoAbbXb16/m","SGmH/SQ^7E6q\\iV06m|","HL)/mYxEi^JU*Z$>T]_","L*J/.1Yq*[jwkOm4El"]))) (jI 4998673 (n75 ["U6EDNK_[1udh~Kox&;]","\\\\{&J@Q2n)^l~fsoj4y","=SJCG`XKN6Uo0?MJ)\\e","Tb;E+MOEOxd^<^E/_b+","R_p=h6HN_Pr(w<_l9sr","v:'>0xo0@Y=d,2An$Ve"])))))) (WD 75 (WD 35 (jI 4871442 (n75 ["&5{yc\\;Ed}94PD<oK\\xE","aZTA_#dSnq~k%>O&,^Ns","E[5qzhqzN$Cz;bC?6$GJ","KX\\}hJ*+sy3YC8gu8^~'","hRej&C0$OcSd7?Pbk?_F","u4<*G>y#I7$~7xm5']"])) (WD 76 (nKp 0x835219535058e6e7ea2813fc80afc030f) (nEK (n75 ["5n(ThUPNz8Lpwu_3AZn","rgx(lalCcpebq%5uS.7","%nF#ES~F,X._P}{RZhh",")pUhK9{)R{vX\\;#:^ww","4|@9%4kEH`/eq#7E9ae","pAg|(HhX/wn))\\M_"])))) (nEK (n75 ["5n(ThUPNz8Lpwt_Io(c","?9dJ5Rm+&0LW~J+wy_Z","yNv_k6y_v?gf{JE1=mL","'O0`S?[`(qPtos9D2v[","vP*x>7[X\\jVi*iF%_<8","'Iv8OmJ]%m;C)|Hm"]))))) (WD 20 (WD 43 (WD 78 (WD 35 (WD 36 (WD 44 (nOM 0x2054955520ec7c410082021f) (WD 42 (WD 75 (WD 52 (WD 40 (jI 534281 0x10e40f7031b3ff4143d80e038d0) (jI 4731921 (n75 [":N#~UavV=RWT.~V,iiA","r}g3DcZ(UA<rF1\\]3NE","Z=Fl/(@>y6p@H|bGott","NbxHd,Qu#a8/N|$j/g:","qhmkwP>Q'R`UCKVz_p*","eOTQCgi'N.D~mu"]))) (nBY (n75 ["'W<Fbx\\YLGlOGqf5/(","*k9i19/:fbQa5^D_)]",">}XEVPT<,SvH=o`Wct","\\xumjd(`a>;z?x2mWS","N%Tyu%BPxR^PMeSCwA","6}S]xRceCiX$%^Q"]))) (jI 4867215 (n75 ["EB}P'&%0\\I.'hB~07#8\\","CPBi;=LN.)yg43J<e5BE","$%kdIV_B>5ZW|cW@Vb#$","EM1#fV3DnPraIf6JEXqL","IJs[}6CSFCFf1];KD"]))) (jI 4866959 (n75 ["+JmMF(V;/0uI4}Z/3d(","[PQxXp[FAGr#S$2Fq3Z","8uDt9M>A)MD\\onp|K.R","W?Ho6(q,KqY]Oa>8n6%","#|x7HzhJ'g_y'E=pIpC"])))) (WD 79 (jI 4858514 (n75 ["0>mTjljIaq]aWEP@nIY",":ehp{0YwhuBM~'&L[0G","]@p=.xItDg#]9(f?5t'","6l?/mF'&C;KWb*?(szc","sS+&dkdygcv,u2qh/iZ",",o&PEQ2A[<?(JIUw@_O"])) (WD 45 (WD 37 (nOc 0x157514546874288d2d9fe021f91d5d0a048f) (jI 263050 0x4674a46db808bd640410f)) (nDS 0x40c140424246dbf20018961)))) (nAd 0x4142c6effaa800021)) (WD 46 (WD 55 (nGS (n75 ["=YPooJXv4VgZ)2[d=@","mM3@GaMtIiN3xt<i|j","9b<*Y|XUA6m5C~>{5K","hz_9Iq6{ZK9IXhGF`i","4{O;U}hQl4<WkWdFj}","0K1l37qjac%ly3izX("])) (WD 68 (WD 45 (WD 75 (WD 37 (WS 13 7 0x612b11189c44b70550b5c12) (nDS 0x42c0c6fbf49950285820021)) (nAd 0x42c4c6dbf420698ab)) (nDS 0x424040c6fbf499500018921)) (WD 42 (nKl (n75 [")7BRK+YZ1*8oL>vg}Ny",",<14fVg.%udexxQ1_+\\","XgoV;>'^qP2gT]`YT[S","52og_/{I_GdI1r[GM@I","Uf//p$rlAucHQE5B\\+?","pUw'I91E_f0rsh~^Q"])) (jI 4728207 (n75 ["$dh3*z^F|dMRgRF5.?Y","><plQ7z|l+Bh@i{#xQx","pk)pd/}6K4o9'gGWkV,","[h?Dx:G{U';2X[@Igcm","nk0y^3BvV~+r1fq_uH"]))))) (WD 45 (WD 68 (WD 44 (nP 0x30b1888e054271085c2a) (WD 75 (WD 52 (WD 37 (WS 13 7 0x612b111c1542d627112dc12) (WD 55 (nBn 0xc11109389f8cc28790b1f) (jI 263305 0x863923a5f5cb100021f))) (WD 79 (jI 4732177 (n75 ["3gy(s?R|c@]Mup$^l$N","@k?Bp|o`\\==;icXf@5L","[wH,>w3IlC2kQ*j:xAZ","I=1@D*[:%T5<\\tgB\\Lp","rB5F$@<&E/\\46fD~]+p","@z?QU~xlM43i#\\\\"])) (WD 55 (nEM 0xe1161bb82bc2bc2c216912dc12) (nP 0x383c89e44e61bb855856)))) (jI 4862865 (n75 ["/2_{Ma:l*9Wt9>'Xfb]","~JV&6\\/;X5F)j^YIEW}","xJd(;/=3v9bmY}ucX]H","Qp4548AtBwNZ&xLVJ,W","VL|UbufEf[ON55L2i}a","FX87=.cOESW}k\\"])))) (WD 39 (WD 44 (nCx (n75 ["Icd~JQE,>*/Mg`AJYN3S","X/.(M''>8Hxo9TZ7c.cX","cS*V+*R*SMHpCBeCwj9=","D'AVH,@lnt?XK3on,T?w","5@bb7QSJ|Hs:BrsP)Wg"])) (WD 75 (nKp 0x106a9d700adfbd34815f90a0c4c04ef) (nKm (n75 ["1;:_C8+^DULNAnqT27_y","984BxvFCb=ga4#X1$`2/","dQb<Rr3cB@]r7F.wjw?w","UgKBSAl0,2)bsvAx?4]]","ihsP7rob;71<r`Z7T[xU"])))) (jI 4728206 (n75 ["8.$_Sk$`cTFh6NuzL_","0Y~CsW/y@%b*bz(qh@","Kn<iJMqc[s:VloK).R","hH'5?Nz_?OPN]N;0JA","}]^QSwNV#FG%lCc"])))) (WD 68 (nCU 0x402a1281022890703f2584182521) (WD 57 (WD 44 (nCx (n75 ["Icd~JQE,>*/Mg`AJYN3S","X/.(M''>8Hxo9TZ7c.cX","cS*V+*R*SMHpCBeCwj9=","D'AVH,@lnt?XK3on,T?w","5@bb7QSJ|Hs:BrsP)Wg"])) (WD 54 (WD 52 (WD 42 JE (nCx (n75 ["Icd~JQE,>*/Mg`AJYN3S","X/.(M''>8Hxo;HlSPcHD","?V\\AW.g7[(W}@TPVF1w6","`GO1A4BLK0_.dQlU_UB2",">xMQQg1E_`PI9XANX^n"]))) (WD 75 (WD 39 (WD 37 (nDe 0x114802895bdfd1a5b4193e1303e095f) (nKl (n75 [")7BRK+YZ1*8oL>vg}Ny",",@iiESd9,7P9wA=p$DZ","Y@B$g,(j+UMCb$W+CBY","E&PZ%(m,^sw4{`i]8<x","Nf'q%=c@6t7Pt~/pq2Z","iFJzot*co,j9(t0u\\"]))) (jI 4998417 (n75 ["$CLVNq[KHNZRCZsIv^i","avj<?FROaGKEx<V~B`7",";oy(pmXEZbUpm<|Hfg^","tO_YZ0zs0mEu*N:l)RW","Y3afd>JBns8(9^I2bqh","Z{o`^KbRfgwB%7CUQl,"]))) (nKm (n75 ["1;:_C8+^DULNAnqT27_y","984BxvFCb=ga4#X1$`2/","dQb<Rr3cB@]r7F.wjw?w","UgKBSAl0,2)bsvAx?4]]","K/W(OQm(S%n,[(%3?ChG"])))) (nKl (n75 [")7BRK+YZ1*8oL>vg}Ny",",@iiESd9,7P9w@gMIl)","R);1.yRBq~\\O;k<ioSM","~2B&As\\0Xj64&0;6);,","p+A(~JZg>i_I84<1O)E","?+%fVr24|[]n~Xrb3"])))) (WD 54 (WD 37 (jI 4728209 (n75 ["$/`4e<Q}K)`#B|w'~C","8~'5_5f:(~Pf20}0{R",")CEp1Hr,p'I]*E*cF=","e{ypT${XUd&i+We<4+","xS[[U/@0[cPYyi+,Rc",".po3~Kxi493>vI&&x"])) (WD 56 (WD 64 (jI 4728337 (n75 ["5x3J}vU<N:.f*Joxgd<","23.Ko\\s,TI?y3z5fwBU","WVbl2c'1WHM'^L5BiZ?","x@t1Q.LZu7ZWSuItBm,",";az2Q2WsP@{7V*b:.^h","]?&Dk_,#8GCqf:"])) (nA1 0x233a4727c04b86b3010f)) (nCx (n75 ["Icd~JQE,>*/Mg`AJYN3S","X/.(M''>8Hxo;HlSPcHD","?V\\AW.g7[(W]9%m\\a'EF","1I'Y;GNqwP>oEbQw6]^_","8wO*@fTeut9nXm]{V.%"])))) (nKl (n75 [")7BRK+YZ1*8oL>vg}Ny",",@iiESd9,7P9w@98%QS","F76i#AW4SHIT=G?Pc%z","of2@*G3.'$Z.PGrmm^F","J6w%II4oF98+}bu:e;m","Meo/|NtpVle#~HuzC"])))))))) (WD 54 (WD 46 (WD 45 (jI 4867090 (n75 ["*XgHy[vYV&DATq7bNT=1","j9$AasT]Pt;bi]Jj,?,?","cM/^)qEn2^3SEz=Z^0/~",">9EJqu:y8W%:YwymWhdK","VGf28m#mW9is/}3nH;g4","&Z>1YJps7U;[_FV"])) (WD 71 (jI 4731537 (n75 ["Q2AL=H9*jcd*U&.(Ev","Z_?erM(n;zI?43[2:]","fPCNTO}nCD4}LN>\\28",".<A?HUC&[y,b\\Y\\&O%","`<3^l@BxWUgKH#E:)x","wSIc~*ervy$mm@JYN"])) (jI 4728337 (n75 ["5x3J}vU<N:.f*Joxgd<","24a_u*10E>LLcLov<On","Wj1r4?x=Zd3C04I,fTf","MdhFgowKR+tU%{RQcuW","17g\\Ytq9U<)5j>W&K{^","7N%ur3wH[pxhv~"])))) (WD 75 (WD 39 (WD 42 (WD 57 (WD 36 (nKj (n75 [",);s#`2VOxv_<:Q8*AA","M2/GWH3V<#~82BBL0$?","\\.~rqloQ{1b}^Ti~F2T","vQnOk7m2IPOQ%kE_oTB",";N0i>'YJXX##I6TU{me","fgf68.NWf)Vc9n"])) (WD 37 (nOc 0x47916a2a34544696dff00a7c80afa228cd0a048f) (WD 45 (nOc 0x8c52a2d45468a88d2dbfe01df91a228da048f) (nK 0x1c1a439216b095854)))) (WD 40 (jI 656139 0x938047a575a37fe8047cd4c057bab8d0277) (WD 55 (jI 5129358 (n75 ["5&%?+?$8b{yK6$hcR,4",")e@dzV>='li~],Z<s}s","p,H{)%epDR7D[H/(~7>","6Nr_?j?%7GM?K_G][g@","GHXWyvLHO16L5K=Cz"])) (jI 656268 0x13712da0757071b7e3023cc5c0203bd013f)))) (WD 37 (nP 0x3095c16c2a21b10b984e) (WD 45 (nBl 0xac7738052813f) (WD 52 (nK 0x1c0c434706b09485a) (nP 0x3845c16c2a21b10d184e))))) (jI 4596750 (n75 ["^,Kr3,Mvnibj4Cz[xh","[M2]di_tz{USCn[$pa",",IE$/7yF\\0ydPtSEmb","n.<)D|?f[~Pii('7;=","kO]?3]DVxAfMy5"]))) (WD 45 (jI 4867601 (n75 [")7ha@$,.xUd:Ks@cxa|","~0kBW[1,|&l@e#=FR)$","jRZs&:V2C0..FrJ'*{n","<c0j40A5n[TU&gAbqKx","q8}j*>n~paY@*H{:zqn","}&5=~Lvacap:9\\\\c2"])) (WD 52 (nFG (n75 [")PiX?8zK&7i0sywJ`p","R\\N7nWB&5GZ:taW3k:","U~/MSoa\\enndyl]ZG`","_z.rN}13[sm*Y%g}Q:","A8mDK8v9sk~C2~U$}U","Z(*&4\\7<Zt48Q]"])) (WD 37 (jI 4998544 (n75 ["3{eN*wuWkuV<}rqe&J","8WvzNnFH^Fso%kl*D'","g5KFju:Xt%Bh.;jmhr","wY%Qc#i_NlA)ufXg=s","s4u>`&L)Cj<)OoB+'3","Qdxf~eG[:|qY#MM"])) (WD 55 (nOL (n75 ["$RgwmcM3*=qlTS[Z{mb","OcOGsqsg,kb+3l{H`0f",":1M_<5o_OXrqrsFXsYP","XNqdgyvh>Wgo}Wm%)d]","Pb@?YLMCA96%oy}J"])) (jI 5133714 (n75 ["MoqI%dg~j3L<G74pL9","xpMN:VNG#[HV3foqOR","h$A4HG1c`a{c}ao;r*","@t]Uj(n)s*E,jW<a/Q","tyEb:1[2gp^4;yX`=A","7xjSj9yl4,=K[5z\\oM",":ZjwtxQV1G&kh"])))))))) (WD 56 (WD 42 (nK 0x1c1a43870830a886c) (WD 72 (WD 68 (WD 69 (WS 14 4 0x622a42421b1c26) (WD 27 (jI 525707 0x1d304504114e0fe04a02cc210afb) (jI 5006481 (n75 ["<>%Edub:#W?>P#t|3XD","'_MAn5xE(nrCudi}ESb","s9^oW3yF;iZ'19&/jxp","%Lwj|E\\F\\;9+q'yVM/H","y4C?>{JObQTz[_pCm\\V",",r&ilq\\@E_66gV?z"])))) (nOL (n75 ["$RgwmcM3*=qlTS[Z{mb","OcOGje|H?'=t+8Wr@{S","IeG705:#<\\:S0E)s1y^","n+i@iIc~u=*5p5.glU2","h5X4>JGh298*xg/("]))) (jI 4867089 (n75 ["0[97U,0AZ;_V='.p0[`","nkX^;GG~UGeN5b)wp?B","[i1o(L0b/3+OBn7q%RW","]U=(`6;b/w1;)P)bM\\W","3,eE+(c?=`M<M)*A0Mz","04od+b;Y}>EH)m|"])))) (WD 39 (WD 75 (WD 63 (WD 40 (jI 5133840 (n75 ["*qLN_y@]yvbp<V(l3`e","GL,Nm[U04GnqFm({/2]","|$mGKSP*=MVyz$17|]a","h*+p`JX2m(S^&b)wZ&n","+zB~hip@g$czL$%,Std","Uq=)MJV#k=%Ax8P"])) (WD 37 (nP 0x3095c1643f613b814870) (jI 4998289 (n75 ["*f6pz1,UMs*s[{%NwDq","kX:F[btO/BWJ=K$sjC5","W>%*Nl{~m<;#+;t9GL3","o[`>u9{9|)N/Qh;}%Qm","o^=5(JdB}>iM_rG`1u&","lM%T95y9Lg`M~XVN"])))) (jI 4863506 (n75 ["$ALZt<'z[UI~|mHn1\\0f","I>i:f5g=~y9Zm0aA?\\wB","[7A=v+s\\J9}2Y$>H2k6t","}k7VwKH\\f<YU=zx(0h@)","BzIqUojdJ.&TLr1euK'm","mYaE)`=zzNONWGNH5j7"]))) (jI 4998672 (n75 ["$GI0+A1Z#G6\\40>uw1","ko;tRw.0eOIe+THj@X","dAx$aU+K{u@DE<K$F|","8:*#2tv3e4M9r6S+/`","OE76NsNln0JL#H$18b","g8^`#'sUR)n(`UkZHp"]))) (jI 4863249 (n75 ["(TrUj:(8pro'kPzCwSc","WWoe%,QSwG}gr/<yM,9","ahgmW.\\>l7:K<OFFRsO","0D5I$$lLJY[hoWu=:x9","0('/^SL.b\\5HX,qxOUN","].l79vJ]J${1SRXZ"])))))) (WD 24 (WD 43 (nKl (n75 [")7BRK+YZ1*8oL>vg}Ny",",@iiESd9,7P9w@98%QS","F76i#AW4SHIT=G?Pc%z","of2@*G3Oy'dr{e+KDx7","vNZ7+Vcir5m0\\3ppgX[","O}1':u.&JPw_?CB2n"])) (WD 45 (jI 4866834 (n75 ["B(u74UC0gj2?Z|/,jU5^","j#,Wofc/Uz\\0ggQ#Xa1g","^v<G<f{ojpo/]@.6fDcD","/`4|~N,_H.Oz)f{<O7=]","r7{Q`rN?)Axa)TNNJB(Q","V&LX~<<M(4D%N\\yCc"])) (WD 71 (jI 4601233 (n75 ["DKb=}sOb*39UQL.O}S","6KAth,m+:TDEjd't`b","no5N3.i^S]T^=+l_5$","JFi3FBx+=Rvb=+(]]*","%QYF)#Ay[ZxONUc4$*","Sz]O'?Y[sa/ylt"])) (WD 54 (WD 68 (WD 37 (nGS (n75 ["=Y^K[OHv&PpHrIZiI{","6}t}[}6U9/}b#{NDE}","savlKt81.GN3&B<Wub","I$]:MbZL=SG=o~np%;","6L81z>57WQKEGWki,7",";kcp:z5+@P`Lb,U[s^"])) (WD 52 (nK 0x1c0cc2521a10b5c1a) (jI 4867216 (n75 ["/O0469dWm_Z=D@a]7","w=UVVxXU[3Plbb,?*","@_$eQ>}j3)nc#yPZM","X[hNTcpS'|3z[VP&X","2}5,KQP~xbEK.=%Ot","=6Xg|`F,u=p.hA@)j"])))) (nOL (n75 ["$Rh(}~j/`3Y&$ah26{+","eRm%OV{,\\#V{oauh8yZ","]?]d\\?Q2ZR_qu`gr~ZN","'f}NsH*pfW/:u<PX@Va","fR.12W/|5;CX%TVJ"]))) (WD 57 (WD 72 (WD 68 (WD 69 (WS 14 4 0x622886c9091c26) (WD 27 (nOZ 0x134a08e0202811408381f409c0128572167b) (jI 5006481 (n75 ["<>%Edub:#W?>P#t|3XD","'_MAn5xE(nrCudi}ESb","s9^oW3yF;iZ'19&/jxp","%Lwj|E\\F\\;9+q'yVM/H","y4C?>{JObQTz\\\\p6Xey","d/~152<bR}3U0:\\)"])))) (nOL (n75 ["$Rh(}~j/`3Y&$ah26{+","eRm%OV{,\\#V{oauh8yZ","]?]d\\?Q2ZR_qu`gr~ZN","'f}NsH*pfW/:u<PX@Va","fR.12W/|5;CX%TVJ"]))) (jI 5137423 (n75 ["&uRgG7<USW:\\{nScB","d%c*oevrNx_uZ[FaA","gVaJ(&s/2WD<)lLI?",".#bWz$O;R4?toW*L<","Q\\gyugxBp.OP=>Fy_","6()^MloP\\cT1lWwl\\"]))) (jI 4998287 (n75 ["%xe?p3WA,K:jH8;@up$?","Xp<iJfo<chh8.d}h8R|P","r.x(=<,^EUZ:p5q})_ki","2|?+TCF[<]LvP\\io+lw^","gA(Cmj_hw#>9sQ/]WI"]))))))) (WD 43 (WD 68 (jI 525706 0x1015128208a717e58840811914) (WD 45 (WD 75 (WD 71 (nP 0x211dc2b44b7033061888) (WD 37 (nFA 0x4ac142cdd7f47330f99b0) (WD 74 (jI 4728210 (n75 ["+g+VG_pc63'(AVFHY6l","_a3k(gJXLB1Uf=sdsNw","E:*{=o?RFMkSOBc3\\^~","Uo9(03XhF3{Bu*n4xqN","d[WY`:M<nDU+0XPB#8m","~vaz|g/35yV+q0SHQq"])) (jI 669196 0x8914650541a028868868db7f8069e4a9470)))) (jI 4597135 (n75 ["7Ns\\Q[;Jxze~PH@);\\B","@d`)3AZ/<%QtLX:[)nI","[eS}gQn%o5>W4JyR$VM","AhH>Xhy'vitPDkP(c=\\","=6tWc\\bSOvZa,CcIr"]))) (WD 52 (WD 55 (WD 75 (WD 49 (nFA 0x4ac142cdd7f278505b1b0) (WD 46 (nFA 0x48424142cdd7f27912bb0) (WD 64 (nFA 0x48424142cdd7f159737b0) (nKC 0x1061c48e4fe7420524654)))) (jI 4859279 (n75 ["&G/rhUmeUc(uoDZmWr+~","Kuyvn>U5vO,k%m;*S}B|","_eJd%|D$f0_8P~Z~VpBI",":1c*c`?%\\?$<wgp/#?jp","_XJsP5OBROj?[^2Y"]))) (jI 263305 0x8628248e97d20d2021f)) (WD 54 (WD 37 (nK 0x184a43621a3051c18) (WD 39 (jI 263558 0x1163a9f0232954) (nBY (n75 ["6M.g<RMk^^U2_hCZGI","}:?G)/y1im8v]&u>h.","ezB/l1s{8oc#EwDWW6","e1t*>Z~YC2.~<2fgsY","Y\\|.7pwZ\\[f'(Fp9lg","|vq+5\\;3W*tN}"])))) (WD 74 (nKm (n75 ["1;:_C8+^DULNAnqT27_y","984BxvFCb=ga4#X1$`2/","dQb<Rr3cB@]r9FYYSj;&","k9s4KEyYZgN:O[dK6Cqb","+Dn)j@]HBR`RUvCo';zP"])) (WD 80 (WD 27 (jI 398734 0x8010544a088a50d9fd4b33152429b) (nKm (n75 ["1;3V.W2xOOj@=^0q|`*O",".[Hcv_\\)zirkT~SN)kA5","^U~?bFTE_a*Mo[]%@4d+","uKo{(>Xa=Vifn*2+%hL:","%=C5B?;E`pKA9|O\\,4Zl"]))) (jI 4728336 (n75 ["$3zH&9(Y?.,K\\?]*i]","]9?'46a|?e;`I0&y=@","`8W?r8vu~7*Fcxjo0d","&;dcct'KA2L8~?:g[O","boMq9pzUk3A7rvb%RZ","Wbv^P@w14Ku0V"])))))))) (WD 45 (jI 4867090 (n75 ["$sX{#El8c3,ROgDl'r3P","&yXyp{Q{QA^8'Ax~xt/N","+K]^ka]D[cnRm}I*h:@@","7a%p*\\^gn0hm+WJa|pD4","ag</hj0xK'&)1vvR@TJU","tu9RFmxf=Kk7aKXQX"])) (WD 25 (WD 71 (jI 4601233 (n75 ["DKFPC;r.K>+HV8U9;`","MIC:?e[e_gp1iR(#/(","w;<0#/;)o\\%|hk*rz%","~Bx)P//G:eT0\\2fGGp","Ij4Z</{{T%`=@~`Drr","j)wotuc9bwmV|t"])) (WD 54 (WD 68 (WD 37 (jI 4728337 (n75 ["5x3J}vU<N:.f*Joxgd<","25]NIov6O@(32}.^a|0","5w%WwZ$a,R=gIece?C0","Ll8j/Gb[`<h#F`'tc[%","=akFh7ZwI^s0zu_|S~)","cp?wWA2G.iypZ2"])) (WD 52 (nK 0x1c0cc2521a383485a) (nFG (n75 [")PiX?8zK&7i0sywJ`p","R\\N7nWB&5GZ:tKq@t@","1;|Yv{ii]|:5w`B2CC","|YtG{ir){_S$H9a9N#","K_^&c6lXf6tp;'~nB^","a;$w_H&1^Nqf6f"])))) (nOL (n75 ["$RgwmcM3*=qlTS[Z{mb","OcOGje|H?'=t+8Wr@{S","IeG71DOMp+l|E|Y|W*,","loR9O&/)&^V*Wc\\,'HO","<P><apyM8czQW=Mw"]))) (WD 57 (WD 72 (WD 68 (WD 69 (WS 14 4 0x6229c26909086c) (WD 27 (nOZ 0x134a08e0202811408381f409c0128572167b) (jI 5006226 (n75 ["f1&FID?>40U=|vX3y$Sh","TBf*s,~Ap5u3'Xh=1<1]","0<EMJ%bI;5ZB2qcH4En_","a1oX:zto<0:'Hou;hZGM",">`;@h7cX$yw2CVHGqln$",";vm.T&(m4zS{$exjK%"])))) (nOK (n75 ["%I,Mzl6l],zu\\9[WqKj","v7zp/;M8WnI/{xRU2L)","^}gYhUT\\JwCDh'SoO(>","F>RuoDSS%3;FxYVd10c","z?eZ]&)Py,TcB3>,})V"]))) (jI 5137423 (n75 ["&uRFx%oX;w#u`c{rX","Z'9rK</zA':ob>CmF","G9[q3*J?w6}I}uRtE","(9AKVx?~_vH:\\z]B9",".MmQF\\t=fV950gJR+","k1/0bkHh9Ag)@GXp#"]))) (jI 4998544 (n75 ["3{eN*wuWkuV<}rqe&J","8WvzQtGs60Y#z}M._)","6&i0krxXYZnC9Vj$v}","zC+5m~L[Sb8_mBP&z5","@iuN7[l9Oj$C\\@O]=J","M{F_6II1X4$Gz|1"]))))) (nI 0x832856c1c))))))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,q6⟩,⟨q9,⟨q10,q11⟩⟩⟩⟩,⟨⟨⟨q12,q13⟩,⟨q14,⟨q15,q19⟩⟩⟩,⟨⟨q20,q21⟩,⟨q22,⟨q23,q24⟩⟩⟩⟩⟩,⟨⟨⟨⟨q25,q26⟩,⟨q27,⟨q28,q29⟩⟩⟩,⟨⟨q30,q31⟩,⟨q33,⟨q35,q36⟩⟩⟩⟩,⟨⟨⟨q37,q38⟩,⟨q39,⟨aL,aJ⟩⟩⟩,⟨⟨aM,aZ⟩,⟨aD,⟨aw,aC⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨aY,ai⟩,⟨al,⟨bj,uiW⟩⟩⟩,⟨⟨ukR,uey⟩,⟨aA,⟨aT,bf⟩⟩⟩⟩,⟨⟨⟨aB,aV⟩,⟨aQ,⟨uig,aX⟩⟩⟩,⟨⟨aP,aH⟩,⟨ba,⟨aj,av⟩⟩⟩⟩⟩,⟨⟨⟨⟨b7,aO⟩,⟨aG,⟨uj4,uju⟩⟩⟩,⟨⟨ao,ak⟩,⟨aW,⟨ap,aR⟩⟩⟩⟩,⟨⟨⟨aS,aF⟩,⟨aK,⟨aN,am⟩⟩⟩,⟨⟨b9,⟨aq,be⟩⟩,⟨aI,⟨a_,aU⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem K7q {j:ℕ} {i b v k r e w g a z u n D:ℤ} {height c:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (tw:(e+u)%4<=1)
 (hb:16<=height) (hd:16∣height) (lower:g<=0\/height<=g) (upper:g<=height\/2*height<=g)
 (gt3:g<=2*height\/3*height<=g) (cd:g<=height\/3*height<=g\/g<=c) (cn:0<=c) (cg:g-height<=c)
 (cap:height=16) :
 0<=18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(a%2)+4718946952*D+569129893*c:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine a7 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bi;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - en;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - ki;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - ms;omega
  ·clear * -;omega
  ·clear * - tw;omega
  ·clear * - tw;omega
  ·clear * - g0;omega
  ·clear * - wi;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - zl;omega
  ·clear * - cn;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
 ·refine a8 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bi;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - ge gd;omega
  ·clear * - far;omega
  ·clear * - far;omega
  ·clear * - cn;omega
  ·clear * - bd73;omega
 ·refine a9 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bi;omega
  ·clear * - bn;omega
  ·clear * - vn;omega
  ·clear * - iv;omega
  ·clear * - en;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - zn;omega
  ·clear * - ord;omega
  ·clear * -;omega
  ·clear * - tw;omega
  ·clear * - tw;omega
  ·clear * - zz;omega
  ·clear * - ve iv ii;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near iv ii;omega
  ·clear * - cn;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
 ·refine ab (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - tw;omega
  ·clear * - tw;omega
  ·clear * - ge gd;omega
  ·clear * - zz;omega
  ·clear * - ve iv ii;omega
  ·clear * - high;omega
  ·clear * - high;omega
  ·clear * - high;omega
  ·clear * - high iv ii;omega
  ·clear * - high iv ii;omega
  ·clear * - hb;omega
  ·clear * - upper;omega
  ·clear * - cd;omega
  ·clear * - cn;omega
  ·clear * - cg;omega
  ·clear * - cap;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
  ·clear * - er gd zd hd;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPaySb73
