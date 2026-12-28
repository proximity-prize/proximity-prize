import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
section ProofsZhPaySd73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=nG 0x82e82c
private abbrev JB:=nI 0x82c832c1c
private abbrev JC:=nDo 0x200879bfe
private abbrev JD:=jI 525580 0x2c057b1d92d964b743fb09ac33712069f
private abbrev JE:=nN 0x80a037
private abbrev JF:=nN 0x80a037
private abbrev JG:=nAh 0x32224c4340718120e1f2086
private abbrev JH:=nAh 0x10434c43c8898120e1f2038
private abbrev JI:=nAh 0x10434c4340718120e1f6444
private abbrev JJ:=nAh 0x32224c43407082030241c3e
private abbrev JK:=nAh 0x32224c4340718120e1f209a
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem a7 {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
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
 (q21:0<=remT)
 (q22:0<=1-remT)
 (q23:g<=0/\0<=g)
 (q24:0<=r+i-w)
 (q26:0<= -v\/0<=r-2)
 (q27:0<= -v\/0<= -w)
 (q29:0<=D+k-r+w\/0<=D-k+r-w)
 (q37:0<=c)
 (q47:0<=z-e-u-1\/0<=y+e+u-z)
 (q48:0<=e+u-z\/0<=y-e-u+z+2)
 (q51:0<= -1-(88552400*i-99711623*v+32565225*k+49841075*r-20724950*e-17857075*w-31702950*g+29116125*D+1074725*c+3449100*y))
 (ukR:0<=(0)-(e+u-z-remT)\/0<=(e+u-z-remT)-(4))
 (uey:0<=(-2)-(r-e)\/0<=(r-e)-(0)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNw
  (WD 20 (WD 25 (WD 18 (WD 26 (nN 0x3d5035) (WD 22 (WD 13 (WD 23 JA (jI 3544077 (n75 ["@`(owarp>`c<Qqsk","0o^.i8cj>_+/[sB\\","bfT?HQn%NBnG:uE,","M@shKRr3lM|5HxA"]))) (WD 23 JA (jI 3810317 (n75 ["$(\\0[?.oymV*'hvuQ","t_C'PDh[*][,DQKri",".*XyIusgB}(XSle]W","vwH(~GmJNVd/4Y&7s"])))) (jI 3543947 (n75 ["%24Dfl<^I#5^>$={O=","WE#`K99XL9@=*e~O\\H","t1u'x#)Ep'b1}*>F"])))) (WD 22 (WD 23 JA (jI 3679245 (n75 ["%1Cr^6jKSS69^)>kC","Tkf8NK|6w^xG$r+=`","QJn3/K9k9`SMae2U8","It+]/9T@uw83]Y%"]))) (jI 3679246 (n75 ["%zv8wdWLLt#k`u,E(|","oa@m&6%,85K(iymD)r","gSZj}ssNsGbT3FWroQ","*aB8y@:?e,AArw@0Q"])))) (WD 18 (WD 22 JB (jI 3543950 (n75 ["*~V=?S3~@0nV~o2/R","}j:Zvow2MaM6M`(MG","eK]JqoG11oQv}OP^h","jxx,z)T^.vT6W\\v"]))) (WD 19 (WD 22 JB (jI 3543950 (n75 ["*~V=?S3~@0nV~o2/R","}j:Zvow2MaM6M`(MH","c0c:=/(2d'.6/h@*z",",a(#m+8M9I:/JUE"]))) (WD 22 JB (jI 3675022 (n75 ["*u?/XGqQjw%T(bS,>","g8N#Gb_@2#BCflRG/","~U&:U.M:;W+>ONwmh","Gs)_c+.mZ=GyMr=P["])))))) (WD 25 (WD 13 (WD 26 (nN 0x3d5035) (WD 22 (WD 23 JA (jI 3683341 (n75 ["*/@V~o_PsYxycjZt~","N*Eq*'TmHqzb~@_;z","(p2G5b7*QhC3SY?AA","dE*Rx/<5gZ}yn*N"]))) (WD 18 (jI 3281805 (n75 ["$(+p=m#[d6RZy%KP@e9P","</+YD3^OgY{;Z$Vl*zt,","_=M:'SCPU8a<NO}/zC"])) (jI 3412878 (n75 ["+.GM?7mGrsc}AJ:Q","AWGk)1wdW)q_nK<o","=A}o=%lVWxDADXhZ","iJ#mugrJVhZONoCq"]))))) (WD 18 (WD 26 (jI 132358 0x5141ebfe1dda) (WD 22 (WD 23 JA (jI 3679245 (n75 ["%1Cr^6jKSS6:>qlP8","293<,=<ts&TYLct+j","4?WVJJ@K^Qx@BCGLH","kq(JC2U~eGs,f(s"]))) (jI 3548045 (n75 ["'A_}my.f)mVk{&|i","u99ssG2r$bv5iB,:","zd&erKA(uA`1L`SF","LkA:&2m_z<17O<"])))) (WD 22 (WD 23 JA (jI 3679245 (n75 ["%1Cr^6jKSS69Of&/b","7'XM;mU&P@T6U3#UI","5*=z4L?s',`=~d4:T","2V04Rn^RoV(hUoA"]))) (jI 3679117 (n75 ["%0^frBA>f5{+A^Rp","H]t8wMQHJf`2_G.A","jtOA)}H'55R(;],_","t}+s4hPnq)5^GWTp"]))))) (WD 22 JB (jI 3675022 (n75 ["*u?/XBT&d]jJGr>md","7F*L)E/T(F`%*UZCu","o`z|RZUvm#mAqxCY[","SDr3Z;RotVw]SlI&0"])))))
  ⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q4,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q8,q9⟩⟩,⟨⟨q10,q12⟩,⟨q13,q15⟩⟩⟩⟩,⟨⟨⟨q16,⟨q21,q22⟩⟩,⟨⟨q23,q24⟩,⟨q26,q27⟩⟩⟩,⟨⟨q29,⟨q37,q47⟩⟩,⟨⟨q48,q51⟩,⟨ukR,uey⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem a8 {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q13:0<=D+remU)
 (q15:0<=1-remU)
 (q22:0<=1-remT)
 (q23:0<=g-16)
 (q26:0<=r-g)
 (q31:0<=2*r+i-w)
 (q33:0<= -g\/0<=g-height)
 (q37:0<=c)
 (q44:height<=4*stepD/\4*stepD<=height)
 (q45:0<=y+stepD+remT)
 (q49:0<= -1-(88552400*i-99711623*v+32565225*k+49841075*r-20724950*e-17857075*w-31702950*g+29116125*D+1074725*c+3449100*y)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNx
  (WD 11 (nG 0x816c10) (jI 3764752 (n75 [")_jmx^G/_*Yjt)_xccL","~:zay?=mA>#{s_ok2J2","^u+aVU/kNxqfQ(vmyxU","t&{WST.8.C_n~g<J"])))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,q6⟩⟩,⟨⟨q9,q13⟩,⟨q15,q22⟩⟩⟩,⟨⟨⟨q23,q26⟩,⟨q31,q33⟩⟩,⟨⟨q37,q44⟩,⟨q45,q49⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem a9 {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
 (q0:0<=i)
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
 (q21:0<=remT)
 (q22:0<=1-remT)
 (q23:0<=g-16)
 (q24:z<=0/\0<=z)
 (q25:0<= -v\/0<=e-1)
 (q26:k<=r-w/\r-w<=k)
 (q27:0<=r+i+D-g)
 (q29:0<=n-a-2*g+w+r\/0<=2*n-2*g+r+i)
 (q30:u<=0/\0<=u)
 (q31:0<= -v\/0<=r-2)
 (q33:0<= -g\/0<=g-height)
 (q37:0<=c)
 (q39:0<=height-64)
 (q42:0<=1-remN)
 (q44:height<=4*stepD/\4*stepD<=height)
 (q45:0<=y+stepD+remT)
 (q46:0<=u-1\/0<= -u-1\/0<= -n\/0<=y-n+stepD+remN)
 (q49:0<= -1-(88552400*i-99711623*v+32565225*k+49841075*r-20724950*e-17857075*w-31702950*g+29116125*D+1074725*c+3449100*y))
 (av:0<=(-2)-(e+n-g-remN)\/0<=(e+n-g-remN)-(0))
 (uiW:0<=(0)-(e+u-z-remT)\/0<=(e+u-z-remT)-(4))
 (ukR:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (uey:0<=(-1)-(D+u-g)\/0<=(D+u-g)-(0))
 (ao:0<=(0)-(r-e)\/0<=(r-e)-(2))
 (am:0<=(0)-(e)\/0<=(e)-(1))
 (aq:0<=(0)-(i)\/0<=(i)-(1))
 (ap:0<=(0)-(k)\/0<=(k)-(1)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNy
  (WD 18 (WD 21 (nG 0x82ac1a) (WD 27 (nBw 0x467bbfb) (WD 27 (nM 0xc12836c15c21) (WD 27 (jI 3281937 (n75 ["(knsT25un2}(u>Tb_okv","i>hdn`j2omGf4Cmz+XPN",":XoT2X<`P:0EH9%]#D#S","{(sS(d#y>=SOJKd:z$"])) (jI 3638289 (n75 ["/(F87bj)vbGP:j3Zp","FM8'$TB^YZcCPmh/m","p\\mKXD@G*zQp)%iUH",".F``hwG,Q)#x'(}$0","^p%X1GGJalrrD"])))))) (WD 21 (nG 0x82ac1a) (WD 27 (nBw 0x467bbfb) (WD 27 (nM 0xc12836c15c21) (WD 27 (jI 3548176 (n75 ["$F2$V#&[yeW6G_BP`lle","hV552MHTf0`Ji5G9t>/@","L>jzVi|gw]+;N]Fx);f~","H%#H`~Hsci#Tjkt(R1F"])) (WD 15 (WD 29 (jI 3548431 (n75 ["CN27H0g'9]AmKLj.0BL","9K1?BZnH+9~6=s@69}w","[&1^rMilC^vF23ml36W","~2xE}*AbgAblb=<yX"])) (WD 30 (WD 31 (nN 0x3cb03f) (WD 32 (WD 34 (jI 3548176 (n75 ["$Gv~(vb}R#WQ69M,,\\G6","kShVHMYT=c~<MUQZ&4(?","e[m<X7)is+6{u1<[{m3Z","QPwd&4}V>a`wn:32.Y/"])) (WD 35 (WD 36 (nBm 0x904e08ee7f8181053e) (jI 3630095 (n75 ["%)Jo2)`*>vo<tsG3Q","7rpQO>w['C3rye_#T","J$J??rwd2KdV2`p)E","DpHN<_'C]}4:FDWCd"]))) (jI 3630096 (n75 ["+4(L(RDF65$M$QmcK2\\","}pq;N}Fr[mu.?[wnf<{","u{_&Nbv)@/),H#m,)}<","bsDc?U<VT5IJq@06V"])))) (jI 3630096 (n75 ["%s^w*y?G%CONYrmuRGc","]Lf>LtY520[[&\\bgc*/",".9XY,*C23c^C:=/R3S[","1ID?S`;,V7%u1[z]|P"])))) JC)) (WD 20 (WD 30 (WD 31 (nN 0x3cb03f) (WD 29 (jI 3630097 (n75 ["(],g:@j$Z$6K<$}YYy*i","',FN.9F7A^XDSDV<u{?#","Oo;J7J{^zlZ*Q&@/_t[+","{}78:>ESfLVf,<`G>F]"])) (WD 35 (WD 36 (nBm 0x904e08ee7f81871f1e) (jI 3630095 (n75 ["%)Jo2)`*>vo<tsG3Q","7rpQO>w['C3rye_#T","J$J??rwd2KdV2`p)E","DpHN<_'C]{OCls1@H"]))) (jI 3630096 (n75 ["+4(L(RDF65$M$QmcK2\\","}pq;N}Fr[mu.?[wnf<{","u{_&Nbv)@/),H#m,)}<","bsDc?U<VT3dT<ne3:"]))))) JC) (WD 30 (WD 33 (jI 1542 0x1013d2fc54e8) (WD 29 (jI 3630097 (n75 ["(],g:@j$Z$6K<$}YYy*i","',FN.9F7A^XDT.kOP50a","jpm`&nJ?Vi9jCHI{~y\\H","x3g2L&0ROQ'$k%kt8xd"])) (jI 3638288 (n75 ["d|C|Cn*2&@[H/EPz}')","Pg6,HlI[#>1^[kx*m=g","PE}In#:/9dGtT9d~*L?","=J&woxsU@fYSu^<kg"])))) (nDo 0x200879bfe)))))))))
  ⟨⟨⟨⟨⟨q0,q2⟩,⟨q3,q4⟩⟩,⟨⟨q5,q6⟩,⟨q7,⟨q9,q10⟩⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q21,q22⟩⟩,⟨⟨q23,q24⟩,⟨q25,⟨q26,q27⟩⟩⟩⟩⟩,⟨⟨⟨⟨q29,q30⟩,⟨q31,q33⟩⟩,⟨⟨q37,q39⟩,⟨q42,⟨q44,q45⟩⟩⟩⟩,⟨⟨⟨q46,q49⟩,⟨av,⟨uiW,ukR⟩⟩⟩,⟨⟨uey,ao⟩,⟨am,⟨aq,ap⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem ab {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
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
 (q32:0<= -g\/0<=g-height)
 (q33:0<=height-g\/0<=g-2*height)
 (q35:0<=height-g\/0<=g-3*height\/0<=c-g)
 (q36:0<=c)
 (q37:0<=c-g+height)
 (q38:0<=height-64)
 (q39:0<=3*height-g\/0<=g-4*height)
 (q43:height<=4*stepD/\4*stepD<=height)
 (q44:0<=y+stepD+remT)
 (q46:0<=g-e-u-y\/0<=e+u+y-g-2*stepD)
 (q47:0<=g+2*stepD-e-u-y\/0<=e+u+y-g-4*stepD)
 (q48:0<= -1-(88552400*i-99711623*v+32565225*k+49841075*r-20724950*e-17857075*w-31702950*g+29116125*D+1074725*c+3449100*y))
 (ap:0<=(4)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(6))
 (b9:0<=(0)-(i)\/0<=(i)-(1))
 (uiW:0<=(0)-(remT)\/0<=(remT)-(1))
 (ukR:0<=(-1)-(D)\/0<=(D)-(0))
 (uey:0<=(-20)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(-16))
 (aC:0<=(2)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(4))
 (aQ:0<=(0)-(e)\/0<=(e)-(1))
 (b7:0<=(-20)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(-18))
 (aD:0<=(0)-(a-remA)\/0<=(a-remA)-(2))
 (aS:0<=(0)-(a)\/0<=(a)-(1))
 (aN:0<=(64)-(g)\/0<=(g)-(128))
 (uig:0<=(0)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(2))
 (aU:0<=(-3)-(2*k-w)\/0<=(2*k-w)-(-2))
 (aM:0<=(6)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(8))
 (aH:0<=(12)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(14))
 (aZ:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (am:0<=(10)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(12))
 (aB:0<=(6)-(r-k)\/0<=(r-k)-(7))
 (aX:0<=(128)-(g)\/0<=(g)-(192))
 (aL:0<=(0)-(remU)\/0<=(remU)-(1))
 (aG:0<=(-36)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(-32))
 (uj4:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (uju:0<=(8)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(10))
 (av:0<=(-36)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(-34))
 (ao:0<=(16)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(18))
 (aT:0<=(0)-(v)\/0<=(v)-(1))
 (aw:0<=(0)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(4))
 (aO:0<=(-2)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(0))
 (aP:0<=(-4)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(-2))
 (aF:0<=(-4)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(0))
 (aJ:0<=(-6)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(-4))
 (aK:0<=(-8)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(-4))
 (aq:0<=(-4)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(-2))
 (aY:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (aA:0<=(-2)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(0))
 (a_:0<=(0)-(3*k-2*g)\/0<=(3*k-2*g)-(1))
 (aI:0<=(-1)-(r-k)\/0<=(r-k)-(0))
 (aW:0<=(0)-(3*w-4*g)\/0<=(3*w-4*g)-(1))
 (aR:0<=(0)-(3*u-3*remU-4*g)\/0<=(3*u-3*remU-4*g)-(2))
 (aV:0<=(4)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(8)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNz
  (WD 26 (nG 0x834c24) (WD 35 (WD 38 (WD 39 (WD 40 (nIP 0x160110128d5625862128625b84aecfeb0c4292ae23069f) (WD 41 (WD 42 (nBI 0x221714946048616c49d7f8ac0a04cf) (WD 44 (nIP 0x1601101288d645b164884a7b84aeaff14c4292ae23069f) (WD 45 (nK 0x1c0ce0d61410b4854) (jI 525834 0x5804203765dbbbfcc1b16cbb44f4)))) (WD 43 (nIP 0x160110128a16c58961884a1896e12badfa4f13ae23069f) (WD 44 (nIP 0x160110128a16c58961884a7b84aeaff14c4292ae23069f) (WD 24 (WD 47 (WD 48 (jI 3634448 (n75 ["+8~YZNsF(P}2skTTT{u","ewndAuE*n4qW$ff)Y4F","Jt&3]i>jKA)(GBSuJ/6","7/u=:>o$jv>qF_y#5s&"])) (nIP 0x16015e285b1625862128625b84ae8fe08c4292ae22069f)) (jI 3413010 (n75 ["S<v&A^U/LTB1V)fm@V","v,GESTN~W;,%UG#&=*","IVE((1XAn[,TWJSljd","6Ss+m[4LH>dItb?v)P","k|FOsYn{o`d#|Oe"]))) (jI 4002834 (n75 ["rM1?2@G)VOEk/V]Har{\\","'[mGJ0G@ybkXwFyfQ&DI","sq5)%=wsQ,ihRt;Bv^Dq","O$Wr'1)w)Q&FX1k6ZN=k","nk5;28g:+@|{+Bjp"]))))))) (WD 43 (WD 40 (nFL 0xb00840491d6c2b0518541463461a6153adfc8b64da26069f) (WD 42 (nAq 0x462b28a85114144d11a451d6fc09054f) (WD 49 (nFL 0xb008404918ec4b32c446150518d1869854e87f2dda26069f) (WD 44 (nFL 0xb008404918ec4b32c44615151869854eafe8c327da26069f) (WD 50 (WD 47 (jI 524937 0x42a02353af908c508aa0a3) (nFL 0xb008404918ec4b32c650518d1869854e97e8cf27da26069f)) (jI 656653 0x5804404a235916c592238ba7f95a97ae23069f)))))) (WD 44 (WD 40 (nFL 0xb00840491d6c2b0518545461a6153abfa33d8722da26069f) (WD 42 (nAq 0x462b28a851145446914757e8993c04cf) (WD 47 (jI 3773714 (n75 [",xRD>bNO)?SPmB^x80","oB'JY5K[6#e}J=OLGI","&0}S/1(g'6j3_zj6rV","G=b?`]K|K^eJnOt;,s","l*c7b|.ki^9I[5]?"])) (nFL 0xb008404918ec4b32c65151869854e97e8ca8d722da26069f)))) (WD 47 (WD 48 (nSR (n75 ["CsJ*]L:sBI&dI8R~d","\\Ds?G{v%jFx:0bJb:","/^[F(8M5t,8Qc888B","j.$p6D]s2qu{V#(D=","l\\1\\[of|h?6j9<"])) (nFL 0xb0097463b12ccb1118541463461a6153a3f82722da24069f)) (jI 3413011 (n75 ["4<IfPl7yFxqs].V1;v8","1g.eN^l?iHZI;f9st@k","@{l^DlF|fOOx>BCo:wx","?B7@fmkQs>0FKM~Lbms","RHy<[Z=ozMN?zq/_"])))))) (WD 44 (WD 51 (WD 39 (WD 40 (nIP 0x160110128d5625862129ee12b9dfa5b13ac313ae23069f) (WD 42 (nBI 0x221714946049ec49cefa6c18ac04ef) (WD 20 (WD 47 (jI 3544338 (n75 ["l,T6_viUkAQ})tA,*<",")mqO0GMOrIZhJ\\dn}t","Sz_kc#D8[q3r,C&a]0","yBvg&+#H'Puc\\+iB*_","*.WgwOU)EZfeDl;'6,"])) (nIP 0x1601101288d645b16629ee12b9dfa4f12c5313ae23069f)) (nG 0x858828)))) (WD 47 (WD 48 (nSR (n75 ["CsJ*]L:sBI&dI8R~d","\\Ds?G{v%jFx:0bJb:","/^[F'*{E(46fd83L9","f`oRmy{/]Rmv0[Bx`",":}JrG5uYIoB9{l"])) (nFL 0xb0097463b12ccb1118545461a61539dfc8a03a38da24069f)) (jI 3413267 (n75 ["NCh|RmTd^?T<f[#8ZT8","iV0%v:tiaLf'a'39:e0","G?TJ)S%E)G;6FeQL3+:","'IH?3}Iu<Wa{sg{iw8:","lX6Jq~l,o?4S'vcYJ"])))) (WD 20 (WD 46 (WD 48 (jI 3630098 (n75 ["E,J%Uw,78\\{&MeItfU","|GK]M#3$(adeI2Whxs","~oa[5d0<Xt$^uudtCv","3evIH#lo]J'v'2TLy7","iQHwmg'YzqonHX"])) (WD 40 (jI 3679507 (n75 ["2T)|8Dk=GtI{_:c*G}u*","1Y,T\\hX8ouL)W<yc>_[u","%nkfYl1I+JX(Zz)NS>kq","@x_o[i/?qxplr5FFw<vA","XGwK(2eRIH>@95wBtIx"])) (WD 52 (WD 53 (WD 39 (nCQ 0x1e00733f0da7) (WD 54 (WD 55 JD (jI 398601 0x1a021543a11cafe09350b1f)) (WD 47 (WD 56 (nSR (n75 ["CsJ*]L:sBGbDnQ3^I","%+xw$\\HBEUn3=z:4w","=pFt>\\$5m=wsE;W9f","[d3zm>[(2Dt<:uB~6","#~eRz.]`brDemx"])) (nFL 0xb0097468b32c2b0518545461a615393f80f27a38da24069f)) (jI 3413267 (n75 ["NCh|RmTd^?Qd$0%eMyX","6rJbkm$V7P`xj?uFP/8","#\\4{Ay}D0]ltpKGm.Oq","MG=&7$W#z6]%'Gp.UeS","a^fI6nn@ILvWNj0Yi"]))))) (WD 58 (nDd 0x40d48ac52439bf8a4828f80b1f) (WD 54 (jI 656653 0x580578a16c589618ba3fa425480f18ae22069f) (WD 59 (WD 47 (nOM 0x20561520e4f9009a3432828f) (jI 656653 0x580578a16c5896e9fe50a4e00c4b18ae22069f)) (jI 4040209 (n75 ["\\9wl0_}p#Z7tDX7_th","9`UQ5}/3%Qq>+YXj^\\","SmHDtre0zgc=2.i3aK","T)y3iW,yI%I]~9Z_pu","X/LGQS+:168bHuvL7z"])))))) (WD 47 (WD 56 (jI 3634193 (n75 ["'@kIPrj,XWb$>+[Pu","nOrgp`q~9}yhm2&{s",">?Fpr%;Yas{px=p44","Q%7YB?6mo72g1/HO&","W_I9;3tWAM{AUq"])) (jI 3548435 (n75 ["MpGd0p)g#V?Wxkr2l7Eb","*^gTG.tN2)&3ORE6[8D]","n]7>'25)_]5AJOu2)*|_","CCzPy>}UH[UZU/k@UP$%","i^A%HxLk~2I_X,Cn"]))) (jI 3544339 (n75 ["2``O}/0{3Y<(.1Kpw8]{","$Xi86#MH52qii9#;gJjD","e*QZG2mA{_D7C2vEo~K*","{Q,x)0*WNm/Jv0#)G=*I","u@C4Z4I&c/$hz(H>"])))))) (jI 3413268 (n75 ["A1GN*hLLr4QK0E\\8kmh6","g_FRo7f&b}x>lY8;Qj^]","Y)$+[A6f/@wUpm~e8/4%","_3pVmd0uh=v2iNrrlOt]","e8>oo4kLM%ln6n)paP"]))) (nG 0x858828))) (WD 24 (WD 46 (WD 48 (jI 3630354 (n75 ["$xL6fFm3O\\#3w%2540","tP`#1Um.rCOUJnH{E@","6q>XfyH)pBXvOol@uZ","1>;k6DLAxkXvMjt=(%","^%#c}&[1R/3z<j"])) (WD 54 (WD 39 (WD 55 JD (nBW 0x680818b8472bf427609df)) (WD 60 (WD 41 (WD 61 (nCW 0x22e8067a9511285d689a4a389e4603c7) (jI 918802 0x1d8075d1a1dad180b88b851845951869845b89f8b093b846a35bb88e069f)) (jI 4089106 (n75 ["@hFpyM9CT<vg$7(8y","ag0&`Ts[Vu_|2$D<S","g)f3'_UKRA%CsJI/@","bP1\\6X$_r6{4r{s&;","1;T.$)&V4iZoW^cGg","6tmqN'HdOEv:{kJIp"]))) (WD 47 (WD 56 (nSR (n75 ["CsJ*]L:sBGbDnQ3^I","%+xw$\\HBEUn3=z:4w","=pFt?hR%]6y^D;[~?","x]I|r#e&]m]5Bi1<^","BLMDn%xfs3{>D+"])) (jI 804368 0x16008ba322c6582b028c15028c3460d3054e4ff007296c8934)) (jI 3413267 (n75 ["NCh|RmTd^?Qd$0%eMyX","6rJbkm$V7P`xj?uFP/8","#\\4{Ay}D0]luDpfZ_+1","x4TgiUG*;a5Imod0O1j",";'Ka*tt~.A1I(OxN%"]))))) (WD 47 (WD 56 (jI 3634193 (n75 ["'@kIPrj,XWb$>+[Pu","nOrgp`q~9}yhm2&{s",">?FprwXNaq8]*]0b3","z/xq\\63(UaWjTp#2I","iagcx+6oLB(QN$"])) (WD 62 (jI 4088851 (n75 ["[m<=5CEx`8FyDGAEr1","$Kt/oHhCbRb,Ht$0HQ",",RJI_a*C?9(0$]0Bh{","'bK`G<c?Y>Vi/h`C_V","<B'+oeli+N)w_L1tag","p[%uFK_st6XNR$SB+t"])) (jI 3544595 (n75 ["Kas].u1%b[n1amV[~Zng","<b#y|%i{PW(|pUCZ?][s","a_TF#R`X<dMP9[;Xe0or","%B>V*Oim7yz|nkft?kaJ","|{+s|_a#+8iK>/VXx"])))) (jI 3544339 (n75 ["2``O}/0{3Y<(.1Kpw8]{","$Xi86#MH52qii9#;gJjD","e*QZG2mA{_D<Nv=aTnLa","XXq}TC]OuiN3[|A4H4~d","4\\cn7`#>&vS}EHz~"]))))) (jI 3413012 (n75 ["(ZMM0s)SQdy)GkE3[gf2","`5D{9McJh8l50]X8a=/Y","EW.M#G/E)vU;#W~BZ$9T","ji8J;PCz/N]L8V/HsQQq",">GA]G=zxZs/UxyQe_"]))) (WD 46 (WD 63 (WD 48 (jI 3630354 (n75 ["$xL6fFm3O\\#3w%2540","tP`#1Um.rCOUJnH{E@","6q>XfyH)pBXvOol@uZ","+m$+<R##G.Em2ixV7m","bv,rm=In%~Nmh'"])) (jI 3679507 (n75 ["2T)|8Dk=GtI{_:c*G}u*","1Y,T\\hWtd*p:ajoxCh1`","$G}urE,no.:0l3lLaiK$","c3SZqeAgG>o`(yFbYVd(","#4FIto5ar9~0O?n*(Ia"]))) (jI 3679251 (n75 ["$@FgrmPl(?bw.6.V^FaP","OMu7`8$[Xb?kalCBM=H3","y0?Pq:d@7Vs1P3P$AwXQ","v5{@nOS/<6(xgY5<7C|X","phQ<|'17B3I5Z5Bod_55"]))) (jI 4002836 (n75 [">0K<Ny^Gao`e$3t#u6","KmE3XYTeXHR~:R8{o5","P*%>iDnnb\\g=NiW}uP","}K#'s22eB3/r~8:&Yt","W3c[+BVN8S&@f7)v?u","XOO$Z+0Cph9Wche|d"])))))) (WD 64 (WD 65 (WD 66 (WD 67 (WD 68 (WD 40 (WD 27 (jI 3819026 (n75 ["&Eu,=_Z`U]#DP|Gr0MFD","KPV}tp/x\\^rXJLm=T^,O","bEa6MSOQOr&W9wlgm3O}","dOg>rn)exm_a~f~w;S,h","'Y{mqH~4/^k^,f%Fw3"])) (WD 28 JE (WD 28 (WD 36 (jI 4089363 (n75 ["7V7kE[Est)=mVCO/(VA","\\E^ywLuhIO1dNPhdnbz","dUe0SOj2&b7h%)MULo@","tv<m0n/`P]W}\\Lw@66u","1c$g)xqLwpm=PLLw<h.","pwZ6`'&n'}@\\d/"])) (WD 32 (jI 3900435 (n75 ["%I@[]Ya1@aC]Oh`;2+>k","5od\\%YZ7f5$;\\WGy*\\z'","#J@<#?G~~;,yq'Tb.w+[","q8E%i{|8@oHeAq~9\\[P\\","Zd.cd?~OA8v2#[P^[^~"])) (jI 3818515 (n75 ["$3{2;E#HVI@IT7ef{H","Q$llO65cbIG.?J6p/5","/>*9lfw`['w+VVDGQ9","jdaoMPK`^]ah^c=:hm","^Kv.1^Svu`DJ3q~?).","%F(ABZB1Wh3^7"])))) (jI 4088851 (n75 ["[k1i>%:CgFA(<aY$F%","omgiV66[/o':A}|.|E","=L6CZc#`9[;PWWzVq9","Petf|itd+z8ixP'~zd","cq|XLlwmy3$&va)4z&",",kjxMCsC%1t)\\&wF6#"]))))) (WD 69 (nAq 0x44e92b291114144d11a451bcf93c082f) (WD 70 (nCW 0x22ea500cf5112851689a4a377f148437) (WD 44 (nK 0x1c1a4446141115858) (WD 39 (jI 525068 0x86b1406759048c5b24df78b4067e0277) (WD 27 (jI 4032017 (n75 ["8'/F*qfqN<Rergtqs4","<D<LGuv[Fz8QrAr|'P","~>mvhYxv[8Z@l^rf;B","@$AUXX:$?J/w7lR*[j",":gp}9:>+d0QgM.8wB"])) (WD 28 JE (WD 28 (WD 36 (nAh 0x32224c4340718120e1f208a) (WD 32 (jI 4031506 (n75 ["$:<YYT:tie[Ieq@woNk","[@'<oEQUR7^%e?dwuGD","cug?~Tv}Uv/HF)Y0(aR","ML&U#dR'G5P{zNHf8%I","RUJdsVcY?UN@<93K."])) (jI 4031506 (n75 ["sGb:nIj5p}sMoZ?FJi[",",cdZ4pu?}qj[RmRVEa}","fa5/FY~\\^io#)]u/_uZ","z&1\\w~zy]So2wOTcVgh","{D$52/NpAN1%^J~52"])))) (jI 3896721 (n75 ["//3[(~1Po&|[~@~u>","P$.&hRAq;91~V/{NG","/m1+Iqzb|n|_^e7_Z","y=,)hU}]`y|Af>dUG","{FUDx>Qwx,RZYW"])))))))))) (WD 41 (jI 398347 0x42daa8e0cb7df043017fa852f) (WD 27 (jI 3819026 (n75 ["&Eu,=_Z`U]#DP|Gr0MO|","D)0G5mA`k:NSSwoI;J>5","mv_(?mv(8D+Va0GDce{@","u?'NeiF)<ikr~FlX%8Ii",";&:>NK$.yw{)=<u}28"])) (WD 28 JE (WD 28 (WD 36 (jI 3954195 (n75 ["?Buf?)&BN+Sf}3K[U>","bkKT{7zl2.ivB>^5`g","%cJ<cl@KBp'eb&}0_L","^kB#Wqr4srnr+G|Hr|","zo^=s*d~P[bTHbx2'O","KzW'.#Db+B#&3cF#"])) (WD 32 (jI 3900435 (n75 ["%I@[]Ya1@aC]Oh`;2+>k","5px3Ch>J$5l\\#2vGq~<f",".@]xOfp~{P3B'2llLLB/","9VkA9B<?T/<K$ljc1|6R","8{mmU(/;(I(`W56v$(("])) (jI 3904531 (n75 ["'n@['4{5[b$?%TKHpnyJ","ANhYv}4Rw5n,5L,)xS%X","MUZB5G03kfJcdl=vbQo~","A~SdZ#a2;66,rO_5kajg","y0;.ZGf%Mo7Zdop1s:N"])))) (jI 4174867 (n75 ["%R,9$y?b[lHoCtdr#t","=/8FqkQyBr1{rPXytY",")[&53h#bfI%xd$+VjP","1G0jVS*8G~c#_ppOyp","~#0od5llSZyJUR5(X`","t]\\[k*=Z~:xF$Yx"]))))))) (WD 71 (WD 40 (nEM 0xc28704382a880441623b857c12) (nK 0x886442706b819850)) (WD 70 (WD 57 (jI 668940 0x46b42a0a2140ba34434851bbfe0e51a0e5f) (WD 68 (nCW 0x22e8067a9511285d689a4a377f0c8447) (nDf 0x85221ac6074ddfc0422a039f))) (WD 46 (WD 44 (jI 533386 0x11452cb074ddf8c14053c4167) (WD 39 (nOV 0x452c50455c4375e2c14067c413f) (WD 27 (jI 3769746 (n75 ["`'))e.eK;4fmf~la6E","/UWN=J'rYWD|SvD/W<","z*7Cf)xg:DNZi<d=j0","Yo#8:u[7y2&Zu3/Kld","WYCli+XetU\\7N;"])) (WD 28 JF (WD 28 (WD 36 (nAh 0x32224c43c09070f901c2086) (WD 32 (jI 3904404 (n75 ["%/t#m_VO0SWYBls~}@/w","PWGK=633+@u[[X*A1]S<","5:%R\\TiM{}E?t[RYb;uK","Bnrf*6Q5W|=evr_++Mdo","wtHp7mGr9TO7J9|un]Yv"])) (jI 3769236 (n75 ["$FIvpf:R9}TF>@Wzl\\H","M))HhKs)i?#i2U)F<2%","}@wFc}3m=SpVi7UM/KN","1a1kb^@H~AQ1J`B_sYH",".(++GE,}T$[|v<O^Yh6"])))) (jI 3900306 (n75 ["cJ8,vSG_IF;HLYxJU8","G}'jZkISt~<&IyVKJ7","a1%\\LJp6dT:sPgyPWb","3^M2|Wt&g~b_(_]Q$`","jhwaR~$SPLI#)c?"]))))))) (nN5 0x50741f81c031c1ff4965c))))) (WD 71 (WD 44 (nID 0x1a038065c1ff14ad8) (WD 70 (nHt 0x28b2286703f096080f) (WD 24 (WD 57 (WD 27 (jI 3810576 (n75 ["$tR\\w<9Y2~W>RoRP#]","yhxSQ.`s0s/zqv.CQ=",";AN&z;Z=B+<&G:WSE&","3B>%Hmf61a5*ZCp^#}","Gj;IpY^^Kqvv@]"])) (WD 28 JE (WD 28 (WD 36 (jI 4179217 (n75 ["75<XXWnAzxb#hKkInow","zo=4lU.\\vOg~G'<'I\\e","nfz0>MXNiB7LlDD?YjO","1TXlto,&pO1(^:.5?(c","Fi8,W:]9+9)gH\\D4"])) (WD 32 (jI 3900689 (n75 ["9?`K0E_Av$/91}&U%b","ir~R0hdD^e]Gy`aBR?","m4(^Dkc1=dWO'~=A99","s{(UF@JTCRPNNL;nnS","SP^1[Ck#rjHBlP]"])) (jI 3892497 (n75 ["%[by*WAcX`~`E=v`1m","SES5y</*s|cw03RhYh","yP\\OW0Y.un]7oXA`<'","C=9P<`y+R*7t.a1d<f","(k6#:bn/sho_|]1"])))) (jI 4166929 (n75 ["%H6as8ya.[O)}Eo:.%w","rnz4z7]JGxFl%0\\OvpM","2oXwZCt]4Fah5@s(Gma","D>qEBz[\\L#)[k2g~C,V","?1&$%iZ1\\P/?WiYd"]))))) (nK 0x1c2244061c9109858)) (nEM 0xe0960c382a880c4770af844882)))) (WD 46 (WD 70 (WD 27 (jI 3544464 (n75 ["}yn|ms?d:h?=VfB?mrX7",",x'iEn)J:~&eHE+m>>^$","pK2)cwakeW>]/wunZ&Tw","mzq/h+vjZN=rz$HvB&"])) (WD 28 JE (WD 28 (WD 36 (jI 3950098 (n75 ["m3k1@eEL58=0*Sg*AORN","3bUhp4bdjG`:MA0n,_\\U","^:nggNih[kbfPW/|iuND","*D#qJ2Hj~Z~OnK3gqtUN","l[1e`/;~l,;7ko@$(c7&"])) (WD 32 (jI 3630225 (n75 ["%OiXaEO,Pc_c37|8`","7bkb+kf*x+c`,l\\Qc","2F&Kpo\\((8~C{(e7#","fWNx`#$.GqB3,_DQh","rjp^QhiE)vHFE"])) (jI 3630098 (n75 ["(6FB;ycF=evryp:{DT","KMQ@t}O00R{4#q@z{$","L/{rh+1IDvf2Ek{W/c","~p%+(G4Hj&#SlHMXGI","q=PZ(6IR8v#ss;"])))) (jI 3904531 (n75 [")Y&t$${Xt$*^|{2/+t+{","C.$&D$U)0~>rF'/}76/^","EaioyZ9F1[0MycnNx3jJ","ySUR8ozWJ/#~<GbnBl:I","E0W8@<EpKjp<=L#RV~;"]))))) (WD 27 (jI 3679634 (n75 ["23)Yt2F3PlzWHrC,Gat","h/<[uh<Tgh*impZHY_/","M>Owz_c'&5RMT?2\\WrT","zFmftnhx>t0@{WdtGFW","sgG'Tj'[ShjRgC~U"])) (WD 28 JE (WD 28 (WD 36 (jI 3950098 (n75 ["m3k1@eEL58=0*Sg*AORN","3bUhp4bdjG`:MA0n,_\\U","^:nggNih[kbfPW/|iuND","*D#qJ2Hj~Z~OnK3gtI'@","uam<615WD_gH|1HOdDP4"])) (WD 32 (jI 3773587 (n75 ["2H92pKPPl5,5ZfNjSC2","7?DaCgWBn92|%s>.r&`","@tC]pIGtQ{}0%I=4)5U","5T|1KGyTJkjM]t|*<5C","Od6?{>OOoXbTZ5/iy?"])) (jI 3773458 (n75 [":I/;sb?l4p{IeV.L(c","h/w;`>8u%rC~}UJ~4M","#<`y77M8G9`%J5>\\m4","v^6>E_Qc++5Ln'<di*","5q'Tp^6B?Zx3Q(SG"])))) (jI 4039699 (n75 ["$}/mRz;<r*xT@;2_^","'dR&kon.8d>`2{NNx","{.89F&I?CPF0Ic3+c","pfUAC7OaAClG&i0'.","'_'S+&jqc]vggQPy6","N[KOg0h}gz,kxHv4"])))))) (nN5 0x50741f81c031c1ff4965c)))) (WD 72 (WD 67 (WD 66 (WD 71 (WD 20 (WD 27 (jI 3810833 (n75 ["*,x2D<id#P(&XO]>X}|","\\=:F4[J~+^]+[WT];+`","eq:80IdW#mz}DV.b5gc","khO`AmHcF;3&4+s(~\\V","UGA,:,VBz^r*8p]q"])) (WD 28 JE (WD 28 (WD 36 (jI 3946002 (n75 ["EHJajJ|HfNS?=D7p~>Uf",")fp[ds?2`([q'iR]V~el","{[@QB51+g9v@ht0U{sp~","=bGw9zCk`GTb>Eo)V)9z","HcOo50>7Uu%x|D9#RfLR"])) (WD 32 (jI 3900946 (n75 ["$iD|@2bB$Wp#zg&ZwG;","@6vPX50h\\=gyaj9apz$","pKOj@2}KC6AsE:.^qUi","<{hn,#&p9h5E8i5DK>K","u7;+&rs0U6.}=k\\Eey"])) (jI 3892498 (n75 ["&Va)*[oy0l[%H'+)Y>U","C@^1fOgZOv%8;~mFs35","ArYQwUdT6C%P3JC@vq{","\\ic0Lt[ZJ,Jhgn]0L=B","jf%d?4gUV@v5qufI9e"])))) (jI 4167186 (n75 ["$26)iL(Be6XlZsB#xie}","x?UOV;`A8r>tTT/v`w<0","+v7P^zrD5.o+(n0oD|U;","b_Yl8T@)GfgiwL94BIh[","Fg/.n{+{Gn.kclf4.~"]))))) (WD 24 (WD 28 (jI 3544337 (n75 ["5\\~jgIOP94Ji_~07p0","uhbceD/<2|?fAO+)YK",",%FCtZ&Qq|)hO2P\\j2","sJl?fEkK$YT(k$O#d8","=3:)[?CEQ<QQ^cS"])) (WD 28 (WD 36 (jI 3896850 (n75 ["&PXLg[9FUXq(xY4hQgj","iC5*1w.7<QoN@QR_s~q","87ZDElnG60&H9zwH^Xn","EB$GdSAiV+HS#5dLTyh","23XtC_ZyLlNeF<`HqT"])) (WD 32 (jI 3896850 (n75 ["'|VRe^DUp|*<Ra00Z7~","v,8]zZ\\sky^b0F`L,8x","jK7pvgX0hP^Hv\\fi;Yt",";'2S|Gcp(1y.Pjqx7Tk","K$'^on^')f9.7+BTn"])) (jI 3626514 (n75 ["%7tI(<Pm%X7RaeO%(L","q[]}`jo4[EOXB2d_>\\","6sc42R3Y9E$MW>0'f6","quF_X@6ck%S`'sxY6%","Ql_U1XToAX>|zr`,"])))) (jI 3896594 (n75 ["$AHgNufRWo(?eXJG7wN","MgWX0}gWk}[8^]I[$6:","`|]kQLmxK?HTaczKotZ","+,2l/ExSYZI<I2t2DBo","yek7>jNx8bndCb%Wh%"])))) (WD 28 (jI 3761169 (n75 ["6oS*VhOS?cn}J@.@{","p>)0GsWlg2pFdb4@/","X0kOkgHF3Kv1p>0<z","><&c5eV=cS,[D@_H#",",L+PV&ohsMGa3&9jp"])) (WD 28 (WD 36 (jI 4032018 (n75 ["rms4tcEXX'ny7_Vy$eg","[mqHJ/&rkD\\i`+&D|2}","LPJ):cZ(Iw/GhTlIiI+","@GCW~0{Rx2Y:1+vo(,C","Lq`Zk{q/G.MFSU3<~c4"])) (WD 32 (jI 4027922 (n75 ["%Mpz_|Xg#[HW6Cg`y=?","17?=f+G0KO8E$@n'|gk","8,>H~F|$1MSxTv6QhJb","PI(_oekc_(/bgdGSmVD","N>_|'3qeu`\\ot3m&A1r"])) (jI 3761682 (n75 ["\\/dLt.c>?Qt>#[C`a1","/'`g(2#cq=8GwZQhj2","b&$k|4Nf{D`:/ka[w8","X02e;]x4}'$|_&8]wc","4Dx1qj@_,?TI3mqFa"])))) (jI 4027410 (n75 ["O[CP5)2u7=Msgx?@r/R","&m@z#M7Ei9^vw+:`MIM","uDut&CiG>r18(V@VNBB","AuN>BMb3'MC~k5<viS7","~f{>oX@c<5G#3+jiH@"])))))) (WD 44 (WD 27 (jI 3548689 (n75 [".B'+\\d&RrD8(.6TA;^","t%u?m\\4knS{6\\*WrNe","+1h^mi\\)`o:^}@_0yp","oZ%*20<BJ;#*PY}^p}",";&G7ZOL3aW/MUu}"])) (WD 28 JE (WD 28 (WD 36 (jI 3819027 (n75 ["VvbFN~J_Z,h'Pediq#","BdLe2O5WDzyXvaoHGJ","4rtt}pF.AwxOp2%3w<","5AJAhh8|YrC,.1QiAX","&ANQ<d.AzdSsB;Xw`6","=%se=;GYx\\kk8"])) (WD 32 (jI 3638546 (n75 ["9)oF&+VIsiw03>D1,=","KJID3O<kz8Td'.4Og*","NthW,['x|6j+%YTsg)","+>:OEvEg:p]SiLT%g;","j)#+y3~ip|1n}Nkpq"])) (WD 69 (jI 3548435 (n75 ["){jik>])MTUE$_|I|sr'","FN%Q'hAA<_|#?oQ{H1P{","c11>rh*St?:Q$M|xnjg>","o[1)2IZ9j(Dje73?nY*O","_0U5'+&P_`J_d))[&y"])) (jI 3630355 (n75 ["29:OZL.kOh#SOQ]I'z&","ywgwe)/,TSC$QS'k:W^","Ne4=BMk#OZn+q__vB$i","GD16'P@jo3&lIxju&'}","SW8ipn$aO>PI:7M8zo"]))))) (nSS (n75 ["$4Q7FGna$Z*F;M/T0)9","T&V2uB[z%%wC+@=TWp)","kw#|U<b%:xJ(dT:p%He","ZKlJW56}YBOf0DjC3AS","v0+Ti$khbz\\]f.NlN]"]))))) (WD 24 (WD 27 (jI 3900945 (n75 ["$k,UAy..d4x`Z4{c\\A","Zl8sU:)Lmr3fl^076K","oC~k1*Y[[KWmifIbFp","qKN`k>a{1>HLPjHN%K","a+TDZ],NZ'ly8bbU"])) (WD 28 JF (WD 28 (WD 36 (jI 3954195 (n75 ["H{0}{{k5{YjwH+o,vq","s||&I(X{)V@TnLjk(f","9glaFAx:g]ycQjrK?v","U^R^B_/(wxiPD4#P@h","R.T#oVPn>OE4)*T;C=","k`7#<I@QOXhT.tFB"])) (WD 32 (nSS (n75 ["'v=\\InLB&=FmdZ+x]|F","6VbCI?pn)P\\S/7d%s/K","$X$H@arMhy``.>2Fh:Y","H/nulxtm;O*uV_H$agw","6}j,Ivzqd]i5_<wOm"])) (jI 3900946 (n75 ["[]CY>g;~YqZX<.MCGfN","Xu*EA+;1\\tkkiLD>?<Q","~a$n<O)2V_mEy3?l)Va","A[1sP#MBQv`AR)G_NQp","'c5*b+V0i2toShL<"])))) (jI 3634706 (n75 [".j(g'1m9wV+y\\Me3lb","*>[oi,acXpK=/d]a2u","zxmqNCaOFW^dhj$U*Y","R)pcxBrU;ME3;peg@f","H&^NY.$4_yX4]\\vF"]))))) (WD 27 (jI 3282194 (n75 ["+rI&Z(LdN<mNt__]):","uh'I}[i4.>1|@CXm|C","sz0`fvIr1KXLPcys&/","035QE4J#XOFZJE22Oz","{sPY75(omq(Uv\\p"])) (WD 28 JF (WD 28 (WD 36 (jI 3548435 (n75 ["MpGd0p/%16q9Tdh@=wx5","oLsiI.(S]Pv)MjWbAL%`","sV,1Fx@btompn#LrB9>s","$teVJ4ky?1nHl_41v'W;","N&:m@llMoH_+S<>]"])) (WD 32 (jI 3634707 (n75 ["&Q=Sr3&u(/z.9n~UEK@","LA\\/09Q8oQoS2+@`#O+","bRsM;5~Qo&'mmJ>d]q$","tf%V\\L(pK't5t'hw<Hs","JY3LpEJK,4OG0jK.|K"])) (jI 3352083 (n75 ["'P\\F'f28Q?;D;s8S%m","}`$heNWuiHTS_kLI%n","uhmPj1{PMo'#);nG}*","jsZ|<`/qn<9L*u]?9=","<91aK|:b]B8tQ_Ln"])))) (jI 3634195 (n75 ["3Q\\b}ZloktNn]{4{]lT","lO|9iU'ecZ>Q|($0E*Q","[;9P^A$=n:}2DStpn)J","n~uJ1ko&6+^7jT^\\<\\I","oa)rj=T@(UNL;#K:6"])))))))) (WD 49 (WD 27 (jI 3819026 (n75 ["&Eu,=_Z`U]#DP|Gr0MPY","zt%yxHz_selREgNdi\\Om","lNHcNq@$~4Il?WE0^A%x","5)U\\STa$b~`5oDZ'FeK>","kl6/X*tcpwL~s\\xaNj"])) (WD 28 JE (WD 28 (WD 36 (jI 3954195 (n75 ["?Buf?)&BN+Sf}3K[U>","bkKT{7zl2.ivB>^5`g","%cJ<cl@KBp'eb&}0_L","^kB#Wqr4srnr+G|Hr|","zo^=s*d~P\\WNAaB:%X","tCMZmxQn41p3=0{)"])) (WD 32 (jI 3818771 (n75 ["&>10Zvl|bfiuA$#mcS","<#SV)=O&jzU@FM^7ra","=,l6W^/SU<E`=<NJaU",".hs0&qWr/R_{3dVQ`r","oT/A:=z&#N<cDLY+s2","mJst=F9Cx*(7X,"])) (WD 41 (nP 0x30a5c0ae112219109c16) (jI 3904787 (n75 ["1I'Y&R:bc$#pkt:|s:ME","P9W1z0;ps3J8m4|zs>k%","cX4bXyZ&bPU,{LBx)rTZ","z&<]v4@f&9mAVK2+JHmy","'V,[TY[~c)Q.0/Z|~[Lu"]))))) (jI 4036114 (n75 ["$^Xe)@SHWOOkzV9C4EVC","AZs#pk[p+e@B%*Qf^}+2","bLbBcSCx(3ID/oc1eWmV","Bw[Ul7xX)E5j@^Bkt3kK","~czJrmI'G`N{h|WoO"]))))) (WD 27 (jI 3954065 (n75 ["Ks1r]^vsJC_c`QND[x7","ae5TEJTmoL_Cx(40Dk:","u|z'x|Z$;4zv&`mH}&5","hSlV4Ij;k8LxEoV]n(x","olO'2_r:.v,|W|\\="])) (WD 28 JE (WD 28 (WD 36 (jI 4089362 (n75 ["Z8JEKfN.x)6(hcY25t","1Qu'otd0DsCCWo+_*4","yFC)X3?KPw5Aoxt]:/","OQfqIf3pmYVR|%ivR^","L8c?`X^.Qss(oE\\nWX","9g+@g:s(KvS7q"])) (WD 32 (jI 3953810 (n75 ["q:kr8jNw``J;&Bdt|lun","mJ:cwLm$8z;.3eHhIj#T","^2'+PM%Sv8<:R+On[')*","4d&vXQP_FCx6xiHR,&CN","BaU242JfVIBfaYR;e`"])) (jI 3953810 (n75 ["q;#8EX355Y2H^MXJwj>?","'F`^N(}&kv?f'FK\\w2=M",">av`8Wf#{FE<lnM6DN}.","Qyd0$r3Z#js?SVi~CEax","CX\\.S%${#DtdaWd@_p"])))) (jI 3954066 (n75 ["'nhss^c,WJ~r_Or[u|KK","l;O5wym_Ck&NfMQku}&h","eHRh{ZIJNe',4O}mGgN4","/%1N{FXBZ@ta@dZx}x9$","=HSR~'E04Iw%~WEv.O"]))))))) (WD 57 (WD 27 (jI 3905041 (n75 ["$eH:Yw2tlRj8Pp2>2:","_Z_65:[6j}_)VRDn7E","'gXU0&HB6aR0STNNql","{e9kL~}:=uiW=$244=","Qyr'&NxTuvdLk&RKy"])) (WD 28 JE (WD 28 (WD 36 (nAh 0x32226048407070fa621a086) (WD 32 (jI 3953810 (n75 ["qDbSv{nU{IctTLc]cy9I","wOGMH^rw=itr@iFa~W7R",")A/Lu?xv@q$ttNiO?\\Y}","~PFZMttUsse;S)Y^,/Uo","b6AOW`X7}JcXOC;Ud)"])) (jI 3953938 (n75 [">u,Rs`WOexhIsonzE",",{Ynh|$@'lUn}o\\62","f?|DMmd0YXt~$Y'My","i,iDmj4]K+&BE3({w","QnGD*guWBK4dZ@`z0","iV)p3;P6X&q9knNR"])))) (jI 4040082 (n75 ["7e2xr$&\\<Z1cDVI64X5",")O<Mb5)^N|Sa{rw(V8*","E2D~+f$&?k7elFig0)j",".nKh^n*C?~#XeCmT,%M","K+AVfw~]WzH,44q&S."]))))) (WD 66 (WD 20 (WD 46 (WD 44 (nK 0x18584427083834886) (WD 27 (jI 3638674 (n75 ["9C?hQu_sDixtzfhpq","\\WFb$SJn^TO:7&bU^","q4UnouOF*50./gI4L",")DEI84SZ$q2IM:S6=","11u2|7u|nD]hCfsXy"])) (WD 28 JE (WD 28 (WD 36 JG (WD 32 (jI 3638675 (n75 ["&b8Qs5y0L[SG<(=`b,","Nsw2CY4?,Ma,wN;K.C","0jyfe:5}s=BkLk#2}9",")@f6lC)uebex<T6:2c","2^vsh/yY`Ec;>\\Qoqs"])) (jI 3630609 (n75 ["zD]u]_J*cY\\`KT{J\\","o4heRD0s)evuYxOhJ","}<\\FIgoQxnb7HWh%=",")l&,'HWiN#M9#/s6&","x=V]tyD;m#+H|"])))) (jI 3765650 (n75 ["&oA$Vh)Em7;9q2)JXh","OH`~<=W;R{V>w`Ai9[","$.Ff1]_Y}5&/$#=$jk",")Lvew[r&wwW8jtA:)c","*/Kc>}^`rzJ@V@="])))))) (WD 27 (jI 3413522 (n75 ["'EIueZw:u@~2VFhL2i","i]%iYX)/|~<}\\L$TAO","`@A+b*O2t)KIRl}pMe","4`{2#(?m<9qX;2i.fR","e\\w3.yMt]BkTZ4}xb"])) (WD 28 JF (WD 28 (WD 36 JH (WD 32 (jI 3765524 (n75 ["Jw[tCD@jG]0Lt6c0V","tt6=vCR{S4j6pN];>","KQ<}wf2J/D`%PrgKc",")M+i26:UBpr^znlqW","VcBMW;PgL:wiuQN4|","Y+aSHr#x,oHZ=[#p"])) (jI 3491092 (n75 ["%0.gVS^8IG,Md}T@U_nt","P#:avti?sP*$`|vt$Yy6","vi#_KU@j/HL$QN827'b$","0~,TZQy4./|~kVzmRZ@?","9*2Q/3Xhv$JN\\|v5"])))) (jI 3765780 (n75 ["26#n^$=wNBdnJm*Zp","{EVz<j0[[{<`8r%bV","/=ue#b\\q>}AG2_P.4","vm=cgYC~X,tZ69227","Wp1kez7bk+g8F*g<>","'V~vMKqu>.:{3P9#"])))))) (WD 24 (WD 46 (WD 27 (jI 3638674 (n75 ["9C?hQu_sDixtzfhpq","\\WFb$SJn^TO:7&bU^","q4UnouOF*50./gI4L",")DEI84SZ$q2IM;$R}","mmk~IV6}\\~[Phzf=y"])) (WD 28 JE (WD 28 (WD 36 JG (WD 32 (jI 3638675 (n75 ["&b8Qs5y0L[SG<(=`b,","Nsw2CY4?,Ma,wN;K.C","0jyfe:5}s=BkLk#2}9",")@f6lC)uebex<T6:Zv","A)xkKCarxn7_+]M6mP"])) (jI 3630353 (n75 ["CSGq+WBV~,nm&fe9n","'WGS/~81oR?aolc{?","D?oh5YEUDYeDp:$SB","Y,1{CQt8n4|$=t;hf",";i:4D8~FNZtm?Z"])))) (jI 3765138 (n75 ["QQiilZVEKDXn,3QJNq","=cib]<z=?t5+_p/fv7","w9vi9`9Gj#C{t[q7B/","D1og)^;hzM/4[MTg9t","F2C?2cP/{)b{\\{"]))))) (WD 27 (jI 3413522 (n75 ["'EIueZw:u@~2VFhL2i","i]%iYX)/|~<}\\L$TAO","`@A+b*O2t)KIRl}pMe","4`{2#(?m<9qX;2i.fR","e\\w3.yMt]BkTZ4}xb"])) (WD 28 JE (WD 28 (WD 36 JI (WD 32 (jI 3765524 (n75 ["Jw[tCD@jG]0Lt6c0V","tt6=vCR{S4j6pN];>","KQ<}wf2J/D`%PrgKc",")M+i26:UBpr^znlqW","VcBMW;PgL:wiuQN4|","Y+aSHr#x,oHZ=[#p"])) (jI 3491092 (n75 ["%0.gVS^8IG,Md}T@U_nt","P#:avti?sP*$`|vt$Yy6","vi#_KU@j/HL$QN827'b$","0~,TZQy4./|~kVzmRZ@?","9*2Q/3Xhv$JN\\|v5"])))) (jI 3765780 (n75 ["26#n^$=wNBdnJm*Zp","{EVz<j0[[{<`8r%bV","/=ue#b\\q>}AG2_P.4","vm=cgYC~X,tZ69227","Wp1kez7bk+g8F*g<>","'V~vMKqu>.:{3P9#"])))))) (WD 46 (WD 73 (WD 27 (jI 3909137 (n75 ["$eE1N;G/m@RvIQY&+:","+)Rqs[`}k,U2XodyYF","aJCI5$Lz@QT46jQ8?,","V6GhLcw*ZWPQo8MUTj","3M'bc*AL$7*3*e}Bz"])) (WD 28 JE (WD 28 (WD 36 (nAh 0x32224c43407181210431c3e) (WD 32 (jI 3909138 (n75 ["%E=~4xD={pjYBKnB^r;","1?m3<WPP5][c^.2L|[?","2Rit`hIQ@DH180?Vn;Z","{'w;y042mt)\\RDv?8Yf","UdtIvema+nos;aj?#U"])) (jI 3900690 (n75 ["'gC7QwM>|P.3^,F%iz/","\\[o?^_W1j\\,fNrjV{4*","zj(6fs4U<x;ZFU~x+/'","ER8z.Uwvb*w:}0eH<S8","_*?kuM$BLuat%brF@E"])))) (nSS (n75 ["$4Q7FGna$Z*F;M/T0'(","HGB6UHTkCUTcl=<@/|o","2fOvWc<G}s<fv1P9,,?","yyiG?wIPqV'q_%*P{#C","((+jH<.Q4CZd7P8Fdk"]))))) (WD 49 (WD 68 (nO 0x482110485ade7f04894e2b0) (WD 40 (nNc 0x30d429d4) (nK 0x1c0cc282219109c1a))) (WD 68 (WD 27 (jI 3950097 (n75 ["&AbxOc'}y[DL;$%r7v$","qWQYfAz`M>II|J3I5uw","c@QV;[tX4ru~P~F0~vx","B<m0P1oKoR1,4U1]]96","HK{X9kEB'fW?2Wk/(#T"])) (WD 28 JE (WD 28 (WD 36 (nAh 0x32226048407070f90434c43) (WD 32 (jI 4036115 (n75 ["&7genH?dJVLN2a(W`","kS8v*Q:+lP+Mglwm4","bLt5iAg(@V9BN1Q`G","mGH^bOP9B,[at5w_\\","&%b@(o|_J<)vydi~R","S/\\MxW}3vz*xm9w/"])) (jI 4036115 (n75 ["&7nMmra=80T(tOonJ","b{o'w[,UNC&+%$Mlo","I)1</3YQY*^h'VPnG","8Tt5=w8vqemYU#19+","*CG]7~xm_xqRRBX~(","s)tm?q{aV(.6>BD$"])))) (jI 4040211 (n75 ["&DJnJa^vm91?~29;m","A['4q)mO1WaY.YS~?","ux1^h4Qahd3qCP$I?","gtTZd~~L*T/:i7xce","Ps4Bg%b]}(`?gZu(w","2:BU<Y/^*=tA0oHW"]))))) (WD 27 (jI 3679632 (n75 ["%k3;9hmnw.Ib2R.{f","7|bKq3Er$}'PjBu/&","]02yQ@%)6BTJBF,(g","^IOOe9iYL`,5:Mk~;",")EGWtAZ)1UThbD"])) (WD 28 JE (WD 28 (WD 36 (nAh 0x10434c43407191130241c3e) (WD 32 (jI 4035986 (n75 ["1KDj+#SiJ}bq*=%EbH7","BSBZ>?Erq.i20e9A%Y^","\\LzAH=}@j:Sqh[,:e(+","tgR\\`8$IH[7:#o00>67","[R(i@f^YkPZ9)$Gw^"])) (jI 3761554 (n75 ["yhAEL)_0*@.s}[I.Z1",")3pppG++`D~K=imv7`","k$n^yLv5YZha;UCcyl","EvKjdVL^>j4Q(x\\'6/","gyb@#TvS:2'$[Fe?"])))) (jI 3765650 (n75 ["$CP6Upy9tgj3b/zCMo","ToWvyX}a6Z>_m)kb/s","T3#9{4@%z#Ww'qKN*6","x5N@b$<.BBXtf9Z|VW","l|w#+N196/=B7`n]"])))))))) (WD 27 (jI 3413522 (n75 ["'EIueZw:u@~2VFhL2i","i]%iYX)/|~<}\\L$TAO","`@A+b*O2t)KIRl}pMe","4`{2#(?m<9qX;2i.fR","e\\w3.yMt]BkTZ4}xb"])) (WD 28 JF (WD 28 (WD 36 JH (WD 32 (jI 3765524 (n75 ["Jw[tCD@jG]0Lt6c0V","tt6=vCR{S4j6pN];>","KQ<}wf2J/D`%PrgKc",")M+i26:UBpr^znlqW","VcBMW;PgL:wiuQN4|","Y+aSHr#x,oHZ=[#p"])) (jI 3491092 (n75 ["%0.gVS^8IG,Md}T@U_nt","P#:avti?sP*$`|vt$Yy6","vi#_KU@j/HL$QN827'b$","0~,TZQy4./|~kVzmRZ@?","9*2Q/3Xhv$JN\\|v5"])))) (jI 3765780 (n75 ["26#n^$=wNBdnJm*Zp","{EVz<j0[[{<`8r%bV","/=ue#b\\q>}AG2_P.4","vm=cgYC~X,tZ69227","Wp1kez7bk+g8F*g<>","'V~vMKqu>.:{3P9#"])))))))) (WD 74 (WD 27 (jI 4036113 (n75 ["7Bvu8anT4}@8nw|w~?","1@Q7Am=HF0B~1*@wXe",">*_<Tar}F,I37KV8(y","f<~<d_cd<yo`i:J?92","1P1g[;)z<B{BfuavCF"])) (WD 28 JE (WD 28 (WD 36 JI (WD 32 (jI 4031762 (n75 ["o968Y<Y{Dm69^sV.Fop)","1EJeX[*Sw0F@X+4fv*UB","6Q:K?_A*l^~S~w5d#Cw]","rH\\/6]b{3Lvz8SBP3F()","V9)_;zgUlh'?qth9"])) (jI 4031763 (n75 ["6D:M,0r}A4{&^.xB.'RU",">x`gDL;GFtDWDGGFM2o:","SAZ5HK&ZOqEO>3~HH_M3","n`&eWXJcK{W4{I<{40v4","%F7LzO<rdW~c]k16L9Z?"])))) (jI 4036115 (n75 [">$Uj6kU/>M29{wDGv<kh",")fm|#2?h|.@cF\\|A+f@X","2Q2/1n9$#UV64uf}yG2n","lD&S4Hb}Gg;3$O)$rc+%","]2Y{I99Gw:4Y/{iz0<T"]))))) (WD 46 (WD 53 (WD 39 (nAs 0xc04901984e21a8c0e) (WD 27 (jI 3679632 (n75 ["%k3;9hmnw.Ib2R.{f","7|bKq3Er$}'PjBu/&","]02yQ@%)60lkem(=.","auLM;,>]:M:skU;3E","JE^MAiV7\\YK1$y"])) (WD 28 JF (WD 28 (WD 36 (nAh 0x10434c43c09070fb2222038) (WD 32 (jI 4035474 (n75 ["$cP>d%kY7#NNe^,LwD1","P[PW~*OTf)d\\|bfr]'Z","l.OIe1r73C^,2NhAuk^",">cnVfOv\\p4Lo0qG%<&Q","1`rS^BI,8C(d)3r,S"])) (jI 3761042 (n75 ["/(4`B?kzLAKnMjvF2C","5s?Q~&#\\J8SQ1U|'=|","&a;XvJ/m].)7;m^n:*","J8m(2H7azBoy[%zhd9","uE4srm=Wh7Gw1==1"])))) (jI 3765138 (n75 ["4#+TUT4dhpMX(8N=at","qc5\\k[AM^{(9z,?5ke","2mwZImc:\\6JOT:Fi%~",";*$SoO%ff<R0NeeZj>","y'c\\5(%3p'^p\\+e"])))))) (WD 49 (WD 47 (jI 394376 0x8a846ffe388461482ff) (WD 44 (nDc 0x106b8a8ae13c412f93a1c2f058f) (nK 0x1c2244061cb0b0884))) (WD 20 (WD 27 (jI 3544464 (n75 ["}yn|ms?d:hQ<yF<y:{tf","sUxo$T(Sl/'={:Z(y\\UP","@L1'bOD8<DXf\\n86'+r;","mzI|;/X>^Ra=Jr2@K["])) (WD 28 JE (WD 28 (WD 36 JI (WD 32 (jI 3896722 (n75 ["8>~Q(z`$aZAEgqfVc+","K2Kcv3>0.|?9M.<YIS","E^~ee=#%8<EhN:~XVL",")PKiLTizp~{'GTBWhy","mqL6p4#*6N.E=;Ko3"])) (jI 3626386 (n75 ["*?,l;3p3G2u|Q0>j#",",\\;EpJE:M%.+vP+|%","U(u<DYGAveAM.PMb7","LC~w,VT3=2@(lxUu%","&TwI}[HR&%MnenuH"])))) (jI 3896722 (n75 ["B>ZoJlQFY68;z>yz+'",">S\\2&00{)o.AirL&QQ","k&<mN:)VfQ>38y~<~o","x\\0FnE|1/:3vC{a_3v","uchY[*#[ahtVyz6WC"]))))) (nKC 0x1061c48dffe3888e0acd4)))) (WD 27 (jI 3548691 (n75 ["r>oI,)965E#}F'5IQ}Q@","#jviEI28Nb1?^[Z2fD_|","|%1^1}mG?>xeIWxRGj<8","(Ql*.)FC+&sQ#U~\\OS8^","sx(KZlIBZS,>W%A9J"])) (WD 28 JE (WD 28 (WD 36 (nAh 0x1043604840719110e1f4c43) (WD 32 (jI 3634452 (n75 ["KC+>M8]{)kj^|t^_YT?h","GwBu3gd5.KP:t:(0ZcjA","Y=^sI'^d*Lo7(pm8j:QY","^Q@2n{D02YA%pXd&j^hD","k1w,'5xK_3aSboptjWf"])) (jI 3630356 (n75 ["7Yd^JKLa2Xq]5.?/ivM(","UGrEu%'nrV&IHB4x\\ZZ9","A&*lea^pJQ|XLl]BT^%%",",EhM.s:iflvh7Me07<[5","w9%B~t2$^sF/Q@'Vp,5"])))) (jI 3892756 (n75 ["%7HhSLVT`\\A+cJDRqS","b1cve?5Tsfffm)%[}C","a5?WQ:Vk^;i_XX0ON.","z)}\\o9A5aKZoSj7r2M","^fqUU}0#ByT.ddMTcE","y&?t2k^w7%lAct_~"])))))))))) (WD 46 (WD 75 (WD 27 (jI 3679630 (n75 [":L'tKeha%P)f8Mb^I'","hm>X4/vtPxDXTI*Oc1","a8/$/G4LN574GqO%A:","]7xLb5P89N]NF6sll"])) (WD 28 JE (WD 28 (WD 36 (jI 3548434 (n75 ["*SyDEr7d}'5}I<]?=nu","EDkzw(KW5)EVeE2^|ca","`4,C.a&@_xW%n;E*m,E","fWjF*#rvuwZgEhLjErl","n9ZWKqC)nOhZL}|~0"])) (WD 32 (jI 4044048 (n75 ["'{m|G,x9cwGSB['^]Y","&9/<LD:\\>WfN@bLcYu","Y'h~9jINQ(y8<GE'|H","0UjAJqod#FfeVjOCg>","l$)r*u~W9[|xhB"])) (jI 4039699 (n75 ["n(Dd6;J4AkbrA*+fAZ/m","=lQ:s1~|2%0M7c+T772<","mkLh'L(f9>16_|]SwKQy",":vy0Xlj+zee1T5{7l%IG","T'#nr?>/A9F+Y}Gu/z=R"])))) (jI 4039699 (n75 ["d%jWSer1uF@UqvCR8s+U","br1/lC\\SYALiI|.Y#7CC","=vNK|x\\<aFP<N2M&r{E$","kxx}YY<byr^OJ_oQ?VRh","d6h1x?b}qnAU9sSdpM}"]))))) (WD 47 (nK 0x1c0a44b6179105c2a) (WD 44 (WD 49 (WD 28 (jI 3761679 (n75 ["@;`FFB17efuvf})\\|aL","Lh%.evA0?V*ix)pGzm=","#gcHQ+F^/m#kwetne.J","MdL4rc1z(;P~n0;r'"])) (WD 28 (WD 36 (jI 4032019 (n75 ["ZogZ+;WVPrfT$>xSYNDN","lwvPX2E|M@(j4hkOu]5t","}{nZQS1g1gP}8rvr1qp%","@HTDEQ3@R'1;L^D4On3m","fK+cP'}\\c0p7AmLR7G"])) (WD 32 (jI 4027667 (n75 ["$h)yzss`gdF(vbI?DYYy","7c`sR|@t.bo}+DU3aqL{","O'A56}cKB2\\T{#p=W/wE","tLFKzaO[9Rt.nI.*v?O2","k6eZHvm|2{Uj&2BrP;"])) (jI 3761427 (n75 ["$e6R3[Z6?.qTXYMr5aa","]O>zr~E++sQ\\vJ/QE9A","X]2C|^b1qLj7S&*$?*S","mtbuVmj\\Z}[XRP%(Ix'","etQm:A2aSq|+M,Uy'"])))) (jI 4027923 (n75 ["A$Ni9RXAmw6I(qE0@VNS",";folS9cGu@$img@B}w4e","{:v;~8tC2=k[7bx1VmcO","$rG~V_E+ay`9E_&gVpVi","'1@:o,P6Q\\q\\;+vzm"])))) (WD 27 (jI 3679633 (n75 ["*_}>\\R7c|7~9'6Z}(4","5g_]yxI;6nNyEJSN&F","H]OY>O7h6JvQ|#?/2%","yIWeu(kYhj#x=aW<~G","U*xOa\\A=gJ|Ci,u"])) (WD 28 JE (WD 28 (WD 36 (jI 3950097 (n75 ["&ABd6UC%yis9(~QPq{w","HsS|d$P%7^9C;9bJb?t","+4ZQ1ke@|:FvEy@t}z6","^GqetF5`JRz4wo,XrEe","0f)$J*Ev>}Z~5n:xrj5"])) (WD 32 (jI 4035732 (n75 ["%:ERN6ry;wxqOW)#lr","_vJWZ13UTay~RTr%~v","#^*1Hpi6<zQB%C57*@","S9/\\6Qc=|ntXYki+Xh","RK`(n#;~P&qEO}+IF|","((w[Co;zmJ25&?"])) (jI 3769492 (n75 ["$n68If\\iM9eW~&B+kq=?","&BsC$iLKJ42?I]]H*BI&","_cM|;khEi5S;0wA(@%ek","5'6zCh`gg6l4HrB&/.O@","E(2MU>z/Jtj>+n>*5^U"])))) (jI 4171283 (n75 [":2l=OfAhY*zsd<Ex*","^}`%5MZ(t#FW8KScn","u/N;qtTctnxP]NOW%","A{gyGx=4DucW.a'&T","e=34TI=6iaxw'(_G7","k_z9gv3]^^+s_On5&"])))))) (nP 0x383d85844b6171105c2a)))) (WD 27 (jI 4089363 (n75 ["7VnwBc)q)W_yjV<aU3D","{G0\\BUl|6U\\d2};:]kx","Rj4:4*:A5f^xSf;1x/u","+IVQ&Nd$[{u^%x+nfIu","U+.(Q/iYai^HCH7@,1D","[ctO4^*0B+3z'v"])) (WD 28 JE (WD 28 (WD 36 (jI 4224532 (n75 ["1Cl40P*PbgM._B|r#PqE",".,(K,q{kKc,mQ^9|{r<@","+ZA.`mRZKB}~nK96i,SK","k=MmUpl.Jhe4E_$*sMYA","QSNHYbnan=;v@m@IYJ$k","gXRRn>h#m($?bZgvJ_"])) (WD 32 (jI 4310292 (n75 ["8W+?kd$#AfXr[]T6)A?","~XNZ>qt`{|qMD~QK343","t&;B;J)[YCDrJ;gkr{L","ZIM?169<$}snnUM+sig",",c@K&??Rxai?Ea)vzw2","gQM]LQn+)~%n8Dh|S&)"])) (jI 4306196 (n75 ["(0fQXd^>(u5vWOI7Sh$","UQ\\h`MW<|1CKhBUZZ>q","yE}9B&YD>z*eV2'S^9i","jU3hKMRI4/)[0tDpx28","84Muv3/35%}P(zCX+`5","76MSF&:V3#E01;e<{9."])))) (jI 4310548 (n75 ["(0X}uQo^mhh@U@D01tO","jQ+]'LLC/NYu^p62qk{","#(4^,~^&nYs`}#U%9Vi","=JR4$kLFq+su.mG:pYx","lVFt@Ua|t@y>C/JHR2D","x#4IV^1at#.SL~*$8g)"])))))))) (WD 76 (WD 70 (WD 27 (jI 3773969 (n75 ["0g),>P$QWVV}mBc0#","(u{_uYv[n&r>wPR#J","/Ux@Ag6}x809x|A%5","?iA(fHhU0=$4(ULh[","B_bCUpEw,N.fgEuz"])) (WD 28 JE (WD 28 (WD 36 JJ (WD 32 (jI 3761170 (n75 ["JuoXWm@Rw9U]Klili}","wcTz59('U/5am['4B@","DL}bDl7#Rjl0)ren`k","@rdqvW#',y*{I(^K.I","GL|y4_8bFu%B6S^1#"])) (jI 3760914 (n75 ["M3@sPPof1U%yE3X?1.","^vn/wnBp%PIBCA_O++","w7=M[379l_^UPVj(OK","WQqd'2$W#=<S@{0:X%","WY~lw0ANadu;C$VG"])))) (jI 4027410 (n75 ["O[CP5)2u78FM|'<:.mE","9mDz)52;QiSb?)[y'M&","PzD3){=H:mwl@O;n#E<","X<KxN*V1%T:zsb<vU|p","SO{5>pDGW&]^R}A.F7"]))))) (WD 44 (nK 0x1c1ae1022030b0898) (WD 24 (WD 46 (WD 47 (WD 27 (jI 3544465 (n75 ["$DmY+,UFW9USGx|*S","iF/OD&.XIq.b.0jI'","1?,~KsxudHx&&,PzX","&~(.F{qWFZK6<=2tE","]`dru*[O9^UIdAr?"])) (WD 28 JE (WD 28 (WD 36 JJ (WD 32 (jI 3630482 (n75 ["'qsc'64TwsFXSL?N*","a0}0Sg^3Da|*OJ5`:","y@t.?d_}7A_Tg'6r]","xvJL2+,_H^y%'D<kK","g#Sq\\guk+hD0XbCgE"])) (jI 3626514 (n75 ["%8,qzha+sW8.t,xM>w","&k#'o[Qw~L@5LQK:NQ","wX6sbU+g&>]@K33UIx","(<]5`tp}kumq*;MEUr","v%d'|8$It_[RQq6z"])))) (jI 3896722 (n75 ["9?dW'=}wAIn:pbzLU`","$_PPs6U&ap2(4teWjJ","}l\\RUQe;~r*OW5|4}N","Wh(PNi*|(gq<K1z|_<","SCJ84b~ZTNCTnJGLxF"]))))) (WD 65 (WD 39 (nBs 0x620a84ea17ac2b30bbc0c) (WD 28 (jI 3773330 (n75 ["{9sw'2R6sY5\\d&joLN","I;Qryt\\,U|)0e`RhlV",",&+txUZc4DS3djVvt\\","w9MbTrZHa~qQsV2Xg8",">5BALx=/6[.;(X"])) (WD 28 (WD 36 (jI 4044307 (n75 ["?&Gn>HzL>0EPe6[*c}bb","@#Mb4A2VNEql/t&ZD2zs","<ltORBoq`y}XJa`c0#1T","?b*lfn^D~~4i]Cg99lm@","_q`.(CGrI/Y%4'Wz=r4;"])) (WD 32 (nST (n75 ["%XD(uw^04(^M@Onz'<z#","ox.0:lg(hve*ff:eBK02","lCgs'4BwdZh|OR,>E0Lg","R*06yW2nS[bsLl+Wnv2u","S3ll.~(phAF_IsRu)"])) (jI 3761043 (n75 ["X$^F(>qO#Nr]*W(4AKy","?I2vxd(ToCGoCb(%{^h","v5^v(PnqJ4buNla&^4$","O0j=,'V.:r\\Cd^OPC[P","]M/.u[%eZ*0cVso"])))) (nST (n75 ["&kssN:Pr=\\~vn8uHXN^P","oU@h4*D{HT+O'w1z:&I&","[r>n3?RXUP&8,|^T:DGk","~u~Ai2#*}t)#P_Ox)L.*","p8RnY<:~BH<..3bn("]))))) (WD 28 (jI 3544466 (n75 ["$sJbp\\Xww&,i(VCUq[","[~`,0Z(W]Z*/vnMCo9","mh0T.f7,%>9p6'g~jH",".H>.(Tnxn7&Qd?tCz7","tax/dn0.JyE'e<5Y\\"])) (WD 28 (WD 36 (jI 3896851 (n75 ["JK6[kG)2.:@rwAFR4hEh","B;iYf.Qf3v`fl@a4%P>j","PGlSpp1w`voQ>{/W3dFW","HC#%.^w^,hsd*K>iH'/c","9>%U$ss3JDG`Q,G{>tB"])) (WD 32 (nKW (n75 ["rZA?]s@MNvI').Og7_/","+,/E2bPs2}rk_teW;<E","&Efj*;F$Vg+`g<u$O98","o).A^G|tB)/h*%F&fDT","LsE`BI~~wJg.A0sV+/_"])) (jI 3626387 (n75 ["*(x/HW>?))d.4D'`'M","zfy&js4@tq39:&9mNL","3[,ELf.sBwimv)$y:T","w6ROb}I'bso`o;PhxL","(tKS7a|J[s&gf<Az1\\"])))) (nKW (n75 ["$>?cW&ib2P{*.'7mNF>e","zI@pjn{dHcZGM|E$upsD","2sEhYg?)3_}R_X?IXVJk",".o4)Wb9/3A_vX}~pxGx2","sT|/SpqG~f@UKkdi"])))))) (WD 27 (jI 3913234 (n75 ["$:hy(Mu\\}'nQ`_`B+5S","}_c{fhBn{ePLz5P(OpI","wT,_r5KlgokktIVsHc3","IkKSm}CE8Ny0>f6?,6\\","iUdsPBZH|Uw2.f6ZI"])) (WD 28 JE (WD 28 (WD 36 (nAh 0x2621e048407082032221c3e) (WD 32 (jI 3913236 (n75 [",H^+&^8?:u^BwN,U'y","c5YH0V\\I^s;pK7ll{^","n<st{I8si}$=I(1@mU","%bgN=Iv`iJAY?B\\fP7","Bz;\\R4UVHTVZKuy0Qr",";1aubr|cp7eej"])) (jI 3913236 (n75 [",HdhLY.T>o'IX7e$Ds","bcKvXm'Bo0H},#HFxZ","Wgp{;JbiWk?IaMsUtB","r+hFEaT>hJKJ}~sZ&<","2{AnFH;r4Xbe%QrmIG","AG@%t:Y3{R[3^"])))) (jI 4183572 (n75 ["<]~&3}NhlZ;(xR(&xX=","a4M_vAlH.}~:$m58=%<","O^3Ek~2,y5$9dho[S<k","*`;=~[Z*n0zT\\%8xdCo","zx4W{2k+$2[>&03hx@>","mo6W}:BxrtW>Q3"])))))) (WD 65 (WD 46 (WD 39 (nEH 0x28f6713face3b30) (WD 28 (jI 3773330 (n75 ["{9sw'2R6sY5\\d&joLN","I;Qryt\\,U|)0e`RhlV",",&+txUZc4DS3djVvt\\","w9MbTrZHa~qQsV2Xg8",">5BALx=/6[.;(X"])) (WD 28 (WD 36 (jI 4044307 (n75 ["?&Gn>HzL>0EPe6[*c}bb","@#Mb4A2VNEql/t&ZD2zs","<ltORBoq`y}XJa`c0#1T","?b*lfn^D~~4i]Cg99lm@","_q`.(CGrI/Y%4'Wz=r4;"])) (WD 32 (nST (n75 ["%XD(uw^04(^M@Onz'<z#","ox.0:lg(hve*ff:eBK02","lCgs'4BwdZh|OR,>E0Lg","R*06yW2nS[bsLl+Wnv2u","S3ll.~(phAF_IsRu)"])) (jI 3761043 (n75 ["X$^F(>qO#Nr]*W(4AKy","?I2vxd(ToCGoCb(%{^h","v5^v(PnqJ4buNla&^4$","O0j=,'V.:r\\Cd^OPC[P","]M/.u[%eZ*0cVso"])))) (nST (n75 ["&kssN:Pr=\\~vn8uHXN^P","oU@h4*D{HT+O'w1z:&I&","[r>n3?RXUP&8,|^T:DGk","~u~Ai2#*}t)#P_Ox)L.*","p8RnY<:~BH<..3bn("]))))) (nN5 0x50741f81c031c1ff4965c)) (WD 25 (WD 46 (WD 28 (jI 3544466 (n75 ["$sJbp\\Xww&,i(VCUq[","[~`,0Z(W]Z*/vnMCo9","mh0T.f7,%>9p6'g~jH",".H>.(Tnxn7&Qd?tCz7","tax/dn0.JyE&C#82#"])) (WD 28 (WD 36 (jI 3896851 (n75 ["JK6[kG)2.:@rwAFR4hEh","B;iYf.Qf3v`fl@a4%P>j","PGlSpp1w`voQ>{/W3dFW","HC#%.^w^,hsd*K>iH'/c","9>%U$ss3JDG`PrEggwB"])) (WD 32 (nKW (n75 ["rZA?]s@MNvI').Og7_/","+,/E2bPs2}rk_teW;<E","&Efj*;F$Vg+`g<u$O98","o).A^G|tB)/h*%F&fDT","LsE`BI~~wJg.A*EQ6G2"])) (jI 3626387 (n75 ["*(x/HW>?))d.4D'`'M","zfy&js4@tq39:&9mNL","3[,ELf.sBwimv)$y:T","w6ROb}I'bso`o;PhxL","(tKS7a|J[s&gdu(|e#"])))) (nKW (n75 ["$>?cW&ib2P{*.'7mNF>e","zI@pjn{dHcZGM|E$upsD","2sEhYg?)3_}R_X?IXVJk",".o4)Wb9/3A_vX}~pxGx2","sT|/SpqG~f;&Fu|<"])))) (WD 27 (jI 3913234 (n75 ["$:hy(Mu\\}'nQ`_`B+5S","}_c{fhBn{ePLz5P(OpI","wT,_r5KlgokktIVsHc3","IkKSm}CE8Ny0>f6?,6\\","iUdsPBZH|Uvw+R_]I"])) (WD 28 JE (WD 28 (WD 36 JJ (WD 32 (jI 3896339 (n75 ["$nhTPby>tgMf6)uho/qK","STUqpmA;+sdAE\\^eitaQ","wGJ)B,mnr+I$DNew2j0d","^P2S0G4KN%/?g`LH3a+?","$IaLAiU>/Ngg{ol^%e"])) (jI 3896339 (n75 ["$oZ~'tLok,3vN4p?N%jz","gS`r/<(g\\{c+Ie[P9{\\S","Y8AwUsh${4D1%,H25>&K","t\\w1IJ/v|gIhDni6*eNI","JKA?bQ_VNHUWwx*#zL"])))) (jI 4167187 (n75 ["Gm}&p^6~0/#1}>pwFa","Y\\]SMU<(v(w.H:zs`@","XN]fpQmWeb@=}^*zwR","3mIZo`yzEv5T|iu6r4","?\\Q3C&D_/&YjbeF&/t","Vk;uz2GDcKtR&K"])))))) (WD 46 (WD 63 (WD 28 (jI 3544466 (n75 ["$sJbp\\Xww&,i(VCUq[","[~`,0Z(W]Z*/vnMCo9","mh0T.f7,%>9p6'g~jH",".H>.(Tnxm?p4AOY^^W","}QQa}i`B1/r<S|F8#"])) (WD 28 (WD 36 (jI 3896851 (n75 ["JK6[kG)2.:@rwAFR4hEh","B;iYf.Qf3v`fl@a4%P>j","PGlSpp1w`voQ>{/W3dFW","HC#%.^w^,hscwjx$i49U","4(Q=Utlt5q6V:dvwM>B"])) (WD 32 (jI 3896467 (n75 ["*'B'Sjgf*K(PC3*U5skS","i0,k4YZe#I?P,Z#>vA0i",">vs:M_IU4T7GSTkTI8.9","1X/N&+=S?}I0$E*idJKT","ul9{u<o0__Bh%qSz"])) (jI 3626131 (n75 ["$:&l#K&*M3$$o?[V_;)","tC~dw&D,q'Fyyl<`HvG","g0&phlEdhVaNie7h)Ao",":X[%TG^f&53{=Qbv_FZ","[k(Y9}._'6NSD~u"])))) (nKW (n75 ["$>?cW&ib2P{*.'7mNF>e","zI@pjn{dHcZGM|E$upsD","2sEhYg?)3_}R_X?IXVJk",".o4)Wb9/3AKDQ^U2ld{'","v1(#VTJ3Td[9H76l"])))) (WD 28 (jI 3634578 (n75 ["RA@}g_c0zF,71m]C4","S;hWaqaB}?)%7d^~f","pjTrzEZ%Vj/i*ch.Q","_d^T*+N97Mp%Xr]^,","XF7OT{lI\\*iBhnU4"])) (WD 28 (WD 36 (jI 3679762 (n75 ["'vh>|~ptkekVBq>c5hP","waZZ+tT]@fj$*gmF9G'","$vM7]6R4TDxr\\=>jQZK","pyXz5?bjGr3=%IssaPW",";<zogDjT*O*ngI2k3Tg"])) (WD 32 (jI 3765138 (n75 ["&nyF;*/Ka@c>_y=,bl","I2(|]}f1.*I@d*0ir*","fHMPI'EVP'VaK'bwg9","5CVJCSXjf=wAnG7m]N","1zL@2i8j0G[Pt>3g"])) (jI 3634066 (n75 ["4jUp*|TZed[3'C/]G","FR*bB{9sc_;Ng[8Mf","y]Vhn2kOWBzGsCE#K","??7JA\\GQm3+cgm=H5","Oqu5@g4Y*PLM~5dj"])))) (nKW (n75 ["$>?cW&ib2P{*.'7b[).1","7*s2Op>~8L='@hzvZY)E","NGLl]2oA?kdLvLo{Abz%","^xN1[M7<g83yX%?Su+[<","w1yt$x>>`mDKs|8&"]))))) (nI 0xc1c85c832))))))) (WD 70 (WD 28 (jI 3761423 (n75 ["sQWqkk59i8>mM#i0SB5","c`if|Vt|2Drp+4+,UJG","YvC(E^LGycOC27yb`Cp","SL=f?,&<f$RcZQg5IK"])) (WD 28 (WD 36 (jI 4027921 (n75 [".0kUBK6fo*Xn*%64/n","xrm&'SYuMYDrpy}m?e","vyke^I+I8eVB,HuK`Z","~&JGNPX{2QWSd'h%G$","GK}kLbF[3gYE7C$rT"])) (WD 32 (jI 4027665 (n75 ["%Z40tbK0oUN'dVR/.N","iE;8y;dzb)h6hWl1jf","#s88l/&7h[%.Tq_YI6",",Eis:TVLJ>v|OE2[2c","xIc#:`jchTaWt.;GF"])) (jI 3757329 (n75 ["6,'<I?nKV*6(>Vj~=","#<gJT`xn+(:J*Xp>I","ZpqA_\\Iff>2M5:ivj","W0%q<dV5G}A.RFo0_","CLnGx$GM9$m}*C'>"])))) (jI 4027921 (n75 [".j(g'1m9wV+y\\Me/%*","^$*kGP}]^*>_@U*@5.","KS()>OnFfg57r}XKK:","K_1m7<;Aw+^<8F~OV9","`$kyk)[.}:3OxjPv"])))) (WD 46 (WD 77 (WD 74 (WD 57 (WD 27 (jI 3769872 (n75 ["9Z1O(TgyD':>RCy_)6L_","d)ODO_have1bby);PUWh","R8zV`3`,>t@oAKg`uUDZ","YDBxdO6t;s]WT0m|{*$"])) (WD 28 JE (WD 28 (WD 36 (nAh 0x10402038c09070fb2224c43) (WD 32 (jI 3769618 (n75 ["MK:)A&:/h(yI\\t#=u2","0PI@/C#dVr*]/Uql}`","Gjy'P7oK$Pzk8&aQ;M","6X'e8\\Ss<L4c(Uv?`q","t(;.M|Slgaugb3(B#"])) (jI 3769618 (n75 ["MP?(hEbJ/vy(EGk=7D","pDe9t8;`YnL0m$TgVM","o%zup\\IM:*n(uw;Y:h","1WO6w|G?,S9.gL]C1w","~n+L,paMg4~w55rg$"])))) (jI 4040210 (n75 ["Il'\\}tb2`jSd,0<0tOH","4z`#`5j2^V?pnnn,%y&","@eR[0\\/f8ntl=.Ie6qp","_JhU*f8VK>7O3Z,++}T","U2U1b@(H1wEH'XK[v["]))))) (WD 27 (jI 3548560 (n75 ["N}wO33W*\\s4n)'#O4&C,","{~KzoK+kDUQc7JYob4en","e_'BQI8B9T3/}OU]lh0:",")H,p\\I[+_[UNcXQZ$n5"])) (WD 28 JE (WD 28 (WD 36 (jI 3683857 (n75 ["%6Y|@'=+a%LaL|;5k<",":NQy+owZ%G}w<:CqeV","1H%s|$o_Tab2zG8D.W","+vex+8^K+#nSJn/?M<","bfD>u(*V8;`(XAb#&H"])) (WD 32 (jI 3548049 (n75 ["CatG|cDZe8_%_w+\\g","xEvpGHU1<OV'Z37'D","6<b:O&/N^qUeQy>K,","S(#@y|Gg@@`i@^goI","U?HT[zo)[t4f$9lq"])) (jI 3548177 (n75 ["(JfneS`9aLtdXAPf<#","9|7J+bHtA7\\_|3r?}L","w}Yt9TLib*$q,fIFES","d)I5m)N~_gg)]TV^1#","ZuRU3t<Kr*Lw`7`"])))) (jI 3818897 (n75 ["%IL)[[4hiQSC~S:v^J","eCnG^4kCXnK*sJY<eL","okJKDNvpCGQ;]OG(yH","O?`;{|JL_,{:JfsUL~","gkL'.JJ^{NdaF>Qk=L"])))))) (WD 27 (jI 4437394 (n75 ["FI$3B}$W0]^gkQUPv","bR$zVj_+V#3a1H2id","LDY[0}MUN7Um6x?5$","HM}^1V=7eYG0R97|2","A:?*g&PjR}Y0bK3?Q","|DP66eW*:hi<k]mG"])) (WD 28 JE (WD 28 (WD 36 (nAh 0x2621e04840719110e1f2080) (WD 32 (jI 4437139 (n75 ["(w}qmbLze00V|o0Y/B","\\}/vT#7cqDc<@tEzTq","B']QYJ#WHWlR(ycVi'","_?eixVA+R.C<Z}D|S&","(,t^]KKB*e587Fb\\e6","@*5MckVp_:Ckg%d1"])) (jI 4437139 (n75 ["'2wa]$1T~E@C*OpR3,","RlGzBPybAZ|EXhSobJ",",]Xzd;}/@cD[%V1IS1","GWURF:{GIjjRbUV7jR","{#>T}XxmEUs0yFO6W9","GgWH\\5J,]K+ei`y&~"])))) (jI 4437395 (n75 ["gAb_t[<^+3(:A9<bkS","q5e6A=yMZ9y/qiW}=A","]Q*z\\a;_Eb^J?<T34O","(?#0?DI>M/go6.KMxV","{zE=e_gGaxQN&~1eLN","T.ln@tClhmsU.S*"])))))) (WD 24 (WD 27 (jI 4048016 (n75 ["lu>TyCw:%3U//*8Xy","f]fvixEA*oKx}2ctR","_J'ZDs8>qxQKYDb^P","($eR{=9xMKd=7Uqc#","5,j7{Q_NvR=H=L;"])) (WD 28 JE (WD 28 (WD 36 JK (WD 32 (jI 4170897 (n75 ["%Q+X2Iv>}l3~QI=|Rhx","II*_I+hHQP|K2,eg;ZY","VKCdLs9,j9%80P'F7fQ","h3mWroFXOXt\\Vod5~}.","B8uio(hyA^quQKWW"])) (jI 4031633 (n75 ["5W0>T\\jRDa0P125|(+","4:+id/l^$lt3zlk~$B","sy;Q_l}uzr7mHc`$ho","WKM=Ky#&2+>)HXV>U]","%H\\D._m#::vl`[ZF?"])))) (jI 4031633 (n75 ["=)PiOV|j':,Lk+C2qK","G=RD@e<`8@SD&/rcr?","Lz.`5wq/yA}9<^R8@U","=[`'2><z=vEj`}7^W;","x&/yF?ppBDdts&?E"]))))) (WD 27 (jI 3818767 (n75 ["LX)&)]$qA_:hXW$%h","6@yLfI5w|2==sSkzr","NPKh/1w\\b`2gd\\AE$","ZqN~yyYCH,r?=H1<Z","n{J/:dP)NF`lgT"])) (WD 28 JE (WD 28 (WD 36 JK (WD 32 (jI 3904785 (n75 ["[0Nk6ib?+4A]3?<VzG","?)T/=p.IzyJA;}7.M%",">(E~%:4^$qJkw1HMp;","\\8r|y&)D$++}nKZ3I*","2xdkHdFAxL((B_{i>"])) (jI 3900689 (n75 ["?UlhEy?FI%+<;ZY5Jk","Iyx}c:`WOyT=:n/9ha","3zdM?iY)W[[0\\H3Kbr","3.`zta{rV8n$eYC[ZE","X$J5fp6i:\\8@B8)EG"])))) (jI 3904785 (n75 ["[1,=]mME[gTlWaq](M","q.`Mt;L{Co@I;jul/S","nIEC,?PMsv<QOE67^T","v~B`81z]xt&kDow9zj","\\I9+Tcb;FoU*9eW%d"]))))))) (WD 27 (jI 3819024 (n75 ["&O(~(cQEe+Ilm^=}~D","QF/gFF^{F8hnI&Q_Jt","z902a%y'BDN,boCl`+","b}+3<owL5^s*[_*m40","gOZQY/m~j>Idf/E"])) (WD 28 JE (WD 28 (WD 36 (nAh 0x1040604840719110e1f4c43) (WD 32 (jI 3904786 (n75 ["&BY\\#j,sYzk1N,z/xe:","kNSbhTp'(W\\F*pA2:xa","9MH0z8h<%~w:n6nx\\i.","V\\&hv~KtUa~>fQ)M/Zk","[.pZrz@L%a*K2p;T.P/"])) (jI 3900690 (n75 ["$`a_2pG{K3E`AIS%%v3","{qx70AK&y*/cdC)4~$a","gWHhWl\\&FcnYT^JZ^uO","[[YSt'4U1Jkd=U~1F`C","{#FtssAHW0/J43zK&K/"])))) (nSS (n75 ["6uzI'?/f=R?%/9%M~NP","sS$^~}K,{H*z`NeRyYK","FMs;%lS.aQe'WUkDZRL","<9GpX6Jnd`RW4{z/D=8","$ZSR1TeQ+r.h[X}|$3"])))))))))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,⟨q9,q10⟩⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q13,⟨q14,q15⟩⟩⟩,⟨⟨q19,q20⟩,⟨q21,⟨q22,q23⟩⟩⟩⟩⟩,⟨⟨⟨⟨q24,q25⟩,⟨q26,⟨q27,q28⟩⟩⟩,⟨⟨q29,q30⟩,⟨q32,⟨q33,q35⟩⟩⟩⟩,⟨⟨⟨q36,q37⟩,⟨q38,⟨q39,q43⟩⟩⟩,⟨⟨q44,q46⟩,⟨q47,⟨q48,ap⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b9,uiW⟩,⟨ukR,uey⟩⟩,⟨⟨aC,aQ⟩,⟨b7,⟨aD,aS⟩⟩⟩⟩,⟨⟨⟨aN,uig⟩,⟨aU,⟨aM,aH⟩⟩⟩,⟨⟨aZ,am⟩,⟨aB,⟨aX,aL⟩⟩⟩⟩⟩,⟨⟨⟨⟨aG,uj4⟩,⟨uju,⟨av,ao⟩⟩⟩,⟨⟨aT,aw⟩,⟨aO,⟨aP,aF⟩⟩⟩⟩,⟨⟨⟨aJ,aK⟩,⟨aq,⟨aY,aA⟩⟩⟩,⟨⟨a_,aI⟩,⟨aW,⟨aR,aV⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem Kar {j:ℕ} {i b v k r e w g a z u n D:ℤ} {height c y:ℤ} {stepD:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (tw:(e+u)%4<=1)
 (hb:16<=height) (hd:16∣height) (lower:g<=0\/height<=g) (upper:g<=height\/2*height<=g)
 (gt3:g<=2*height\/3*height<=g) (cd:g<=height\/3*height<=g\/g<=c) (cn:0<=c) (cg:g-height<=c)
 (ep:1<=stepD) (es:4*stepD=height)
 (yl: -stepD-(e+u)%2<=y) (av:u=0->0<n->n-stepD-(n+e)%2<=y)
 (aq:g=0->(0<=e+u-z-> -(e+u-z)<=y)/\(e+u-z<0->e+u-z-2<=y))
 (roundG:e+u+y<=g\/g+2*stepD<=e+u+y) (ap:e+u+y<=g+2*stepD\/g+4*stepD<=e+u+y) (h64:64<=height) (ao:64∣height) (am:64∣g) (aw:g<=3*height\/4*height<=g) :
 0<=88552400*i-99711623*v+32565225*k+49841075*r-20724950*e-17857075*w-31702950*g+29116125*D+1074725*c+3449100*y:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine a7 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - tw;omega
  ·clear * - tw;omega
  ·clear * - g0;omega
  ·clear * - wi;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - zl;omega
  ·clear * - cn;omega
  ·clear * - aq g0;have zy:=aq g0;omega
  ·clear * - aq g0;have zy:=aq g0;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
 ·refine a8 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - tw;omega
  ·clear * - ge gd;omega
  ·clear * - far;omega
  ·clear * - far;omega
  ·clear * - lower;omega
  ·clear * - cn;omega
  ·clear * - es;omega
  ·clear * - yl tw;omega
  ·clear * - bd73;omega
 ·refine a9 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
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
  ·clear * - tw;omega
  ·clear * - tw;omega
  ·clear * - ge gd;omega
  ·clear * - zz;omega
  ·clear * - ve iv ii;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near iv ii;omega
  ·clear * - lower;omega
  ·clear * - cn;omega
  ·clear * - h64;omega
  ·clear * -;omega
  ·clear * - es;omega
  ·clear * - yl tw;omega
  ·clear * - av;by_contra! nope;have:=av (by omega) (by omega);omega
  ·clear * - bd73;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
 ·refine ab (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - lower;omega
  ·clear * - upper;omega
  ·clear * - cd;omega
  ·clear * - cn;omega
  ·clear * - cg;omega
  ·clear * - h64;omega
  ·clear * - aw;omega
  ·clear * - es;omega
  ·clear * - yl tw;omega
  ·clear * - roundG;omega
  ·clear * - ap;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
  ·clear * - er gd zd ao am hd;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPaySd73
section ProofsZhPayNil73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem ai {i b v k r e w g a z u n D remU remA remT:ℤ}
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
 (q21:0<=remT)
 (q23:0<= -remT)
 (q24:g<=0/\0<=g)
 (q25:0<=r+i-w)
 (q27:0<= -v\/0<=r-2)
 (q28:0<= -v\/0<= -w)
 (q30:0<=D+k-r+w\/0<=D-k+r-w)
 (q33:0<= -1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D))
 (ao:0<=(0)-(e+u-z-remT)\/0<=(e+u-z-remT)-(4))
 (am:0<=(-2)-(r-e)\/0<=(r-e)-(0)):False:=by
 exact ugQ.sumFalse
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN0
  (WD 22 (WD 20 (WD 18 (jI 2237452 (n75 [".H8#vZ:LajFD\\N","yk_bq7PGgW=6_q","p<{%?*'[1{;QSb"])) (jI 2425868 0x24e7d20793c11c9e0438ef39e3485536f89c778ec5bfbd3fe4f01e7d20d62df824f)) (WD 18 (WD 13 (jI 2102283 0x81e1891c1660e0b24634f36a97ea4e3de9f9c164d14da77a1f931a781af) (jI 2102283 0x9453689c1660e0b2c71df131a7dbdb7de9f9c164d14da77a1f931a781af)) (jI 2368395 0x90cfa4b2e9620ba58a0e3be8a886954dbe038ef9b16fe7af82a972b16fc097))) (WD 18 (WD 23 (nN 0x3db02f) (jI 2102157 0xce3be114da47b6e514da114da07b6f4311a5edbe1edbe7a7b1a7c0f6ddde87c097)) (WD 19 (jI 2102157 0xce3be114da47b6e514da114da07b6f15c229edbe1edbe7ab8f6dd5e87c31a7c097) (jI 2290573 0x1229b09edb18a6c114d80f6da570815e87c5c5be2e2df3d5cf6d938ef04e1fc097))))
  ⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q4,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q8,q9⟩⟩,⟨q10,⟨q12,q13⟩⟩⟩⟩,⟨⟨⟨q15,⟨q16,q21⟩⟩,⟨q23,⟨q24,q25⟩⟩⟩,⟨⟨q27,⟨q28,q30⟩⟩,⟨q33,⟨ao,am⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem aj {i b v k r e w g a z u n D remU remA remT:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q13:0<=D+remU)
 (q15:0<=1-remU)
 (q24:0<=g-16)
 (q27:0<=r-g)
 (q32:0<=2*r+i-w)
 (q33:0<= -1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D)):False:=by
 exact ugQ.sumFalse
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN1
  (jI 2146699 0x5528d02f117048a6d229b5eda1c164feaf7b69f58f401)
  ⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q13,⟨q15,q24⟩⟩,⟨q27,⟨q32,q33⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem ak {i b v k r e w g a z u n D remU remA remT:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q6:0<=1-e)
 (q7:0<=r)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q12:u<=z+k-r+w/\z+k-r+w<=u)
 (q21:0<=remT)
 (q23:0<= -remT)
 (q25:z<=0/\0<=z)
 (q26:0<= -v\/0<=e-1)
 (q27:k<=r-w/\r-w<=k)
 (q28:0<=r+i+D-g)
 (q31:u<=0/\0<=u)
 (q33:0<= -1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D))
 (am:0<=(0)-(e+u-z-remT)\/0<=(e+u-z-remT)-(4)):False:=by
 exact ugQ.sumFalse
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN2
  (WD 14 (WD 9 (jI 2237195 0x11b3e9212675ca886a544350e3be52675638ef951555f1f5443404fa9b7c097) (jI 1285 0x405f8fd32)) (jI 1157 0x1811f3fe))
  ⟨⟨⟨q0,⟨q2,q6⟩⟩,⟨⟨q7,q9⟩,⟨q12,q21⟩⟩⟩,⟨⟨⟨q23,q25⟩,⟨q26,q27⟩⟩,⟨⟨q28,q31⟩,⟨q33,am⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem al {i b v k r e w g a z u n D remU remA remT:ℤ}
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
 (q15:0<=1-remU)
 (q19:0<=remA)
 (q20:0<=1-remA)
 (q21:0<=remT)
 (q23:0<= -remT)
 (q24:0<=g-16)
 (q25:z<=0/\0<=z)
 (q26:0<= -v\/0<=e-1)
 (q27:w<=2*g+a-r/\2*g+a-r<=w)
 (q28:0<=2*r+i-4*v-w)
 (q29:0<=4*g+4*r-2*e+5*i+2-5*w)
 (q30:0<= -v\/0<=a-1)
 (q31:0<= -v\/0<=1-a)
 (q32:0<= -1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D))
 (fi:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (gb:0<=(0)-(e)\/0<=(e)-(1))
 (gp:0<=(0)-(remU)\/0<=(remU)-(1))
 (g7:0<=(-1)-(D)\/0<=(D)-(0))
 (eo:0<=(1)-(2*k-w)\/0<=(2*k-w)-(2))
 (g9:0<=(20)-(e+u-z-remT)\/0<=(e+u-z-remT)-(24))
 (eN:0<=(0)-(i)\/0<=(i)-(1))
 (fs:0<=(-1)-(r-k)\/0<=(r-k)-(0))
 (gi:0<=(16)-(g)\/0<=(g)-(32))
 (fu:0<=(40)-(e+u-z-remT)\/0<=(e+u-z-remT)-(44))
 (gr:0<=(32)-(g)\/0<=(g)-(48))
 (eg:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (g8:0<=(62)-(u-z-remU)\/0<=(u-z-remU)-(64))
 (ef:0<=(48)-(g)\/0<=(g)-(64))
 (fM:0<=(84)-(e+u-z-remT)\/0<=(e+u-z-remT)-(88))
 (e5:0<=(64)-(g)\/0<=(g)-(80))
 (e7:0<=(104)-(e+u-z-remT)\/0<=(e+u-z-remT)-(108))
 (eU:0<=(80)-(g)\/0<=(g)-(96))
 (uiW:0<=(126)-(u-z-remU)\/0<=(u-z-remU)-(128))
 (ukR:0<=(96)-(g)\/0<=(g)-(112))
 (uey:0<=(148)-(e+u-z-remT)\/0<=(e+u-z-remT)-(152))
 (eD:0<=(112)-(g)\/0<=(g)-(128))
 (eL:0<=(168)-(e+u-z-remT)\/0<=(e+u-z-remT)-(172))
 (eT:0<=(128)-(g)\/0<=(g)-(144))
 (eF:0<=(190)-(u-z-remU)\/0<=(u-z-remU)-(192))
 (eM:0<=(144)-(g)\/0<=(g)-(160))
 (eJ:0<=(212)-(e+u-z-remT)\/0<=(e+u-z-remT)-(216))
 (uig:0<=(160)-(g)\/0<=(g)-(176))
 (gq:0<=(232)-(e+u-z-remT)\/0<=(e+u-z-remT)-(236))
 (eR:0<=(176)-(g)\/0<=(g)-(192))
 (ei:0<=(254)-(u-z-remU)\/0<=(u-z-remU)-(256))
 (eB:0<=(192)-(g)\/0<=(g)-(208))
 (eV:0<=(276)-(e+u-z-remT)\/0<=(e+u-z-remT)-(280))
 (ee:0<=(208)-(g)\/0<=(g)-(224))
 (fN:0<=(296)-(e+u-z-remT)\/0<=(e+u-z-remT)-(300))
 (el:0<=(224)-(g)\/0<=(g)-(240))
 (eH:0<=(318)-(u-z-remU)\/0<=(u-z-remU)-(320))
 (uj4:0<=(240)-(g)\/0<=(g)-(256))
 (uju:0<=(340)-(e+u-z-remT)\/0<=(e+u-z-remT)-(344))
 (fh:0<=(256)-(g)\/0<=(g)-(272))
 (fb:0<=(360)-(e+u-z-remT)\/0<=(e+u-z-remT)-(364))
 (fH:0<=(272)-(g)\/0<=(g)-(288))
 (fk:0<=(382)-(u-z-remU)\/0<=(u-z-remU)-(384))
 (go:0<=(288)-(g)\/0<=(g)-(304))
 (eK:0<=(404)-(e+u-z-remT)\/0<=(e+u-z-remT)-(408))
 (eh:0<=(304)-(g)\/0<=(g)-(320))
 (fo:0<=(424)-(e+u-z-remT)\/0<=(e+u-z-remT)-(428))
 (fv:0<=(320)-(g)\/0<=(g)-(336))
 (e8:0<=(446)-(u-z-remU)\/0<=(u-z-remU)-(448))
 (fQ:0<=(336)-(g)\/0<=(g)-(352))
 (e9:0<=(468)-(e+u-z-remT)\/0<=(e+u-z-remT)-(472))
 (g6:0<=(352)-(g)\/0<=(g)-(368))
 (gh:0<=(488)-(e+u-z-remT)\/0<=(e+u-z-remT)-(492))
 (gy:0<=(368)-(g)\/0<=(g)-(384))
 (fD:0<=(2)-(2*k-w)\/0<=(2*k-w)-(3))
 (gx:0<=(0)-(a-remA)\/0<=(a-remA)-(2))
 (fz:0<=(0)-(a)\/0<=(a)-(1))
 (ew:0<=(64)-(e+u-z-remT)\/0<=(e+u-z-remT)-(68))
 (gl:0<=(128)-(e+u-z-remT)\/0<=(e+u-z-remT)-(132))
 (gz:0<=(192)-(e+u-z-remT)\/0<=(e+u-z-remT)-(196))
 (eA:0<=(256)-(e+u-z-remT)\/0<=(e+u-z-remT)-(260))
 (eQ:0<=(-2)-(r-k)\/0<=(r-k)-(-1))
 (fW:0<=(-4)-(k-g)\/0<=(k-g)-(-3))
 (eW:0<=(4)-(2*k-w)\/0<=(2*k-w)-(5))
 (gm:0<=(-9)-(k-g)\/0<=(k-g)-(-8))
 (e6:0<=(30)-(r-e)\/0<=(r-e)-(32))
 (eC:0<=(62)-(r-e)\/0<=(r-e)-(64))
 (aT:0<=(94)-(r-e)\/0<=(r-e)-(96))
 (bZ:0<=(126)-(r-e)\/0<=(r-e)-(128))
 (dU:0<=(158)-(r-e)\/0<=(r-e)-(160))
 (aV:0<=(190)-(r-e)\/0<=(r-e)-(192))
 (bF:0<=(222)-(r-e)\/0<=(r-e)-(224))
 (aF:0<=(254)-(r-e)\/0<=(r-e)-(256))
 (dL:0<=(384)-(g)\/0<=(g)-(400))
 (aK:0<=(532)-(e+u-z-remT)\/0<=(e+u-z-remT)-(536))
 (cv:0<=(400)-(g)\/0<=(g)-(416))
 (aO:0<=(552)-(e+u-z-remT)\/0<=(e+u-z-remT)-(556))
 (ci:0<=(416)-(g)\/0<=(g)-(432))
 (bQ:0<=(286)-(r-e)\/0<=(r-e)-(288))
 (aZ:0<=(432)-(g)\/0<=(g)-(448))
 (aS:0<=(596)-(e+u-z-remT)\/0<=(e+u-z-remT)-(600))
 (bH:0<=(448)-(g)\/0<=(g)-(464))
 (dN:0<=(616)-(e+u-z-remT)\/0<=(e+u-z-remT)-(620))
 (cB:0<=(464)-(g)\/0<=(g)-(480))
 (bE:0<=(318)-(r-e)\/0<=(r-e)-(320))
 (bM:0<=(480)-(g)\/0<=(g)-(496))
 (aN:0<=(660)-(e+u-z-remT)\/0<=(e+u-z-remT)-(664))
 (aM:0<=(496)-(g)\/0<=(g)-(512))
 (aP:0<=(680)-(e+u-z-remT)\/0<=(e+u-z-remT)-(684))
 (cZ:0<=(512)-(g)\/0<=(g)-(528))
 (aR:0<=(350)-(r-e)\/0<=(r-e)-(352))
 (c9:0<=(528)-(g)\/0<=(g)-(544))
 (ba:0<=(724)-(e+u-z-remT)\/0<=(e+u-z-remT)-(728))
 (dD:0<=(544)-(g)\/0<=(g)-(560))
 (aB:0<=(744)-(e+u-z-remT)\/0<=(e+u-z-remT)-(748))
 (ap:0<=(560)-(g)\/0<=(g)-(576))
 (cT:0<=(382)-(r-e)\/0<=(r-e)-(384))
 (dM:0<=(576)-(g)\/0<=(g)-(592))
 (cq:0<=(788)-(e+u-z-remT)\/0<=(e+u-z-remT)-(792))
 (aX:0<=(592)-(g)\/0<=(g)-(608))
 (bD:0<=(808)-(e+u-z-remT)\/0<=(e+u-z-remT)-(812))
 (cW:0<=(608)-(g)\/0<=(g)-(624))
 (bP:0<=(414)-(r-e)\/0<=(r-e)-(416))
 (cy:0<=(624)-(g)\/0<=(g)-(640))
 (be:0<=(852)-(e+u-z-remT)\/0<=(e+u-z-remT)-(856))
 (am:0<=(640)-(g)\/0<=(g)-(656))
 (cO:0<=(872)-(e+u-z-remT)\/0<=(e+u-z-remT)-(876))
 (bJ:0<=(656)-(g)\/0<=(g)-(672))
 (dp:0<=(446)-(r-e)\/0<=(r-e)-(448))
 (aq:0<=(672)-(g)\/0<=(g)-(688))
 (aI:0<=(916)-(e+u-z-remT)\/0<=(e+u-z-remT)-(920))
 (cU:0<=(688)-(g)\/0<=(g)-(704))
 (dj:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (bL:0<=(8)-(r-e)\/0<=(r-e)-(10))
 (bu:0<=(-10)-(k-g)\/0<=(k-g)-(-9))
 (cw:0<=(40)-(r-e)\/0<=(r-e)-(42))
 (dk:0<=(-26)-(k-g)\/0<=(k-g)-(-25))
 (bq:0<=(72)-(r-e)\/0<=(r-e)-(74))
 (bt:0<=(-42)-(k-g)\/0<=(k-g)-(-41))
 (dK:0<=(104)-(r-e)\/0<=(r-e)-(106))
 (aL:0<=(-58)-(k-g)\/0<=(k-g)-(-57))
 (aW:0<=(136)-(r-e)\/0<=(r-e)-(138))
 (dW:0<=(-74)-(k-g)\/0<=(k-g)-(-73))
 (cx:0<=(168)-(r-e)\/0<=(r-e)-(170))
 (bx:0<=(-90)-(k-g)\/0<=(k-g)-(-89))
 (aQ:0<=(200)-(r-e)\/0<=(r-e)-(202))
 (a_:0<=(-106)-(k-g)\/0<=(k-g)-(-105))
 (av:0<=(232)-(r-e)\/0<=(r-e)-(234))
 (bA:0<=(-122)-(k-g)\/0<=(k-g)-(-121))
 (dV:0<=(264)-(r-e)\/0<=(r-e)-(266))
 (bj:0<=(-138)-(k-g)\/0<=(k-g)-(-137))
 (bo:0<=(296)-(r-e)\/0<=(r-e)-(298))
 (bB:0<=(-154)-(k-g)\/0<=(k-g)-(-153))
 (aw:0<=(328)-(r-e)\/0<=(r-e)-(330))
 (dA:0<=(-170)-(k-g)\/0<=(k-g)-(-169))
 (b7:0<=(-20)-(k-g)\/0<=(k-g)-(-19))
 (cQ:0<=(-25)-(k-g)\/0<=(k-g)-(-24))
 (b9:0<=(-36)-(k-g)\/0<=(k-g)-(-35))
 (bV:0<=(-41)-(k-g)\/0<=(k-g)-(-40))
 (bl:0<=(-52)-(k-g)\/0<=(k-g)-(-51))
 (bC:0<=(-57)-(k-g)\/0<=(k-g)-(-56))
 (cm:0<=(-68)-(k-g)\/0<=(k-g)-(-67))
 (dB:0<=(-73)-(k-g)\/0<=(k-g)-(-72))
 (dJ:0<=(-84)-(k-g)\/0<=(k-g)-(-83))
 (aY:0<=(-89)-(k-g)\/0<=(k-g)-(-88))
 (bm:0<=(-100)-(k-g)\/0<=(k-g)-(-99))
 (dY:0<=(-105)-(k-g)\/0<=(k-g)-(-104))
 (aG:0<=(-3)-(r-k)\/0<=(r-k)-(-2))
 (aU:0<=(6)-(2*k-w)\/0<=(2*k-w)-(7))
 (di:0<=(-19)-(k-g)\/0<=(k-g)-(-18))
 (dZ:0<=(-24)-(k-g)\/0<=(k-g)-(-23))
 (bN:0<=(-35)-(k-g)\/0<=(k-g)-(-34))
 (bW:0<=(-40)-(k-g)\/0<=(k-g)-(-39))
 (dP:0<=(-51)-(k-g)\/0<=(k-g)-(-50))
 (cP:0<=(-56)-(k-g)\/0<=(k-g)-(-55))
 (bO:0<=(-4)-(r-k)\/0<=(r-k)-(-3))
 (aJ:0<=(-8)-(k-g)\/0<=(k-g)-(-7))
 (dF:0<=(-3)-(k-g)\/0<=(k-g)-(-2))
 (aA:0<=(3)-(2*k-w)\/0<=(2*k-w)-(4))
 (dQ:0<=(20)-(r-e)\/0<=(r-e)-(22))
 (bf:0<=(52)-(r-e)\/0<=(r-e)-(54))
 (ch:0<=(84)-(r-e)\/0<=(r-e)-(86))
 (cN:0<=(0)-(v)\/0<=(v)-(1))
 (aH:0<=(-15)-(k-g)\/0<=(k-g)-(-14))
 (dC:0<=(-31)-(k-g)\/0<=(k-g)-(-30))
 (bK:0<=(-47)-(k-g)\/0<=(k-g)-(-46))
 (cj:0<=(-63)-(k-g)\/0<=(k-g)-(-62))
 (bI:0<=(1)-(r-k)\/0<=(r-k)-(2))
 (dI:0<=(2)-(D+u-g)\/0<=(D+u-g)-(3))
 (bG:0<=(13)-(D+u-g)\/0<=(D+u-g)-(14))
 (ao:0<=(18)-(D+u-g)\/0<=(D+u-g)-(19))
 (aD:0<=(29)-(D+u-g)\/0<=(D+u-g)-(30))
 (cH:0<=(34)-(D+u-g)\/0<=(D+u-g)-(35))
 (dH:0<=(45)-(D+u-g)\/0<=(D+u-g)-(46))
 (cF:0<=(50)-(D+u-g)\/0<=(D+u-g)-(51))
 (aC:0<=(-3)-(2*k-w)\/0<=(2*k-w)-(-2)):False:=by
 exact ugQ.sumFalse
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN3
  (WD 26 (WD 27 (WD 28 (jI 2262028 0x23a202606817b452d9f495340bc45c937510fc45c933851bde3fb3e922a886836f) (WD 30 (WD 31 (nAe 0x598aa48553cbf421e034f) (WD 32 (WD 33 (nNc 0x8e787e8009e) (WD 34 (jI 2372236 (n75 ["'oz*3wQrq)F~Qa","*/P]$o|1L)a(lw","G^liW7ZsOQ7}RQ"])) (WD 35 (nAe 0x615242a9e1fa16e1e034f) (WD 36 (jI 2372236 (n75 ["'oz*3wQrq)F~Qa","*/P]$o|1L&&lM{","^HSK5a>g'0<G3x"])) (WD 37 (WD 38 (nIA 0x14104842f0ff40805a734) (WD 39 (nHl (n75 [")xO*NmX%@.71;GJ","QKy&Jcx}VfXe|kQ","FQeqHYeq~#&Cy"])) (WD 40 (nO 0x2422908454ee7f40b0c2b34) (WD 41 (nAG (n75 [",EK^]2d>rbVfwI",",tqE5sbF@eA@1T","b25P'tfNiklcpk"])) (WD 42 (nO 0x2422908454ed7f40b1c2b34) (WD 43 (nX (n75 ["$dx/R=(JyINpb^=","P_kaL#h&]~U:J~y","Pz3sL3/e8}\\wgdm"])) (WD 44 (nIA 0x14104842edff40b2c2b34) (WD 45 (nHl (n75 [")xO*NmX%@.71;GJ","QKy&Jcx}O)hEU5f","RvMt.FxEeK/?~"])) (WD 46 (nO 0x2422908454eb7f40b3c2b34) (WD 47 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?DmG|^bTZV","ZG{Hd13fWUMDS~"])) (WD 48 (nO 0x2422908454ea7f40b4c2b34) (WD 49 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?DliT2F7;r","Z,=of(oWca%jaL"])) (WD 50 (nIA 0x14104842eaff40b5c2b34) (WD 51 (jI 2364556 (n75 [")xO.A{MB79wgcm0","bpLCYcWmOvd?D_;","UnPA?LKkSaiQY"])) (WD 52 (nO 0x2422908454e87f40b6c2b34) (WD 53 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?DkQ^4hWYO","YRxbiv19{x4[|C"])) (WD 54 (nO 0x2422908454e77f40b7c2b34) (WD 55 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?Djs5cL::k","Y8;.knm*,'i&.l"])) (WD 56 (nIA 0x14104842e7ff40b8c2b34) (WD 57 (jI 2368907 0x610e0b30255654a29b704427b336d17393fb590e0884f7234b9a422bd2343187c) (WD 58 (nO 0x2422908454e57f40b9c2b34) (WD 59 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?Di[?enZXH","X]u|o`.hE?vsIc"])) (WD 60 (nO 0x2422908454e47f40bac2b34) (WD 61 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?Dh|r9R=9d","XC8HqXjYQKP>W1"])) (WD 62 (nIA 0x14104842e4ff40bbc2b34) (WD 63 (jI 2368907 0x610e0b30255654a29b704427b336d17387fb590e0884f7834b9a422bd2343187c) (WD 64 (nO 0x2422908454e27f40bcc2b34) (WD 65 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?Dgd|;t]WA","Whs;uJ+;ib^/r'"])) (WD 66 (nO 0x2422908454e17f40bdc2b34) (WD 67 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?Dg*SjX@8]","WN5bwBh+un7V#Q"])) (WD 68 (nIA 0x14104842e1ff40bec2b34) (WD 69 (jI 2364812 (n75 [")xO+tjbv%*`v/U~","M7|06=GmEdV)`8_","76ME=,$8#$88`"])) (WD 70 (nAD 0x442148210a9beff405bf05634) (WD 71 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?Den]lz`V:","VspU{4(j3)EG?H"])) (WD 72 (nAD 0x442148210a9bcff405c305634) (WD 73 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?De55@^C7V","VY2|}+e[?5ymLq"])) (WD 74 (WS 14 8 0x706084a7055410625209250a6834) (WD 75 (nHl (n75 ["$dx.Y/Jiq{aktDG","7L\\gn+$rP3f^#$+","_4w[ECwN>mjD*CF"])) (WD 76 (nAD 0x442148210a9b8ff405cb05634) (WD 77 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?Dcx?C$cU3","U~mp$y&=WM+^gh"])) (WD 78 (nAD 0x442148210a9b6ff405cf05634) (WD 79 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?Dc>qqdF6O","Ud0<&qc.cXa(u6"])) (jI 2528524 (n75 ["%8O.3OBwPl~L5/p6","L>#vl)I@@u63Tb1$","_Vp*:5Ya7nx4.g)/"])))))))))))))))))))))))))))))))))))))))))))) (WD 19 (jI 2393356 (n75 [",TivF`Y~dFS:G\\o","_9#pk,W/SXhr\\5M","0|e$HKsl0_,1CH"])) (nG 0x836826))))))) (jI 2262029 0x33bcd2208a6dd451629b718a6dc62868a6dcb638ef17fbc6d18a3b84fa27ae4834f))) (WD 19 (WD 33 (WD 80 (WD 31 (nAe 0x2cc55242a9b4f80bbf0d03ef) (WD 32 (WD 34 (nQ9 0x22973c0bd0f65987445368229b44b30e6e7a1bce0b7e435a632d712cc3b5f9040df) (WD 35 (nAe 0x30a92154da7c059f42c6042f) (WD 36 (WD 82 (jI 668555 0x80d2a569cd876280aff0a51280df) (jI 2397451 (n75 ["m9lW=^P2|$cYVR","4<[2Q#~.sp&j88","5xjSF$qR}QRF&?"]))) (WD 83 (nAe 0x30a92154d8fd280afed6042f) (WD 39 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*fHo<r)&fy7M31","F[*l_jE')w:7~N"])) (WD 40 (nAe 0x30a92154da7c04ff42ee042f) (WD 41 (nQ9 (n75 [")u4B@,ajXL^vYXt","1k|3RF^ppW4n%4q","8)Yg]GF[|WGP_"])) (WD 42 (nAD 0x442148210a9b4ff12d0163e42) (WD 43 (WD 82 (jI 668555 0x406952b4e6c3b14049f85009f1280df) (jI 2397451 (n75 ["m9lW=^P2|$cYVR","4<[2Q#~.sp&j88","5^TOV+eybY:}6b"]))) (WD 84 (nAD 0x442148210a9b0ff41c4964e42) (WD 45 (nX (n75 [",TrA#<0<TVKC*(JG","^|H4{Nn(Kpq_q@ZI","t1xxLe,}>)_eASM^"])) (WD 46 (nAD 0x442148210a9b4ff10d0165e42) (WD 47 (nQ9 (n75 [")u4B@,ajXL^vYXt","1k|3RF^ppW2sx.\\","Oq.t4;l14sARH"])) (WD 48 (nAD 0x442148210a9b4ff0fd0166e42) (WD 49 (nMo 0x6b16f29a05c48a6d0229b406817352e7c4b74f35ff0a97f914da0340bd1b0e3b) (WD 85 (nAD 0x442148210a9afff4243d67e42) (WD 51 (jI 2364813 (n75 ["$c:\\U4?K;HH+dH(}","*S<9ml*qhn:PoyC5","=Y?;?_xHxueITKm"])) (WD 52 (nAD 0x442148210a9b4ff0dd0168e42) (WD 53 (jI 2233740 0x22973c02f439659871114da0229b412cc39b9fa1bcfac86b412cc3ce32d722fc83b) (WD 54 (nAD 0x442148210a9b4ff0cd0169e42) (WD 55 (nMo 0x6b16f29a05c48a6d0229b406817352e7c4b74f35ff0a97e114da0340be9b0e3b) (WD 86 (nAD 0x442148210a9aeff42c316ae42) (WD 57 (jI 2364813 (n75 ["$c:\\U4?K;HH+dH(}","*S<9ml*qhn:N=`8F","g`T+W/R0u/q9:7N"])) (WD 58 (nAD 0x442148210a9b4ff0ad016be42) (WD 59 (jI 2233740 0x22973c02f439659871114da0229b412cc39b9fa1bcf4c86b412cc3e632d722fc83b) (jI 2262539 0x41d1b9700d02f419f49059f4914d02f3f1ea7713fc53305c1c51443c5544376)))))))))))))))))))))))))) (jI 2540558 (n75 ["$}?q[]3\\]Z'h#Q7`","BzF~9UZk/c:D88t+","$E#YYE5tpsk}mB@>"])))) (WD 87 (WD 88 (WD 34 (jI 2364427 (n75 ["/KviN#9rs~^6%9_","E>|#Qd0edVCac1Y","a{FG&S[`go]\\m"])) (WD 89 (WD 90 (WD 32 (WD 36 (nCR 0x3009da8ff82d940e40) (jI 2262284 (n75 ["6|%`xT%u:r&[%_}","kX2|Q1/D8YmD8%O",":5p>T\\Wf4SN,tY"]))) (jI 1971211 0x779e9045c1021f14da314daa8b832db0ed47c04554fb3436ff76acb82c836f)) (nV 0x4042146e00ec53905684a015a129b0fe938fc0606f704bd11f4371391807545b)) (jI 2262284 (n75 ["6zsi'@`(%D*_?5^","vlF7rG3R/nNCplW","5`rcKhD^:+Ec(|"])))) (jI 2560779 (n75 [">Qnc1(&cw:\\)<CM","pMeM'40ImZw=_Qi","b.q$vM6t#IM|y"]))) (jI 2393355 (n75 [",^5nk&9jW%*NEp","pf9uRuRs(:tzXM","Q<s*(s{8_OA]Zi"])))) (jI 2393355 0x881a05e68a24cfa484cfa4946817be1d1fbbdfa2027296ca729510d7c6e5f04df)) (nG 0x836826)))) (WD 37 (WD 31 (nAe 0x598aa485e2f8b4e86034f) (WD 32 (WD 34 (nX (n75 ["$dx/R=(JyINpb^=","P_kaK~wi)G{X{e2","FYrJ'%(bAe)y.bG"])) (WD 35 (nAe 0x615242f17c1a17a86034f) (WD 36 (nX (n75 ["$dx/R=(JyINpb^=","P_kaK~wi)G{X{e2","FYqOhsq~vV|1/*x"])) (WD 91 (nCV 0x486101b355ff1b543a40) (WD 39 (nV 0x4042146e00ec53905684a015a129affe938ff36dd050581bdc9a30ed0350a1da) (WD 40 (nO 0x24229085dffe816184d0334) (WD 41 (nX (n75 ["$dx/R=(JyINpb^=","P_kaK~wi)G{X{d;",")oH`U\\DziA`oq]$"])) (WD 42 (nO 0x24229085ddfe816384d0334) (WD 43 (nX (n75 ["$dx/R=(JyINpb^=","P_kaK~wi)G{X{cl","C80*I4}^+[{N8^J"])) (WD 92 (nCV 0x486101b353ff1854aa40) (WD 45 (nV 0x4042146e00ec53905684a015a129aefe938fee6dd051d81bdc9a30ed0350a1da) (WD 46 (nO 0x24229085d9fe816784d0334) (WD 47 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)|T+eY","BD#/2o3/65QRA9"])) (WD 48 (nO 0x24229085d7fe816984d0334) (WD 49 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)|IjSV","M*0=5&fS<MTAe&"])) (WD 93 (nCV 0x486101b351ff15d50a40) (WD 51 (nV 0x4042146e00ec53905684a015a129adfe938fe96dd053581bdc9a30ed0350a1da) (WD 52 (nO 0x24229085d3fe816d84d0334) (WD 53 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)|50/P","bTHY9Nr@H}Y{Q^"])) (WD 54 (nO 0x24229085d1fe816f84d0334) (WD 55 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)|)mxM","m;Tg;bJdO:\\juL"])) (WD 94 (nCV 0x486101b34fff13556a40) (WD 57 (nV 0x4042146e00ec53905684a015a129acfe938fe46dd054d81bdc9a30ed0350a1da) (WD 58 (nO 0x24229085cdfe817384d0334) (WD 59 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD){q3TH","&dm'@.VQ[jbIb'"])) (WD 60 (nO 0x24229085cbfe817584d0334) (WD 61 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD){fqBE","2Ky6BB.ub&e9)q"])) (WD 95 (nCV 0x486101b34dff10d5ca40) (WD 63 (nV 0x4042146e00ec53905684a015a129abfe938fdf6dd056581bdc9a30ed0350a1da) (WD 64 (nO 0x24229085c7fe817984d0334) (WD 65 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD){R6y?","Gu6RFi:bnWjrrM"])) (WD 66 (nO 0x24229085c5fe817b84d0334) (WD 67 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD){Gtg<","R\\B`H|n*tomb;;"])) (WD 96 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn6de","@\\@7k`)>So6fR0"])) (WD 69 (nV 0x4042146e00ec53905684a015a129aafe938fda6dd057d81bdc9a30ed0350a1da) (WD 70 (nAD 0x44214821707fd016fc1340634) (WD 71 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD){3:C6","h)Z|MHyt%DsA&r"])) (WD 72 (nAD 0x442148216fffd0170c1340634) (WD 73 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD){'x13","rlg/O\\R=+\\v0K`"])) (WD 97 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn6:}","dCdIiuCb2DKo{Z"])) (WD 75 (nV 0x4042146e00ec53905684a015a129a9fe938fd56dd059581bdc9a30ed0350a1da) (WD 76 (nAD 0x442148216effd0172c1340634) (WD 77 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)zo=h.",",;#KT'^)91{j8<"])) (WD 78 (nAD 0x442148216e7fd0173c1340634) (WD 79 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)zd{V*","7}0YV<6N?I~Y\\)"])) (WD 98 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn5l;",",*,[h/])kt`yJ("])) (WD 99 (nV 0x4042146e00ec53905684a015a129a7fdb74140a4e3ff181bdc9a30ed0350a1da) (WD 100 (nAD 0x4421482168ffd017ec1340634) (WD 101 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)yNKEf","R|[=n]Io(ABXyu"])) (WD 102 (nO 0x12114842d0ff40b0fff84d0334) (WD 103 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)yD.3c","]cgKpp}8/YEHBc"])) (WD 104 (nAC (n75 [",l,cOPIF5lg.GD","qP,F[_w;%n9E2*","z81WPQ)wix/x4r"])) (WD 105 (nDO 0x810851b807629d05684a02b425343f6dd0505271f842fb037ba68c3b41a850fa) (WD 106 (nO 0x12114842ceff40b10ff84d0334) (WD 107 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)y/Nj]","s2#gu=.$<.K&/?"])) (WD 108 (nO 0x12114842cdff40b117f84d0334) (WD 109 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)y$1XZ","}t0uwPaIBFMqS,"])) (WD 110 (nAC (n75 [",l,cOPIF5lg.GD","qP,F[_w;%n9E1{","njF6`,wMgft3t."])) (WD 111 (nDO 0x810851b807629d05684a02b425337f6dd0505271f848fb037ba68c3b41a850fa) (WD 112 (nO 0x12114842cbff40b127f84d0334) (WD 113 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)xkR4U","8BI6{wm6NvSP?d"])) (WD 114 (nO 0x12114842caff40b12ff84d0334) (WD 115 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)xa4}R","C(UD~0EZU3V?cR"])) (WD 116 (nAC (n75 [",l,cOPIF5lg.GD","qP,F[_w;%n9E1p","cAZpoeh~eU]JXE"])) (WD 117 (nDO 0x810851b807629d05684a02b42532bf6dd0505271f84efb037ba68c3b41a850fa) (WD 118 (nO 0x12114842c8ff40b13ff84d0334) (WD 119 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)xLUYL","XRma&WQGac[yP."])) (WD 120 (nO 0x12114842c7ff40b147f84d0334) (WD 121 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)xB8GI","c9yo(k(kg{^hsw"])) (WD 122 (nAC (n75 [",l,cOPIF5lg.GD","qP,F[_w;%n9E1e","WsoP#BZTcDFa<\\"])) (WD 123 (nDO 0x810851b807629d05684a02b42531ff6dd0505271f854fb037ba68c3b41a850fa) (WD 124 (nO 0x12114842c5ff40b157f84d0334) (WD 125 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)x,X~C","xc70.75XtPdG`S"])) (WD 126 (nO 0x12114842c4ff40b15ff84d0334) (WD 127 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)w~;lA","'JC>0Jh|zhg7(A"])) (WD 128 (nAC (n75 [",l,cOPIF5lg.GD","qP,F[_w;%n9E1Z","LK(/3zL)a3/w{s"])) (WD 129 (nDO 0x810851b807629d05684a02b425313f6dd0505271f85afb037ba68c3b41a850fa) (WD 130 (nO 0x12114842c2ff40b16ff84d0334) (WD 131 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)wi\\H;","=s[Z4qtj+=lppx"])) (WD 132 (nO 0x12114842c1ff40b177f84d0334) (WD 133 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)w_?68","HZgh7)M32Uo`9f"])) (WD 134 (nAC (n75 [",l,cOPIF5lg.GD","qP,F[_w;%n9E1O","@}=iCW=[^|t3`/"])) (WD 135 (nDO 0x810851b807629d05684a02b425307f6dd0505271f860fb037ba68c3b41a850fa) (WD 136 (nO 0x12114842bfff40b187f84d0334) (WD 137 (nX (n75 ["JW2@#L}2B9?5vh\\b","%V*f67&MxD)wJ_m2","^($(;QX{?)u?%B"])) (nRp (n75 ["~@KiXQ%Lqtx's3|","o9A^FP%eW3%%^)g","VvRM1eY]CSm):Q?"]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (WD 138 (WD 34 (nRf (n75 ["$/WJv15@=zXW<K:b","[BO4b%nT:p`EBXXo","bVY?yS2^B?|'F@"])) (jI 2262027 0x475b29c0d02f021ecfa48b3e92a68179aa21aaa21fbc1f8a1d9b2f65c93834f)) (jI 2540558 (n75 ["PYspayaYV4NpQ4[S}","T/Qnt@tk6E[Az};@x",">:kj~dgBR,u{sW@"]))))) (WD 23 (WD 33 (WD 80 (WD 139 (nBk (n75 ["$7*|8K%O&MvJ&G+","CdNJ+ETw1KrHt'#","}{7Ph\\Ex~Z9&87"])) (WD 34 (nV 0x4042d17e495a12805684a5fffc856fe981bded857250350a1c5d252d0dd8a7d7) (WD 140 (WD 32 (WD 36 (nAU 0xc09d76fe19ff0b04081f) (WD 91 (nBk (n75 ["$7*|8K%O&MvIEjj","]F=^D)oM|JxiW,U","\\V5P7aC:8XA_9O"])) (WD 39 (nV 0x4042146e00ec53905684a015a129affe938fca606f7a1b74145d4287168c3b5b) (WD 141 (nBk (n75 ["$7*|8K%O&MvIEjj","]F=^D)oM|JxiW$G","v$@NQCV`<cI>5p"])) (WD 41 (jI 525959 0x623f5f12631e40411db) (WD 142 (WD 43 (nBZ 0x2461179ff0317f24e0142476) (WD 92 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`S,1","urKkFd)7F989p~;"])) (WD 45 (nV 0x4042146e00ec53905684a015a129aefe938fcb606f789b7414bd4287168c3b5b) (WD 143 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`Q''","<(8;xS{t:B~ZjQ~"])) (WD 47 (jI 525959 0x61bf5f92033640411db) (WD 144 (WD 49 (nBZ 0x2461177ff02f7f27e0142476) (WD 93 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`S(P","'#=&\\tnj[B5)%_7"])) (WD 51 (nDO 0x10210a3700ec53a0ad09405684a6b7f49c7ec606f7e36e82c750a1cb461dbb) (WD 145 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`P{d","VBurIQf[.0VSQ$d"])) (WD 53 (jI 525703 0x613ea103e9a39c8108fb) (WD 146 (WD 55 (nBZ 0x2461175ff02d7f2ae0142476) (WD 94 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn7]4","T2Rno5RPWZ9ap>"])) (WD 57 (nDO 0x10210a3700ec53a0ad09405684a6b3f49c7ed606f7b36e82df50a1cb461dbb) (WD 147 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`PtE","p\\XMuOQA|y.L7TJ"])) (WD 59 (nDO 0x810851b807629d05684a02b4252effa4e3f085f606f7a36e82e750a1cb461dbb) (WD 148 (WD 61 (nBZ 0x2461173ff02b7f2de0142476) (WD 95 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn73L","wtw$mJkt6/Nk>h"])) (WD 63 (nDO 0x10210a3700ec53a0ad09405684a6aff49c7ee606f7836e82f750a1cb461dbb) (WD 149 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbmyHx","/?W{nrkvpb`Hk}"])) (WD 65 (nAH 0x1008428dc00ec53882b425005684a5d7fd271fc4606f71cdba0a7f50a1c2d18769b) (WD 150 (WD 67 (nA3 0x310ca1016081036585324b06164842) (WD 96 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn6de","@\\@7k`)<o_cth7"])) (WD 69 (nV 0x4042146e00ec53905684a015a129aafe938fcf606f729b74163d4287168c3b5b) (WD 151 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbmxPM","viGDbH:Tk*V'q>"])) (WD 71 (nAH 0x1008428dc00ec53882b425005684a5cffd271fc6606f710dba0a9750a1c2d18769b) (WD 152 (WD 73 (nA3 0x3124a1016081036585324c06164842) (WD 97 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn6:}","dCdIiuC`N4x~6a"])) (WD 75 (nV 0x4042146e00ec53905684a015a129a9fe938fd0606f711b74169d4287168c3b5b) (WD 153 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbmwW~","c86hUxd2eOKcvZ"])) (WD 77 (nAH 0x1008428dc00ec53882b425005684a5c7fd271fc8606f704dba0aaf50a1c2d18769b) (WD 154 (WD 79 (nA3 0x313ca1016081036585324d06164842) (WD 98 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn5l;",",*,[h/](+e3+`0"])) (WD 99 (nV 0x4042146e00ec53905684a015a129a7fdb74140a4e3f4581bdeed4287168c3b5b) (WD 155 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbmv_T","Oa{1d<N;]s(%Sh"])) (WD 101 (nV 0x4042146e00ec53905684a015a1296ffe938ff56dd055181bdeed4287168c3b5b) (WD 156 (WD 103 (nA3 0x319ca1016081036585324e06164842) (WD 104 (nAC (n75 [",l,cOPIF5lg.GD","qP,F[_w;%n9E2*","z81WPQ)v)h]*Jy"])) (WD 105 (nV 0x4042146e00ec53905684a015a129a1fdb74140a4e3f5d81bdeed4287168c3b5b) (WD 157 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbmug)","<0jUWlwtX;yaY("])) (WD 107 (nV 0x4042146e00ec53905684a015a1296dfe938ff16dd056981bdeed4287168c3b5b) (WD 158 (WD 109 (nA3 0x31b4a1016081036585324f06164842) (WD 110 (nAC (n75 [",l,cOPIF5lg.GD","qP,F[_w;%n9E1{","njF6`,wL'WFB/5"])) (WD 111 (nV 0x4042146e00ec53905684a015a1299bfdb74140a4e3f7581bdeed4287168c3b5b) (WD 159 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbmtn[","'ZYyKBFRR_oA^E"])) (WD 113 (nV 0x4042146e00ec53905684a015a1296bfe938fed6dd058181bdeed4287168c3b5b) (WD 160 (WD 115 (nA3 0x31cca1016081036585325006164842) (nRp (n75 ["~@KiXQ%Lqtx's3|","o9A^FP%eW3%%^*E","y\\+5}UbFn$7}@\\j"]))) (nV 0x4042146e00ec53905684a015a128803aa2597fa4e3fb8dc4e60606f7b8bd11e1))))))) (nV 0x4042146e00ec53905684a015a128803aa259ffa4e3fc8dc4e5a606f7b8bd11e1))))))) (nV 0x4042146e00ec53905684a015a128803aa25a7fa4e3fd8dc4e54606f7b8bd11e1))))))) (nAH 0x1008428dc00ec53882b425005684a1007544b5ffa4e3f92c0dee08dc4e5597a23a1))))))) (nAH 0x1008428dc00ec53882b425005684a1007544b6ffa4e3f8ec0dee20dc4e5297a23a1))))))) (nAH 0x1008428dc00ec53882b425005684a1007544b7ffa4e3f8ac0dee38dc4e4f97a23a1))))))) (nAH 0x1008428dc00ec53882b425005684a1007544b8ffa4e3f86c0dee50dc4e4c97a23a1))))))) (nAH 0x1008428dc00ec53882b425005684a1007544b9ffa4e3f82c0dee68dc4e4997a23a1))))))) (nAH 0x1008428dc00ec53882b425005684a1007544baffa4e3f7ec0dee80dc4e4697a23a1))))))) (nV 0x4042146e00ec53905684a015a128803aa25dffa4e3ff581bde6371391cbd11e1))))))) (jI 1970955 0xfde7a422e0810f14da629b6a2e0b7059adb0ebb7808a8d5e7d9a7bb54207)) (nV 0x4042146e00ec53905684a015a128803aa25e7fa4e3fed81bded3713900bd11e1)))) (WD 87 (WD 88 (WD 32 (WD 34 (nCR 0x3009daaff80da40640) (WD 90 (WD 36 (nIM 0x24308d6ffc058ca41d048b6) (WD 91 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn9#F","C|0W+FX@Bu'0H("])) (WD 39 (jI 2373258 0x2020684e4ab425015a129581bdcd27f5277c32692f7b84c52dc03687d8a7d7) (WD 89 (WD 161 (WD 41 (nA3 0x30a525096081036508030b1614c8ae) (WD 162 (WD 43 (nA3 0x30ad25116081036508030b1614c8ae) (WD 92 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn8U^","gcVh|ahSzY5p9}"])) (WD 45 (nV 0x4042146e00ec53905684a015a129aefe938fc2606f70750a1e96dd05468c3b5b) (WD 163 (WD 47 (nA3 0x30bd25196082840206cb0a461648ae) (WD 164 (WD 49 (nA3 0x30c525216082840206cb0a461648ae) (WD 93 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn8*w","0J|zq|xgm?W+'h"])) (WD 51 (nV 0x4042146e00ec53905684a015a129adfe938fc3606f70750a1e36dd055e8c3b5b) (WD 165 (WD 53 (nA3 0x30d525296082840206cb0a461648ae) (WD 166 (WD 55 (nA3 0x30dd25316082840206cb0a461648ae) (WD 94 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn7]4","T2H1g=,{`$xBrS"])) (WD 57 (nDO 0x10210a3700ec53a0ad09405684a6b3f49c7e4606f70ea143f5b7417b461dbb) (WD 167 (WD 59 (nBZ 0x2461160ff027ff8dcb542476) (WD 168 (WD 61 (nBZ 0x246115fff0287f8ccb942476) (WD 95 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn73L","wtnC\\X>4Rg>Ya>"])) (WD 63 (nV 0x4042146e00ec53905684a015a129abfe938fc5606f70750a1d76dd058e8c3b5b) (WD 169 (WD 65 (nA3 0x310525496082840206cb0a461648ae) (WD 170 (WD 67 (nA3 0x310d25516082840206cb0a461648ae) (WD 96 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbn6de","@\\9UQsNHEM_pP("])) (WD 69 (nV 0x4042146e00ec53905684a015a129aafe938fc6606f70750a1d16dd05a68c3b5b) (WD 171 (WD 71 (nA3 0x311d25596082840206cb0a461648ae) (WD 172 (WD 73 (nA3 0x312525616082840206cb0a461648ae) (WD 97 (jI 2372875 (n75 [",:RSV;8k?'n>=w",")t%REGy.S>P7{c","/'*2jbIAD=xQX="])) (WD 75 (nV 0x4042146e00ec53905684a015a129a9fe938fc7606f70750a1cb6dd05be8c3b5b) (nRp (n75 ["'$3u[.thjbc#p?A","]={cBMexDhc=##D","np@7E$@wW~kz8p"]))))) (nAH 0x1008428dc00ec53882b425005684a1007544acffa4e3fa4c0dee04bd11c79b89cc7))) (nAH 0x1008428dc00ec53882b425005684a1007544ad7fa4e3fa2c0dee04bd11c89b89cc5))))) (nAH 0x1008428dc00ec53882b425005684a1007544adffa4e3fa0c0dee04bd11ca9b89cc1))) (nAH 0x1008428dc00ec53882b425005684a1007544ae7fa4e3f9ec0dee04bd11cb9b89cbf))))) (nAH 0x1008428dc00ec53882b425005684a1007544aeffa4e3f9cc0dee04bd11cd9b89cbb))) (nAH 0x1008428dc00ec53882b425005684a1007544af7fa4e3f9ac0dee04bd11ce9b89cb9))))) (nAH 0x1008428dc00ec53882b425005684a1007544afffa4e3f98c0dee04bd11d09b89cb5))) (nAH 0x1008428dc00ec53882b425005684a1007544b07fa4e3f96c0dee04bd11d19b89cb3))))) (nAH 0x1008428dc00ec53882b425005684a1007544b0ffa4e3f94c0dee04bd11d39b89caf))) (nAH 0x1008428dc00ec53882b425005684a1007544b17fa4e3f92c0dee04bd11d49b89cad))))) (nAH 0x1008428dc00ec53882b425005684a1007544b1ffa4e3f90c0dee04bd11d69b89ca9))) (nAH 0x1008428dc00ec53882b425005684a1007544b27fa4e3f8ec0dee04bd11d79b89ca7)) (WD 173 (WD 174 (WD 175 (WD 41 (nBZ 0x2461158ff01c107fc9142476) (WD 176 (WD 43 (nBZ 0x2461157ff02c103fc9542476) (WD 92 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbmnF7","[8Yyv%rvUvvNCZ"])) (WD 45 (nAH 0x1008428dc00ec53882b425005684a573fb037b80d4287a149c7eb9b74148d18769b) (WD 177 (WD 47 (nBZ 0x2461156ff03c0fbfc9d42476) (WD 178 (WD 49 (nBZ 0x2461155ff04c0f7fca142476) (WD 93 (nAC (n75 ["%JFl:ZeP2YX~Kln","BoW,z\\I_AEbmnF7","[8Y[Y5'Y1dUiT>"])) (WD 51 (nAH 0x1008428dc00ec53882b425005684a573fb037b80d42879f49c7ea5b7414bd18769b) (WD 179 (WD 53 (nBZ 0x2461154ff05c0effca942476) (WD 180 (WD 55 (nBZ 0x2461153ff06c0ebfcad42476) (nRp (n75 ["'$3u[.thjbc#p?A","]={cBMexDhc=##:","|HIzx,fV+|3oS]"]))) (nHq 0x1042146e03b14f05684a05684a803aa2547e938fd581bdc0bd11c3bf9b89c835f))) (nHq 0x1042146e03b14f05684a05684a803aa254be938fd181bdc0bd11c3cf9b89c833f))))) (nHq 0x1042146e03b14f05684a05684a803aa254fe938fcd81bdc0bd11c3ef9b89c82ff))) (nHq 0x1042146e03b14f05684a05684a803aa2553e938fc981bdc0bd11c3ff9b89c82df))))) (nHq 0x1042146e03b14f05684a05684a803aa2557e938fc581bdc0bd11c41f9b89c829f))) (nHq 0x1042146e03b14f05684a05684a803aa255be938fc181bdc0bd11c42f9b89c827f)) (WD 181 (jI 2528779 (n75 ["'R*b:(<%;iko.3Q","@)~1G6&mt4N]?mH","[_.\\,e+#4|;5p]"])) (jI 2393611 (n75 [",D*|qSTH<CJ)7C","&gc*X'KdyNY+PL","M]8,4VOeDA3=\\H"])))) (jI 2393611 (n75 ["%@P1R_af97v*gn=","Z;NeIFpjPQax3|\\","9x__>j@f<cjlT>"]))))))) (WD 173 (WD 174 (WD 182 (WD 36 (nBZ 0x2461151ff08c111fc8742476) (nAH 0x1008428dc00ec53882b425005684a1007544abff606f7005e88f4a938fda9b89ca4)) (nHq 0x1042146e03b14f05684a05684a803aa253fe938fdd81bdc0bd11c4579b89c822f)) (WD 181 (jI 2528524 (n75 ["%7_8H]BiulIBO9nc","FxPgLTx&fb8Az{uH","uGLt;;qP}QN,w~m&"])) (jI 2393356 (n75 ["%D[V;%3b8Its>xh$",".Wf8`Eudu`<a:oTs",":QXd/F(cG;RdV~"])))) (jI 2372747 (n75 ["%=;EJW?'eAd{?hE","T;dee4|Mi`b@1=}","YK(+Wc;G#vO/D:"]))))) (jI 1970955 0xfde7a422e0810f14da629b6a2e0b7059adb0ed57808a93ecd0dbfbb54207)) (WD 173 (WD 183 (WD 32 (WD 34 (nAU 0xc09d4bfe9c457e0c081f) (jI 2508043 (n75 ["V{;ju6cTqZHiP`U","h56Ct5==E@Xio&j","T&t6S6taFx;BK#l"]))) (jI 1971467 0x3bcf4811706114da18a6d2a2e08dc164adb0ea5fe022b33ecd233feed5081f)) (WD 181 (jI 2528268 (n75 ["'Sc>F=68/$R]$81H","|f{4ocq]_+pe&mE{","J~iB=5AnqQ7i,,"])) (jI 2372490 0x21034278714662b4250ad0961c971b81bdca47a93be60aa389dfd8a7c0bf))) (WD 82 (jI 2102156 0x41a13a3cf4c453684536c382cbb45f8b45f953f2eef0a9ed94f4684e0ebde87c0bf) (jI 2528268 (n75 ["'Sc>F=68/$R]$81H","|g(AIU/J+2RSHt7;","}~sw+}M@jo[Bo:"]))))) (WD 184 (WD 31 (nAe 0x2cc55242a7fc12df869d036f) (WD 34 (jI 2102412 0x9340b9229b4114da0681736c38ada2fcd47d8b7d9387e0b7d14da468177bd0f817f) (WD 140 (WD 36 (nP 0x10908424503041853918) (WD 83 (WS 14 9 0x1c20a1098a6504097050a58367056048) (WD 39 (nAG (n75 ["X0XC'qr8u)Ux}cQ","Io`=EA2DVLNxF&4","z26(.F(sm5,=.7j"])) (WD 40 (nAe 0x30a92153fe08ffa1772d036f) (WD 41 (jI 2503564 (n75 ["0t_B:O#6/yLH3g`k",")je+z@Ghza}xs*X[","N*g;yW?yowP*V4&"])) (WD 142 (WD 43 (nP 0x10ac8a0c8e2109820c29) (WD 84 (WS 14 9 0x1c2062a09708159c15a10941050a5836) (WD 45 (nAG (n75 ["X0XC'qr8u)Ux}cQ","Io`=EA2DVLNxF&4","z26(+O]zT)O+gVU"])) (WD 46 (nO 0x12114842a7ff044ff40b5e16b6) (WD 47 (nMo 0x9340b8914da0453680d02e36c3896d17e6a3f62df3270fc107d14da0340bdaf43f7) (WD 144 (WD 49 (nP 0x10c48a0614e481820842) (WD 85 (WS 14 9 0x97070818aa50a5c1581898365042842) (WD 51 (nAG (n75 ["X0XC'qr8u)Ux}cQ","Io`=EA2DVLNxF&4","z26()Y7%:zpwEu@"])) (WD 52 (nO 0x12114842a7ff041ff40b8e16b6) (WD 53 (jI 2504076 (n75 ["%9Op:j<#Sw_$HJFG","+XlR[w}EaUb.(G'0","mcl'=%HWqOZ+Rz"])) (WD 146 (WD 55 (nP 0x10dc8a04216491820c29) (jI 2393612 (n75 ["'XLX`t+eet?9xOvu","LmT;l+SuY|YcB~0.","{M)TK)4aZsVxA{"]))) (jI 2373259 (n75 [",,:.qq_Gh+rPTO",";5EowJBxwX0AzQ","b2.\\f+UN],`uf'"])))))))) (jI 2373259 (n75 [",,:.qq_Gh+rPTO",";5EowJBxwX0I>7","HO8PGmxXic`'*R"])))))))) (jI 2373258 0x2020684e4ab425015a1288725c45c0dee5c7fa93bfb41547b4e28ca3d8a7d7))))))) (jI 2373258 0x2020684e4ab425015a1288725c45c0dee5cffa93bfa41547d0e28c95d8a7d7)))) (nJ2 (n75 [".7IRb?I^7y>Y|>","EW(2iEuLixx3~\\","j/6M%FV<8oLu}="]))))) (WD 80 (WD 31 (nAe 0x2cc55242dbfc061f4e86034f) (WD 34 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?FI*P2w7>e","bYVRS[W;]HDB[)"])) (WD 30 (WD 35 (nAe 0x615242f27d0b70a86034f) (WD 36 (WD 81 (WD 185 (jI 263047 0x20e299d127c21810f) (jI 131977 0x403150e0cfc0b3c0810f)) (jI 2663436 (n75 ["$ydV%O8+FchD@E=v","J~:].J;#7jco//kn","j=R#7My+K_E)|IB("]))) (WD 91 (nBk (n75 ["$7*|8K%O&MvIEjj","]F=^D)oM|JxiW,U","\\V5P7aC:8XA_9O"])) (WD 39 (nV 0x4042d17e495a12805684a6bffc856fce15c948606f70b494b40d428709d8a7d7) (WD 40 (nO 0x24229085dffe81688150334) (WD 41 (nAG (n75 [",EK^]2d>rbVfwI",",tqE5sbLd0a1Ap","Yw.l<7[`f)&y(P"])) (WD 42 (nO 0x24229085ddfe816a8150334) (WD 43 (WD 81 (WD 186 (jI 263047 0x20e297d11fc83810f) (jI 133001 0x200018a7ff6825800821)) (jI 2663180 (n75 [":+}k#Px*JH`s['+v\\","vc3^~sCIQDGJ(=HID","qn:j1,_<j>cUw6w"]))) (WD 92 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`S,1","urKkFd)7F989p~;"])) (WD 45 (nV 0x4042d17e495a12805684a6bbfc856fba15c94e606f70b494b40d428709d8a7d7) (WD 46 (nO 0x24229085d9fe816e8150334) (WD 47 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?FI*P4k~#_","cmAe7e6&},^{;s"])) (WD 48 (nO 0x24229085d7fe81708150334) (WD 49 (WD 81 (WD 187 (WS 13 7 0x45d982884a430610983dc0c) (jI 133001 0x200018a77f691f800e21)) (jI 2663180 (n75 [":+}k#Px*JH`s['+v\\","vc3^~sCIQDC]GD\\7f","|cz\\mn:7ac)0i]G"]))) (WD 93 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`S(P","'#=&\\tnj[B5)%_7"])) (WD 51 (nV 0x4042d17e495a12805684a6b7fc856fa615c954606f70b494b40d428709d8a7d7) (WD 52 (nO 0x24229085d3fe81748150334) (WD 53 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?FI*P4M%IW","'}f4>Du94ugIL="])) (WD 54 (nO 0x24229085d1fe81768150334) (WD 55 (jI 2102669 (n75 ["ABv+x+7mAjPiJn)","/o^h`iQ6}7.4ldu","o`d6k1K$$ov^~"])) (WD 94 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`S$n","51.>s)XBpK1u7@3"])) (WD 57 (nV 0x4042d17e495a12805684a6b3fc856f9215c95a606f70b494b40d428709d8a7d7) (WD 58 (nO 0x24229085cdfe817a8150334) (WD 59 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?FI*P4.(nN","I3/^E#YJGbor\\b"])) (WD 60 (nO 0x24229085cbfe817c8150334) (WD 61 (nMo 0x1268171229b408a6d01a05c6d8712da2fce17d14da0340bd9387e3b16fa6f43f7) (WD 95 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`R}1","B=zV.;Av)T.eG|/"])) (WD 63 (nV 0x4042146e00ec53905684a015a129abfe938fdf6dd058181bdc2a30ed0350a1da) (WD 64 (nAe 0x30a92171fe85841f0a86034f) (WD 65 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?FI*P3j,8E","iCT,K_=[ZOx@m+"])) (WD 66 (nAe 0x30a921717e85845f0a86034f) (WD 67 (nMo 0x1268171229b408a6d01a05c6d8712da2fcde7d14da0340bf1387e3b16fa6f43f7) (WD 96 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`RyO","OJkmDL*N?]*UX]*"])) (WD 69 (nV 0x4042146e00ec53905684a015a129aafe938fda6dd059981bdc2a30ed0350a1da) (WD 70 (nAe 0x30a921707e8584df0a86034f) (WD 71 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?FI*P3K0]=",".SxWR>|lm=$i}Q"])) (WD 72 (nAe 0x30a9216ffe85851f0a86034f) (WD 73 (jI 2102412 0x9340b9229b4114da0681736c38ada2fcdb7a29b40d02e08bd387e762df9bd0f817f) (WD 97 (nBk (n75 ["?8XDTiA_Yt,c(4q","X>T):rc>Z.3`Rum","\\W](Z\\p%Tf'Ei>&"])) (WD 75 (nV 0x4042146e00ec53905684a015a129a9fe938fd56dd05b181bdc2a30ed0350a1da) (WD 76 (nAe 0x30a9216efe85859f0a86034f) (WD 77 (nAG (n75 ["%@nP7ML|~Zutn~0","1UX0,?FI*P3+4&4","NdB%Xy`~$).82v"])) (jI 2393356 (n75 ["%D[V;%3b8Its>xh$",".Wf8`Eudu`<m':2A","4w]DP3xa#E|x3e"])))))))))))))))))))))))))))))))))))))))))))) (nJ2 0x90340bc08799f49133e92a340bcca886dc3a3f777f1414404ea5b29f6372f82ef)))) (nJ2 (n75 [".7IRb?I^7y>Y|>","EW(2iEuLiy$W+Y","J^FWDGr\\aRhZj#"])))) (WD 81 (WD 188 (WD 30 (WD 31 (nAe 0x598aa4f5bd085431482ef) (WD 33 (jI 2663437 (n75 ["x*vs>uhx.:rW#lc^","A5B%]tx*^5fk`h16","@8V$_@=cqDLqZF3j"])) (WD 34 (nN3 0x6205a68da720af84c4280ff) (WD 185 (jI 2503947 (n75 ["=f?TcT4Gj%I[(I*","Erwc\\]+E(+1^w=a","MC_vgN??%>0sU+v"])) (WD 36 (nKD 0x142a9fece2c4280a009a) (WD 83 (nAe 0x30a936ef4177dd85431482ef) (WD 39 (nN3 0x6205a68d9744829ec87010f) (WD 40 (nO 0x242293c4fd02d102a060a6e) (WD 41 (nN3 0x6205a68da7209fb0907010f) (WD 186 (jI 2503947 (n75 ["=f?TcT4Gj%I[(I*","Erwc\\]+E(*x8dB4","P*B_*i$P$JBq<,C"])) (WD 43 (nKD 0x142a7fed0254600a009a) (WD 84 (nAD 0x442149b67f5459901501814ae) (WD 45 (nEJ 0x444010d068d8fe8231b1c0721) (WD 46 (nO 0x242293b8fd02dd02a060a6e) (WD 47 (nEJ 0x444010d068da7e61602200721) (WD 187 (jI 2503947 (n75 ["=f?TcT4Gj%I[(I*","Erwc\\]+E(*cmQFb","O+XY/E{4{yZ+OVf"])) (WD 49 (nKD 0x142a5fed21f4900a009a) (WD 85 (nAD 0x442149b57f51da501501814ae) (WD 51 (nEJ 0x444010d068d87e832eb340721) (WD 52 (nO 0x242293acfd02e902a060a6e) (WD 53 (nEJ 0x444010d068da7e5b602380721) (jI 2393611 (n75 [",D*|qSTH<CJ)8W","l{T,Q{LnPtk>dg","EZ\\=851~)SvQ11"]))))))))))))))))))))))) (WD 33 (WD 80 (jI 2663435 (n75 ["}@]#~Y0`2y1}cl0","b(E@ZrJ,{'3hMRV","b9KE<U&5]sz|<%p"])) (WD 87 (jI 2528267 (n75 ["'X3@D#QdoJ=(S\\e","tIF\\4DUGb{:6~rD","0g1R]W=:OZ+HO7"])) (nJ2 (n75 [".7IRb?I^7y>Y|A","rF\\E@0v1njZl%A","D_l?oNbi)J553w"])))) (nJ2 0x90340bda29267d244cfa4c9510db8747ea1fe372f935f4404ea5b29f4681782ef))) (WD 88 (WD 34 (jI 399368 0x4028fff9c756b03d4142e) (WD 35 (jI 2233357 (n75 [")Urb5L[DwVd2aY#","_WaCe@@c<D|$+y%","HwAr<~5X5X<,cR["])) (WD 33 (jI 2262029 (n75 ["%U~qx24|J\\%kuWv","{~U,4sY]o2.C{kk","UqfC)yJD2a*e(aj"])) (WD 36 (jI 2364302 (n75 ["qXLjW40L4[@Zt%uxw","hE>I$.N`%iZABRbkz","4|6.Qs~B%cwOu@$%W"])) (WD 89 (WD 189 (WD 39 (nCw 0x20146fea0c929fc65452e) (WD 40 (nAD 0x442149b17f1850165d01814ae) (WD 41 (nKx 0x101a50674e8c147f8862e801fb027fc28147) (WD 42 (nAD 0x442149b17f1750166d01814ae) (WD 43 (nKx 0x101a50674e8c147f8862e801fb025fc28157) (WD 190 (WD 45 (nCw 0x20145fea1c91dfc95452e) (WD 46 (nAD 0x442149b17f1550168d01814ae) (WD 47 (nKx 0x101a50674e8c147f8862e801fb021fc28177) (WD 48 (nAD 0x442149b17f1450169d01814ae) (WD 49 (nKx 0x101a50674e8c147f8862e801fb01ffc28187) (WD 191 (WD 51 (nCw 0x20144fea2c911fcc5452e) (WD 52 (nAD 0x442149b17f125016bd01814ae) (WD 53 (nKx 0x101a50674e8c147f8862e801fb01bfc281a7) (WD 54 (nAD 0x442149b17f115016cd01814ae) (WD 55 (nKx 0x101a50674e8c147f8862e801fb019fc281b7) (WD 192 (WD 57 (nCw 0x20143fea3c905fcf5452e) (jI 2529036 (n75 ["%47TXnQ8|1#>,md,6","O09j'mi[0j+M81Ze&","EHrAcaZZQ>m3D9iB"]))) (nHl (n75 ["\\DNmOcbITYr{&\\j~","\\Ov`K(]JU*,^E=*S",")*.<3V3*+_gMBb"])))))))) (nHl (n75 ["\\DNmOcbITYr{&\\j~","\\Ov`K*G>G#B+6%bU",":P/`=[SkV41d_9"])))))))) (nHl (n75 ["\\DNmOcbITYr{&\\j~","\\Ov`K,128xVU%k>W","Ju1(G`tQ#cV{{k"])))))))) (nHl (n75 ["\\DNmOcbITYr{&\\j~","\\Ov`K.v%)qj}rTuY","[?2MQf:6Y9)~i;"]))) (jI 2557195 (n75 ["'oXpH08Bab[2|4","\\}4nL`5oh%~c1x","b$(=u.tb.s|&U."]))))))) (WD 33 (WD 183 (WD 34 (nCw 0x20147ff24a929fc05532e) (jI 2561292 (n75 ["0ZfgY@{Ud3D^qTYh","t&DtpB<*R_u>OM%c","YF>J+:S)'+jTYMk"]))) (jI 2561035 0x82826ac3a96303bc2cc5e344a6eee8a6eeecf98f171f67ea47e2b7627feef0b02ef)) (jI 2286476 0x8d09979e84d098914da08a6d9c160af43eee2df34fd6ca7cd09817f4bbbc10f)))) (WD 24 (jI 2528268 (n75 ["'Sc>F=68/$RBfpDF","):9h]$ADKqK35+KL","SHc3PHXQ^t\\Y,j"])) (nI 0x8308a2c1a)))))) (WD 29 (WD 193 (WD 27 (jI 2266124 0x45bb08d60b645259f49167d254d60b158f75d2117158f75e6fa966230749834f) (WD 37 (WD 194 (jI 394250 0x16128502242545fa184dfc04af) (WD 32 (WD 82 (WD 34 (jI 393868 0xa803ea000f6027fa0df905f854a806b) (WD 35 (nAe 0x30a92151bf09bf8342f5036f) (WD 36 (nCs 0x6289009300d7f20b7b092b00d7) (WD 195 (jI 393994 0x2043a282489513d384df820247) (WD 39 (nCs 0x12803f4836013ee838720ab8c92500d7) (WD 196 (jI 393994 0x2043a28248950fd584cf860257) (WD 41 (nGP 0x229d1036009efa0e3e414788448a01af) (WD 42 (nO 0x12114842a37f84b7f40b1c26b6) (WD 43 (nCs 0x31448049806bf904dd84027ab00d7) (WD 197 (nKY 0x6082808482542fd1e12bf858095f) (WD 45 (nGP 0x229d1036009e7a0e5e41278c448a01af) (WD 198 (nKY 0x6082808482541fd26127f878095f) (WD 47 (nGP 0x229d1036009dfa0e7e41178e448a01af) (WD 48 (nO 0x12114842a37f8487f40b4c26b6) (WD 49 (nCs 0x31448049806bf9041d8403fab00d7) (WD 199 (nKY 0x6082808482540fd2e11ff8b8095f) (WD 51 (nCt 0x851d080d8013afa0e9f3e1242429a) (WD 200 (nKY 0x469882808853ffd3611bf8d8095f) (WD 53 (nCt 0x851d080d80139fa0ebf3c1442429a) (WD 54 (nO 0x12114842a37f8457f40b7c26b6) (WD 55 (nCt 0x122221002130035ff3a6055459a) (jI 2262540 (n75 ["$^c^Y.Q#i+%Sv*N","h:gVMZU/svg$$f(","ypOV2JM#j\\maU"]))))))))))))))))))))))) (jI 2266124 0x22dd846b05b2292cfa48b3e92eb1ee8a9662a908b8ac7bad7fcd60b0dff0749834f)) (WD 31 (jI 2233357 (n75 ["$\\E8`60:Qp7{`x=M","9Ro)9}M1kTn5Z@?<","A7\\$_:_FN1:p[_i"])) (WD 34 (nAG (n75 [",EK^]2d>rbVfwI",",tqE5sbLd0a28D","/&_IOtz(f,Ndp'"])) (WD 201 (WD 35 (nO 0x121148429f7f07c277fa059ab6) (WD 36 (nAG (n75 ["X0XC'qr8u)Ux}cQ","Io`=EA2DVL99%Sl","?;bG:|X_M=MD|ja"])) (WD 91 (nRQ (n75 ["%7HWe`DqsybR&;|","y/~.?::8S^RYtOj","woN^VE~CA8uqrB"])) (WD 39 (nAH 0x1008428dc00ec53882b425005684a507fb037b87d4287cb49c7ecdb74145d18769b) (WD 40 (nO 0x121148429f7f07c263fa05aeb6) (WD 41 (nAG (n75 ["X0XC'qr8u)Ux}cQ","Io`=EA2DVL99%Sl",":\\ofZlBJ;j&pXfc"])) (WD 42 (nO 0x121148429f7f07c25bfa05b6b6) (WD 43 (nRf (n75 ["$/WJv15@=zXW<K:b","[BO4b%nT:p`EBXSc","Hg.3gjcPRy,7[L"])) (WD 92 (nRQ (n75 ["%7HWe`DqsybR&;|","y/~.?::8S^RYtOj","woN@9T4$b#A[*4"])) (WD 45 (nAH 0x1008428dc00ec53882b425005684a507fb037b87d4287c949c7eb9b74148d18769b) (WD 46 (nO 0x121148429f7f07c24bfa05c6b6) (WD 47 (nAG (n75 ["X0XC'qr8u)Ux}cQ","Io`=EA2DVL99%Sl","5([CJF^C%hz7d*A"])) (WD 48 (nO 0x121148429f7f07c243fa05ceb6) (WD 49 (nRf (n75 ["$/WJv15@=zXW<K:b","[BO4b%nT:p`EBXSc","Hg.3W[a=20#tjv"])) (WD 93 (nRQ (n75 ["%7HWe`DqsybR&;|","y/~.?::8S^RYtOj","woM|wbDc=l{v;s"])) (WD 51 (nAH 0x1008428dc00ec53882b425005684a507fb037b87d4287c749c7ea5b7414bd18769b) (WD 52 (nO 0x121148429f7f07c233fa05deb6) (WD 53 (nAG (n75 ["X0XC'qr8u)Ux}cQ","Io`=EA2DVL99%Sl","/QF{9{z;lgqYoJz"])) (WD 54 (nO 0x121148429f7f07c22bfa05e6b6) (WD 55 (nRf (n75 ["$/WJv15@=zXW<K:b","[BO4b%nT:p`EBXSc","Hg.3GL_(lAwVzE"])) (WD 94 (nRQ (n75 ["%7HWe`DqsybR&;|","y/~.?::8S^RYtOj","woM^ZpUEtZ[6LW"])) (WD 57 (nAH 0x1008428dc00ec53882b425005684a507fb037b87d4287c549c7e91b7414ed18769b) (jI 2261772 (n75 ["'PL}xXDD;|xbPO=","`W|afXVf*i27?(W","V9iSHy:BU9kUjc"])))))))))))))))))))))))) (jI 2556939 (n75 ["(/a./B,C:@i9nl","'U%<8>S5=R`%u;",":/c(dq1w,sGU`i"]))))))) (WD 23 (nJ2 0x90340bda29267d244cfa4a8d02f32a21b70e8fddaf96ca702be8809d6372f82ef) (jI 2262028 (n75 ["Lvu$CHiI<<G=Jb","d>TD^pMqe1\\4hl","MPbQ(wXmXgxg,x"]))))) (jI 2265868 0x25bb11ac17914013d9f492cfa4d3582cac7ba54b31a908b958f7540f83a4cc17)) (jI 2265867 0x12dd88d60bc8a011e6b05958f74a9663521172b1eebc9ecfa4d83a4c1a7)))
  ⟨⟨⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q3,⟨q4,q5⟩⟩⟩,⟨⟨q6,⟨q9,q10⟩⟩,⟨q11,⟨q12,q13⟩⟩⟩⟩,⟨⟨⟨q15,⟨q19,q20⟩⟩,⟨q21,⟨q23,q24⟩⟩⟩,⟨⟨q25,⟨q26,q27⟩⟩,⟨⟨q28,q29⟩,⟨q30,q31⟩⟩⟩⟩⟩,⟨⟨⟨⟨q32,⟨fi,gb⟩⟩,⟨gp,⟨g7,eo⟩⟩⟩,⟨⟨g9,⟨eN,fs⟩⟩,⟨gi,⟨fu,gr⟩⟩⟩⟩,⟨⟨⟨eg,⟨g8,ef⟩⟩,⟨fM,⟨e5,e7⟩⟩⟩,⟨⟨eU,⟨uiW,ukR⟩⟩,⟨⟨uey,eD⟩,⟨eL,eT⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨eF,⟨eM,eJ⟩⟩,⟨uig,⟨gq,eR⟩⟩⟩,⟨⟨ei,⟨eB,eV⟩⟩,⟨ee,⟨fN,el⟩⟩⟩⟩,⟨⟨⟨eH,⟨uj4,uju⟩⟩,⟨fh,⟨fb,fH⟩⟩⟩,⟨⟨fk,⟨go,eK⟩⟩,⟨⟨eh,fo⟩,⟨fv,e8⟩⟩⟩⟩⟩,⟨⟨⟨⟨fQ,⟨e9,g6⟩⟩,⟨gh,⟨gy,fD⟩⟩⟩,⟨⟨gx,⟨fz,ew⟩⟩,⟨⟨gl,gz⟩,⟨eA,eQ⟩⟩⟩⟩,⟨⟨⟨fW,⟨eW,gm⟩⟩,⟨e6,⟨eC,aT⟩⟩⟩,⟨⟨bZ,⟨dU,aV⟩⟩,⟨⟨bF,aF⟩,⟨dL,aK⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨cv,⟨aO,ci⟩⟩,⟨bQ,⟨aZ,aS⟩⟩⟩,⟨⟨bH,⟨dN,cB⟩⟩,⟨bE,⟨bM,aN⟩⟩⟩⟩,⟨⟨⟨aM,⟨aP,cZ⟩⟩,⟨aR,⟨c9,ba⟩⟩⟩,⟨⟨dD,⟨aB,ap⟩⟩,⟨⟨cT,dM⟩,⟨cq,aX⟩⟩⟩⟩⟩,⟨⟨⟨⟨bD,⟨cW,bP⟩⟩,⟨cy,⟨be,am⟩⟩⟩,⟨⟨cO,⟨bJ,dp⟩⟩,⟨aq,⟨aI,cU⟩⟩⟩⟩,⟨⟨⟨dj,⟨bL,bu⟩⟩,⟨cw,⟨dk,bq⟩⟩⟩,⟨⟨bt,⟨dK,aL⟩⟩,⟨⟨aW,dW⟩,⟨cx,bx⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨aQ,⟨a_,av⟩⟩,⟨bA,⟨dV,bj⟩⟩⟩,⟨⟨bo,⟨bB,aw⟩⟩,⟨dA,⟨b7,cQ⟩⟩⟩⟩,⟨⟨⟨b9,⟨bV,bl⟩⟩,⟨bC,⟨cm,dB⟩⟩⟩,⟨⟨dJ,⟨aY,bm⟩⟩,⟨⟨dY,aG⟩,⟨aU,di⟩⟩⟩⟩⟩,⟨⟨⟨⟨dZ,⟨bN,bW⟩⟩,⟨dP,⟨cP,bO⟩⟩⟩,⟨⟨aJ,⟨dF,aA⟩⟩,⟨⟨dQ,bf⟩,⟨ch,cN⟩⟩⟩⟩,⟨⟨⟨aH,⟨dC,bK⟩⟩,⟨cj,⟨bI,dI⟩⟩⟩,⟨⟨bG,⟨ao,aD⟩⟩,⟨⟨cH,dH⟩,⟨cF,aC⟩⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem Kaq {j:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (tw:(e+u)%4=0) :
 0<=46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine ai (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - tw;omega
  ·clear * - tw;omega
  ·clear * - g0;omega
  ·clear * - wi;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - zl;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
 ·refine aj (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - ge gd;omega
  ·clear * - far;omega
  ·clear * - far;omega
  ·clear * - bd73;omega
 ·refine ak (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - so;omega
  ·clear * - ord;omega
  ·clear * - tw;omega
  ·clear * - tw;omega
  ·clear * - zz;omega
  ·clear * - ve iv ii;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd;omega
 ·refine al (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - er gd zd;omega
  ·clear * - er gd zd;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPayNil73
