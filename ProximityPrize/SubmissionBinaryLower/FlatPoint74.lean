import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.FlatCuts72
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.T60
private abbrev NW {α:Type}:=@Lean.RArray.branch α
private abbrev WJ {α:Type}:=@Lean.RArray.leaf α
private abbrev LA:=Int.Internal.Linear.Expr.add
private abbrev _qs:=Int.Internal.Linear.Expr.sub
private abbrev vH:=Int.Internal.Linear.Expr.neg
private abbrev _qm:=Int.Internal.Linear.Expr.mulL
private abbrev Pk:=Int.Internal.Linear.Expr.num
private abbrev _qv:=Int.Internal.Linear.Expr.var
private abbrev Nq (q:ℤ) (i:Nat):Int.Internal.Linear.Expr:= .mulL q (.var i)
private abbrev _qd (i:Nat):Int.Internal.Linear.Expr:= .neg (.var i)
private abbrev Vk:=ProximityPrize.SubmissionBinaryLower.ugQ.Lh.alt
private abbrev _qp:=ProximityPrize.SubmissionBinaryLower.ugQ.Lh.both
private abbrev OW (e:Int.Internal.Linear.Expr):ProximityPrize.SubmissionBinaryLower.ugQ.Lh:= .le (.num 0) e
private abbrev TL (e:Int.Internal.Linear.Expr):Lean.RArray ProximityPrize.SubmissionBinaryLower.ugQ.Lh:= .leaf (.le (.num 0) e)
namespace Cvt0FlatPoint74
def BM:=ProximityPrize.SubmissionBinaryLower.ugQ.Lh.le
def BN:=ProximityPrize.SubmissionBinaryLower.ugQ.Lh.lt
def AS:=_qv 0
def A6:=_qv 1
def Am:=_qv 2
def A7:=_qv 3
def AG:=_qv 4
def A8:=_qv 5
def AU:=_qv 6
def A4:=_qv 7
def AK:=_qv 8
def AE:=_qv 9
def AB:=_qv 10
def AY:=_qv 11
def A1:=_qv 12
def AM:=_qv 13
def AC:=_qv 14
def AD:=_qv 15
def AA:=_qv 16
def AI:=_qv 17
def AN:=_qv 18
def AT:=_qv 19
def AW:=_qv 20
def AQ:=_qv 21
def A2:=_qv 22
def Ak:=_qv 23
def Ar:=_qv 24
def Ax:=_qv 25
def BH:=_qv 26
def BI:=_qv 27
def Ai:=_qd 0
def Af:=_qd 1
def Aj:=_qd 2
def Ah:=_qd 3
def Ag:=_qd 4
def Ad:=_qd 5
def AV:=_qd 6
def Ae:=_qd 7
def Ac:=_qd 8
def AP:=_qd 9
def AF:=_qd 10
def A9:=_qd 11
def Aa:=_qd 12
def A3:=_qd 13
def AH:=_qd 14
def AZ:=_qd 15
def AJ:=_qd 16
def AR:=_qd 17
def AO:=_qd 18
def AL:=_qd 19
def A0:=_qd 20
def AX:=_qd 21
def A5:=_qd 22
def Al:=_qd 23
def BK:=_qd 24
def BL:=_qd 25
def BJ:=_qd 26
def An:=WJ (Vk (OW A3) (OW (LA (vH (Pk 1)) AM)))
def Ao:=WJ (Vk (OW AZ) (OW (LA (vH (Pk 1)) AD)))
def Ap:=WJ (Vk (OW (LA (vH (Pk 1)) Ai)) (OW AS))
def Aq:=WJ (Vk (OW Ah) (OW (LA (vH (Pk 1)) A7)))
def As:=WJ (Vk (OW AX) (OW (LA (vH (Pk 1)) AQ)))
def At:=WJ (Vk (OW AV) (OW (LA (vH (Pk 1)) AU)))
def Ay:=TL (LA (LA (LA (LA (Nq 2 8) AP) (Nq 3 0)) Af) (Nq (-4) 2))
def Az:=WJ (Vk (OW AH) (OW (LA (vH (Pk 1)) AC)))
def BA:=WJ (Vk (OW AO) (OW (LA (vH (Pk 1)) AN)))
def BB:=WJ (Vk (OW A0) (OW (LA (vH (Pk 1)) AW)))
def BC:=TL (LA (LA (LA (Pk 1) A9) A1) (Nq 2 13))
def BD:=WJ (Vk (OW Aj) (OW (LA (vH (Pk 1)) Am)))
def BF:=WJ (Vk (OW Ag) (OW (LA (vH (Pk 1)) AG)))
def Au:=TL (LA (LA (Pk 1) Ai) Aj)
def BG:=TL (LA (LA (LA (Pk 1) Aj) (Nq 2 3)) A4)
def Av:=TL (LA (Pk 1) Ah)
def Aw:=TL (LA AS Af)
end Cvt0FlatPoint74
open Cvt0FlatPoint74
open ucl
variable {i b v k r e w g a z u n D d χ:ℤ}
namespace F74A0
open ugQ
private def Xo:Lean.RArray Lh:=(NW 30 (NW 15 (NW 7 (NW 3 (NW 1 (TL AC) (NW 2 (TL (LA AP AC)) (TL AE))) (NW 5 (NW 4 (TL AN) (TL (LA (LA (Pk 1) AH) AO))) (NW 6 (TL A1) (TL (LA (Pk 1) Aa))))) (NW 11 (NW 9 (NW 8 (TL (LA (LA (Nq (-2) 4) Aa) AA)) (TL AG)) (NW 10 (TL AA) (TL (LA AC AD)))) (NW 13 (NW 12 (TL (LA (LA (LA (LA AP (Nq 3 14)) (Nq 2 15)) (Nq (-4) 18)) AL)) (TL AK)) (NW 14 (TL A2) (TL (LA (Nq (-32) 2) AM)))))) (NW 22 (NW 18 (NW 16 (TL (LA (Nq 32 2) A3)) (NW 17 (TL (LA (Nq (-32) 7) A2)) (TL (LA (Nq 32 7) A5)))) (NW 20 (NW 19 (TL (LA (LA Am (Nq (-2) 3)) Ae)) BG) (NW 21 (TL (LA (LA (LA (LA AD AJ) AR) AT) A2)) (TL (LA (LA (LA (LA AZ AA) AI) AL) A5))))) (NW 26 (NW 24 (NW 23 (TL (LA (LA (Nq (-8) 6) A1) AI)) (TL (LA (LA (LA (Pk 1) (Nq 8 6)) Aa) AR))) (NW 25 (TL (LA (LA (LA A6 (Nq (-8) 6)) (Nq 2 12)) AI)) (TL (LA (LA (LA (LA (Pk 2) A6) (Nq 8 6)) (Nq (-2) 12)) AR)))) (NW 28 (NW 27 (TL (LA (LA (LA (LA (LA (Nq (-4458) 3) (Nq (-1600) 6)) (Nq (-4458) 7)) AY) (Nq 200 12)) (Nq 200 17))) (TL AW)) (NW 29 (TL (LA (LA AC AA) (Nq (-2) 20))) (TL (LA (Pk 1) AX))))))) (NW 45 (NW 37 (NW 33 (NW 31 (TL (LA (Nq 2 0) AF)) (NW 32 (TL (LA (Nq (-2) 0) AB)) (TL (LA (LA (Pk 1) AB) AW)))) (NW 35 (NW 34 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA Ac AB) A1) A3) AA) AT) (Nq (-4) 20)) AQ) A5)) (OW (LA (LA (LA Af AB) AM) AR)))) (TL A8)) (NW 36 (TL A3) (TL AM)))) (NW 41 (NW 39 (NW 38 (TL (LA (LA AC AA) AL)) (TL (LA (LA AC AD) AT))) (NW 40 (WJ (Vk (OW AO) (_qp (OW (LA (vH (Pk 2)) AA)) (OW AL)))) (WJ (Vk (OW AL) (Vk (OW (LA (vH (Pk 1)) AC)) (OW (LA (vH (Pk 2)) AK))))))) (NW 43 (NW 42 (WJ (Vk (OW Aa) (OW (LA AH AO)))) (TL (LA (LA (LA (Nq (-1600) 6) AY) (Nq 200 12)) (Nq 200 17)))) (NW 44 (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) Af) (Nq (-88) 5)) (Nq 13 9)) (Nq (-78) 10)) A9) (Nq 85 12)) (Nq 101 13)) (Nq (-389) 14)) (Nq (-201) 15)) (Nq (-86) 16)) (Nq 573 18)) (Nq 68 19))) (WJ (Vk (OW (LA (vH (Pk 1)) AV)) (OW AU))))))) (NW 52 (NW 48 (NW 46 (WJ (Vk (OW (LA (vH (Pk 1)) Af)) (OW A6))) (NW 47 Az Ao)) (NW 50 (NW 49 BA (WJ (Vk (OW (LA (vH (Pk 2)) AL)) (OW (LA (Pk 1) AT))))) (NW 51 (WJ (Vk (OW (LA (Pk 7) AJ)) (OW (LA (vH (Pk 8)) AA)))) (WJ (Vk (OW (LA (LA (LA (LA (Pk 5) AS) AF) AH) AJ)) (OW (LA (LA (LA (LA (vH (Pk 6)) Ai) AB) AC) AA))))))) (NW 56 (NW 54 (NW 53 (WJ (Vk (OW (LA (vH (Pk 1)) Ah)) (OW A7))) (WJ (Vk (OW (LA (LA (LA (vH (Pk 1)) (Nq (-2) 14)) AZ) (Nq 2 18))) (OW (LA (LA (Nq 2 14) AD) (Nq (-2) 18)))))) (NW 55 (WJ (Vk (OW (LA (Pk 4) A0)) (OW (LA (vH (Pk 5)) AW)))) Ap)) (NW 58 (NW 57 (WJ (Vk (OW Aa) (OW (LA (vH (Pk 1)) A1)))) (WJ (Vk (OW (LA (Pk 2) AL)) (OW (LA (vH (Pk 3)) AT))))) (NW 59 (WJ (Vk (OW (LA (Pk 1) AZ)) (OW (LA (vH (Pk 2)) AD)))) At))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x800c442a04301876182e3c744c72045a18328013543a38501c200826341e4028402a003c406600665040300a40643c4c385c1010300e2c345842401238163c14480880004042404a4c4a442c506c4c2a801e801d4428801c801b801a2018801980184038800538084c4c307048064c50801704321444801680024c6248604c4f80153852284280140c688012241680118010800f2840800e800d404e2050800b800a80098008800180033c282c548007344818582404800634463c5e3052300c3c6a8004484e3800581a 0x1c00c04b00000900ca228431030b2b0d4037a83f00000000100ca843000000000a228431000000000a22845b000000001c00c853000000001202bc1700000c14cc17ac55000000000808c00f000000002427bc5f000000000c2cac3500000207ce13d8210a87601bd41ed04100000900ca22845b000000001c00c80900000900ca228433000000001202cc170000001bd41ed04100000c14cc2cc42f000000002015d03900000d11d62aa841000000000a228433000000002a1dd037000002074e12d823000000001a23ac55000000001a238c69000000000037a83f000000000c2cc42f000000000c17ac550000000012019445
  (pS 44 (pC 20838 11 0x245c40a61110d954166711e6f26e4b50431b06529954abc282e5645614a41b04d16b1262c5785d805d59fd6185404605806a0c7313997448a105e1750174545ea23a21a6295785c4b34d900a8886caa0b3388f376d89b82903c74754854c2221a12a57859171b317eda0110d694ef1f92cce23cde6dc96a086360ca52129578505cac8ac29483609a2d624958af0bb17448a105e1757c880b00c818e6273017567f587e5eaf85a245e1720174545ea23a21a4a95785c405970884544434252af0b800ef1811511a48be1a12a4d785bd4ae5a) (pC 22374 13 0x348745471d5654baad7bee5292570ceb61d351027263d1d26d40ada92d2d5790e13a0d2552d1df32dc24d27358ad87854409c98f4749b656d496962bc8709d148d255911d454aa9495433ad87c209ee95644750a05a12562b61f41a4aa5a3be652d6a4675b0f8413dd2a968ea19684956ad87d14806aaa5aab5ee26727dc256ab61f74203eb0a8bad482896d49cd62bc29a4f2e4d217d51a9a59558cebc2b02e30b4915daf217d5180d631f005a561af0b68d228de556bd4d8d74d4f460bc2b02e30b4b75e349f5445824f0b649a4e6b0675e17818f45ab0211f6f4906da4e249cb4bd5e6313a0d25288b0516a48be5013160cebc281f48b8afd45d6a41448098b15e17b0356307d011945053152bfb0e2783ca689461683a92c5d0ede905013152bc2d020db5445828b12039a9e1aaf1368d27972690857dbd34b3ab19d785bc014ec60a291920f60a732ac6d7ce1fc3a1a39bc8f69b428bc2f401a8e64c286727c2b70c5a1af1789e4358c603580ce4c8b8f1a569bac7f2fdf23afe6da794d128c2d03575146e1533c24f5b95ad5785a1bb56221a087619aa848e20a12c4ef1b963f83cdd02b62eb29f500119272b56afec389d22d367160c0119e13a3d04497a916e761407f5f30e673b138413dd22d36715832920df8284b9b5ebb7f13a2f00d60c19c9111c4142569bac7f2f93b8d214c4bc5614cc9187dca7212ea03faf9c05f8719c37425e2886821d866ca123882ceb53bc6e58fe0f374507526eb8506501ad4abc29aba8a370c99e127adcad6abc2ee34b745828b52ca5399d58cebc2e104f74ea4dd16ab2d09cceb55e1741abab2d7ae0af13294385dd7a8528538b5103420bc2ea))
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (KX:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (AbA:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl:-(k-r+w)<=D \/k-r+w<=D):
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have sm0:=mid.small g0
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=(-b)+i:=OB bi
 have f2:0<=b:=OB bn
 have f3:0<=v:=OB vn
 have f4:0<=1+(-i)+(-v):=OB iv
 have f5:0<=e:=OB en
 have f6:0<=1+(-e):=OB eu
 have f7:0<=(-2)*((r-e)/2)+(-e)+r:=OB er
 have f8:0<=((r-e)/2):=OE er rn en eu
 have f9:0<=r:=OB rn
 have MX:0<=i+k:=OB ki
 have Pt:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=OB so
 have ZO:0<=a:=OB an
 have Mv:0<=z:=OB zn
 have Qf:0<=(-32)*(g/32)+g:=OB gd
 have Rc:0<=(32)*(g/32)+(-g):=OB gd
 have TZ:0<=(-32)*(z/32)+z:=OB zd
 have OO:0<=(32)*(z/32)+(-z):=OB zd
 have W8:0<=(g/32)+(-2)*(((g-z)/32)/2)+(-(z/32)):=OC gd zd
 have MQ:0<=1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32):=OC gd zd
 have Ko:0<=k+(-r)+(-u)+w+z:=OB ord
 have Om:0<=(-k)+r+u+(-w)+(-z):=OB ord
 have RF:0<=(-8)*((e+u)/8)+e+u:=OB tw
 have Uw:0<=1+(8)*((e+u)/8)+(-e)+(-u):=OB tw
 have VQ:0<=D+(-8)*((e+u)/8)+(2)*e+u:=OE tw en eu lo
 have Xt:0<=2+D+(8)*((e+u)/8)+(-2)*e+(-u):=OE tw en eu lo
 have PA:0<=(-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u:=OC KX zd
 have Vu:0<=xx:=OB xn
 have Z9:0<=i+r+(-2)*xx:=OB xu
 have f29:0<=1+(-y0):=OB yu
 have Qb:0<=(2)*(χ/2)+(-χ):=OB xe
 have Rm:0<=(-2)*(χ/2)+χ:=OB xe
 have yQ:0<=1+χ+xx:=OB xl
 have XJ:(0<=(-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/0<=(-D)+χ+g+(-u)):=OB tie
 have Zc:0<=(uhd i v r w g):=OB sn
 have Xc:0<=(-g):=OB g0
 have WH:0<=g:=OB g0
 have ZC:0<=i+r+(-w):=OB wi
 have kG:0<=i+k+w:=OD zero ki ii
 have tH:(0<=(-v) \/(0<=(-2)+r/\ 0<=(-w))):=OE z3 vn iv ii
 have f40:(0<=(-w) \/(0<=(-1)+i \/0<=(-2)+a)):=OC OJ g0
 have f41:(0<=(-e) \/0<=(-i)+(-v)):=OD src g0 eu
 have qG:0<=(-1600)*((e+u)/8)+d+(200)*e+(200)*u:=OF KX gd zd g0 zn
 have XW:0<=(-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w:=OB KG
 have f44:(0<=(-1)+(-((e+u)/8)) \/0<=((e+u)/8)):=OB ii
 have Sc:(0<=(-1)+(-D) \/0<=D):=OB ii
 have f46:(0<=(-i) \/0<=(-1)+i):=OB ii
 have Oy:(0<=(-k) \/0<=(-1)+k):=OB ii
 have ZE:(0<=(-v) \/0<=(-1)+v):=OB ii
 have Sp:(0<=(-2)+(-w) \/0<=1+w):=OB ii
 have f50:(0<=7+(-r) \/0<=(-8)+r):=OB ii
 have f51:(0<=5+(χ/2)+(-χ)+(-i)+(-r) \/0<=(-6)+(-(χ/2))+χ+i+r):=OB ii
 have f52:(0<=(-1)+(-(((g-z)/32)/2)) \/0<=(((g-z)/32)/2)):=OB ii
 have f53:(0<=(-1)+(-2)*i+(-k)+(2)*v \/0<=(2)*i+k+(-2)*v):=OB ii
 have f54:(0<=4+(-xx) \/0<=(-5)+xx):=OB ii
 have f55:(0<=(-1)+(-(χ/2)) \/0<=(χ/2)):=OB ii
 have f56:(0<=(-e) \/0<=(-1)+e):=OB ii
 have f57:(0<=2+(-w) \/0<=(-3)+w):=OB ii
 have f58:(0<=1+(-k) \/0<=(-2)+k):=OB ii
 have f59:(0<=(-((e+u)/8)) \/0<=(-1)+((e+u)/8)):=OB ii
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf (uhd i v r w g)) (.branch 7 (.leaf ((e+u)/8)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf r)))) (.branch 20 (.branch 18 (.leaf u) (.branch 19 (.leaf v) (.leaf w))) (.branch 21 (.leaf xx) (.branch 22 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,MX⟩⟩,⟨⟨Pt,ZO⟩,⟨Mv,Qf⟩⟩⟩⟩,⟨⟨⟨Rc,⟨TZ,OO⟩⟩,⟨⟨W8,MQ⟩,⟨Ko,Om⟩⟩⟩,⟨⟨⟨RF,Uw⟩,⟨VQ,Xt⟩⟩,⟨⟨PA,Vu⟩,⟨Z9,f29⟩⟩⟩⟩⟩,⟨⟨⟨⟨Qb,⟨Rm,yQ⟩⟩,⟨⟨XJ,Zc⟩,⟨Xc,WH⟩⟩⟩,⟨⟨⟨ZC,kG⟩,⟨tH,f40⟩⟩,⟨⟨f41,qG⟩,⟨XW,f44⟩⟩⟩⟩,⟨⟨⟨Sc,⟨f46,Oy⟩⟩,⟨⟨ZE,Sp⟩,⟨f50,f51⟩⟩⟩,⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,f59⟩⟩⟩⟩⟩⟩
end F74A0
namespace F74A1
open ugQ
private def Xo:Lean.RArray Lh:=(NW 29 (NW 14 (NW 7 (NW 3 (NW 1 (TL AM) (NW 2 (TL AK) (TL AI))) (NW 5 (NW 4 (TL (LA (LA (Pk 1) A3) AR)) (TL AY)) (NW 6 (TL (LA (Pk 1) A9)) (TL (LA (LA (Nq 2 4) AY) AZ))))) (NW 10 (NW 8 (TL (LA (LA (Nq (-2) 4) A9) AD)) (NW 9 (TL AG) (TL AD))) (NW 12 (NW 11 (TL (LA AM AC)) (TL (LA (LA (LA (LA Ac (Nq 3 13)) (Nq 2 14)) (Nq (-4) 17)) AO))) (NW 13 (TL A4) (TL AQ))))) (NW 21 (NW 17 (NW 15 (TL (LA (Nq 32 2) Aa)) (NW 16 (TL (LA (Nq (-32) 6) AQ)) (TL (LA (Nq 32 6) AX)))) (NW 19 (NW 18 (TL (LA (LA (LA (Pk 1) Aj) (Nq 2 3)) AU)) (TL (LA (LA (LA (LA AC AZ) AJ) AN) AQ))) (NW 20 (TL (LA (LA (LA (LA AH AD) AA) AO) AX)) (TL (LA (Pk 1) A6))))) (NW 25 (NW 23 (NW 22 (TL (LA (LA (Nq (-8) 5) AY) AA)) (TL (LA (LA (LA (Pk 1) (Nq 8 5)) A9) AJ))) (NW 24 (TL (LA (LA (LA A6 (Nq (-8) 5)) (Nq 2 11)) AA)) (TL (LA (LA (LA (LA (Pk 2) A6) (Nq 8 5)) (Nq (-2) 11)) AJ)))) (NW 27 (NW 26 (TL (LA (LA (LA (LA (LA (Nq (-4458) 3) (Nq (-1600) 5)) (Nq (-4458) 6)) AB) (Nq 200 11)) (Nq 200 16))) (TL AT)) (NW 28 (TL (LA (LA AM AD) (Nq (-2) 19))) (TL (LA (Pk 1) A0))))))) (NW 44 (NW 36 (NW 32 (NW 30 (TL (LA (Nq 2 0) AP)) (NW 31 (TL (LA (Nq (-2) 0) AE)) (TL (LA (LA (Pk 1) AE) AT)))) (NW 34 (NW 33 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA Ae AE) AY) Aa) AD) AN) (Nq (-4) 19)) AW) AX)) (OW (LA (LA (LA Af AE) A1) AJ)))) (TL Aa)) (NW 35 (TL A1) (TL (LA (LA AM AD) AO))))) (NW 40 (NW 38 (NW 37 (TL (LA (LA AM AC) AN)) (WJ (Vk (OW AR) (_qp (OW (LA (vH (Pk 2)) AD)) (OW AO))))) (NW 39 (TL (LA (LA (LA (Nq (-1600) 5) AB) (Nq 200 11)) (Nq 200 16))) (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) (Nq (-141) 1)) (Nq (-141) 9)) AF) (Nq 520 11)) (Nq 241 12)) (Nq (-948) 13)) (Nq (-341) 14)) (Nq (-661) 15)) (Nq 1211 17)) (Nq 325 18)) (Nq 129 21))))) (NW 42 (NW 41 As (WJ (Vk (OW (LA (vH (Pk 1)) Ad)) (OW A8)))) (NW 43 Ap (WJ (Vk (OW (LA (Pk 1) AZ)) (OW (LA (vH (Pk 2)) AD)))))))) (NW 51 (NW 47 (NW 45 (WJ (Vk (OW A9) (OW (LA (vH (Pk 1)) AY)))) (NW 46 (WJ (Vk (OW AL) (OW (LA (vH (Pk 1)) AT)))) (WJ (Vk (OW Ad) (OW (LA (vH (Pk 1)) A8)))))) (NW 49 (NW 48 BA An) (NW 50 At (WJ (Vk (OW (LA (Pk 3) Ad)) (OW (LA (vH (Pk 4)) A8))))))) (NW 55 (NW 53 (NW 52 (WJ (Vk (OW (LA (vH (Pk 2)) Ah)) (OW (LA (Pk 1) A7)))) (WJ (Vk (OW (LA (Pk 15) Ai)) (OW (LA (vH (Pk 16)) AS))))) (NW 54 (WJ (Vk (OW (LA (LA (LA (LA (vH (Pk 1)) (Nq (-2) 13)) AH) (Nq 2 17)) AN)) (OW (LA (LA (LA (Nq 2 13) AC) (Nq (-2) 17)) AO)))) (WJ (Vk (OW (LA (Pk 29) AP)) (OW (LA (vH (Pk 30)) AE)))))) (NW 57 (NW 56 (WJ (Vk (OW (LA (Pk 14) Ai)) (OW (LA (vH (Pk 15)) AS)))) (WJ (Vk (OW (LA (Pk 4) Ad)) (OW (LA (vH (Pk 5)) A8))))) (NW 58 (WJ (Vk (OW (LA (vH (Pk 1)) AH)) (OW AC))) BF))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x8002800880058009381440260440541e3c122c083c264c5a0c223c0e800c387210102c0e284e800a246c0c6618223c40440480033436484630401430243c346a006e3446402438485420081c283280073414485e00544c3e3406042e5038244010743c460068484880123044402a145c801134003824801014708001800f800e3c4a2c2c541a386a5424800d186254263c5634605450800b142c1c18243a145214642002402c80062c58284c80040430444a80002c0a3042 0x12131a00c407000000002225ac59000000001e13b043000006084633a8330509a70652208431030c7507e81ccc35000000001a00c40700000d006423c44b000000000c108c6700001507e81ccc35000000002423c44b00000706522084310509a015521e8431000000000e0ca441000000000808bc0f00000a13402aa43d00000000002aa43d00000000281ccc35000000001001b817
  (pC 22374 15 0x4d1ea4038c0b6fc88b1648393c5b2d7f44b44da368a2400607132b143ba48be22c6a7c26fecb5f1a6b17214222a0638a94a91e4df6be133f8523854567625355524219805b0aee58d4f85159d894d52490d283105a7c2de2533e876c2ec49060a4f85a5881ba9a175a43a601ab2daa1a339fc2cae56263585a41b333aa1198337054f732ae2f19cfec05727139a3585a5d6908980643ccfecab2daa20b39fd805f2713900e65d057722a11c6b081666353f1227afd8c9c6e8159d06c05140ec64bca93e1713ed0d09413c480b6d04169fef11e4af4da5600385d0cfe16a5a95d2c68243488818e294fbed7c26e64572ff723d0895c33a86652f84c4372d2005e99fd95916ace761d76c52dbf241d39018a833b0e5a26d1b45e8d93d225f1941b1498a257874fe1c8ee6e4c02b3aba251552d4504149d87c5ea4128c8b444104a41c989b80aeb0ba815d59173449e621c19d87a8649234f6f4da43a03565b5438674ab2fc989190d012100bc6284f850d0111eaa9074e406b22b59cf85b1a0ca09e94989d3fc995cbffe4f6348e11e1a936d2524908e83751cbc2c6dcdc4819d9c489412299eaa908e9c80d6458339f0a327a52af1927cc12031527c29c9bc5f65af7a5c1dbd225d91cbc2eb8a5f9bbc0aece27970ddad11ec29c8684e0ac8ab75cac1cc7aaa8a6a880ce7c28c86ac8ab75c941f34f641242d2785e1bb06c0da921a105e17556759e4c92d241d3965d72f4d5d407f7294cf0fa2b1bd8f36c6859d999d510c4a0127a56458339f0b9a3584d41941b1498a53f5c7e5e272028a88861714a055d2d2005e82033b0e4aeb0ba815d591734494b8621e9d87a80a1a02400bd04067c28289402a2aa8a08253e1535464a0920882094189f124b139ae51906b93e13450bc2e005894d5249294188293e16f5c05728051418c9794a7c2d8ac4aeb0ba81c5c1172f4c4f310f0d5dc3e4d494fb434c14bc92baa0a5ffc631ba348f078d13d4f214be5f8d238ab4a840)
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (KX:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (AbA:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl:-(k-r+w)<=D \/k-r+w<=D):
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have sm0:=mid.small g0
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=b:=OB bn
 have f2:0<=v:=OB vn
 have f3:0<=1+(-i)+(-v):=OB iv
 have f4:0<=e:=OB en
 have f5:0<=1+(-e):=OB eu
 have f6:0<=(2)*((r-e)/2)+e+(-r):=OB er
 have f7:0<=(-2)*((r-e)/2)+(-e)+r:=OB er
 have f8:0<=((r-e)/2):=OE er rn en eu
 have f9:0<=r:=OB rn
 have MX:0<=i+k:=OB ki
 have Pt:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=OB so
 have ZO:0<=a:=OB an
 have Mv:0<=z:=OB zn
 have Qf:0<=(32)*(g/32)+(-g):=OB gd
 have Rc:0<=(-32)*(z/32)+z:=OB zd
 have TZ:0<=(32)*(z/32)+(-z):=OB zd
 have OO:0<=1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32):=OC gd zd
 have W8:0<=k+(-r)+(-u)+w+z:=OB ord
 have MQ:0<=(-k)+r+u+(-w)+(-z):=OB ord
 have Ko:0<=1+D:=OB lo
 have Om:0<=(-8)*((e+u)/8)+e+u:=OB tw
 have RF:0<=1+(8)*((e+u)/8)+(-e)+(-u):=OB tw
 have Uw:0<=D+(-8)*((e+u)/8)+(2)*e+u:=OE tw en eu lo
 have VQ:0<=2+D+(8)*((e+u)/8)+(-2)*e+(-u):=OE tw en eu lo
 have Xt:0<=(-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u:=OC KX zd
 have PA:0<=xx:=OB xn
 have Vu:0<=i+r+(-2)*xx:=OB xu
 have Z9:0<=1+(-y0):=OB yu
 have f29:0<=(2)*(χ/2)+(-χ):=OB xe
 have Qb:0<=(-2)*(χ/2)+χ:=OB xe
 have Rm:0<=1+χ+xx:=OB xl
 have yQ:(0<=(-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/0<=(-D)+χ+g+(-u)):=OB tie
 have XJ:0<=(-g):=OB g0
 have Zc:0<=g:=OB g0
 have Xc:0<=i+r+(-w):=OB wi
 have WH:0<=i+k+w:=OD zero ki ii
 have ZC:(0<=(-v) \/(0<=(-2)+r/\ 0<=(-w))):=OE z3 vn iv ii
 have kG:0<=(-1600)*((e+u)/8)+d+(200)*e+(200)*u:=OF KX gd zd g0 zn
 have tH:0<=(-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z:=OB KG
 have f40:(0<=(-z) \/0<=(-1)+z):=OB ii
 have f41:(0<=(-1)+(-((e+u)/8)) \/0<=((e+u)/8)):=OB ii
 have qG:(0<=(-1)+(-(χ/2)) \/0<=(χ/2)):=OB ii
 have XW:(0<=1+(-r) \/0<=(-2)+r):=OB ii
 have f44:(0<=(-e) \/0<=(-1)+e):=OB ii
 have Sc:(0<=(-xx) \/0<=(-1)+xx):=OB ii
 have f46:(0<=(-((e+u)/8)) \/0<=(-1)+((e+u)/8)):=OB ii
 have Oy:(0<=(-w) \/0<=(-1)+w):=OB ii
 have ZE:(0<=(-i) \/0<=(-1)+i):=OB ii
 have Sp:(0<=(-(z/32)) \/0<=(-1)+(z/32)):=OB ii
 have f50:(0<=3+(-((e+u)/8)) \/0<=(-4)+((e+u)/8)):=OB ii
 have f51:(0<=(-2)+(-(((g-z)/32)/2)) \/0<=1+(((g-z)/32)/2)):=OB ii
 have f52:(0<=15+(-(χ/2)) \/0<=(-16)+(χ/2)):=OB ii
 have f53:(0<=(-1)+(-2)*i+(-k)+(2)*v+w \/0<=(2)*i+k+(-2)*v+(-w)):=OB ii
 have f54:(0<=29+(-χ) \/0<=(-30)+χ):=OB ii
 have f55:(0<=14+(-(χ/2)) \/0<=(-15)+(χ/2)):=OB ii
 have f56:(0<=4+(-((e+u)/8)) \/0<=(-5)+((e+u)/8)):=OB ii
 have f57:(0<=(-1)+(-k) \/0<=k):=OB ii
 have f58:(0<=(-((r-e)/2)) \/0<=(-1)+((r-e)/2)):=OB ii
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf ((e+u)/8)) (.branch 7 (.leaf (z/32)) (.leaf a))) (.branch 9 (.leaf b) (.branch 10 (.leaf χ) (.leaf d))))) (.branch 16 (.branch 13 (.branch 12 (.leaf e) (.leaf g)) (.branch 14 (.leaf i) (.branch 15 (.leaf k) (.leaf r)))) (.branch 19 (.branch 17 (.leaf u) (.branch 18 (.leaf v) (.leaf w))) (.branch 20 (.leaf xx) (.branch 21 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨MX,Pt⟩,⟨ZO,Mv⟩⟩⟩⟩,⟨⟨⟨Qf,⟨Rc,TZ⟩⟩,⟨⟨OO,W8⟩,⟨MQ,Ko⟩⟩⟩,⟨⟨⟨Om,RF⟩,⟨Uw,VQ⟩⟩,⟨⟨Xt,PA⟩,⟨Vu,Z9⟩⟩⟩⟩⟩,⟨⟨⟨⟨f29,⟨Qb,Rm⟩⟩,⟨⟨yQ,XJ⟩,⟨Zc,Xc⟩⟩⟩,⟨⟨⟨WH,ZC⟩,⟨kG,tH⟩⟩,⟨⟨f40,f41⟩,⟨qG,XW⟩⟩⟩⟩,⟨⟨⟨f44,⟨Sc,f46⟩⟩,⟨⟨Oy,ZE⟩,⟨Sp,f50⟩⟩⟩,⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩⟩⟩⟩
end F74A1
namespace F74T0
open ugQ
private def Xo:Lean.RArray Lh:=(NW 27 (NW 13 (NW 6 (NW 3 (NW 1 (TL AD) (NW 2 (TL (LA AF AD)) (TL AB))) (NW 4 (TL AW) (NW 5 (TL (LA (LA (Pk 1) AZ) A0)) (TL (LA (Pk 1) A3))))) (NW 9 (NW 7 (TL (LA (LA (Nq 2 6) AM) AO)) (NW 8 (TL (LA (LA (Nq (-2) 6) A3) AN)) (TL AU))) (NW 11 (NW 10 (TL (LA AD AA)) (TL (LA (LA (LA (LA AF (Nq 3 15)) (Nq 2 16)) (Nq (-4) 20)) AX))) (NW 12 (TL AE) (TL Ak))))) (NW 20 (NW 16 (NW 14 (TL (LA (Nq 32 2) AH)) (NW 15 (TL (LA (Nq 32 8) Al)) (TL (LA (LA (LA (Pk 1) Aj) (Nq 2 3)) AK)))) (NW 18 (NW 17 (TL (LA (LA (LA (LA AA AO) AL) AQ) Ak)) (TL (LA (LA (LA (LA AJ AN) AT) AX) Al))) (NW 19 (TL (LA (LA AD AN) (Nq (-2) 22))) (TL (LA (Nq 2 0) A9))))) (NW 23 (NW 21 (TL (LA (Nq (-2) 0) AY)) (NW 22 (TL (LA (LA (Pk 1) AY) A2)) (TL A4))) (NW 25 (NW 24 (TL (LA (vH (Pk 32)) AC)) (TL (LA (vH (Pk 1)) Am))) (NW 26 (TL Al) (TL (LA AM AZ))))))) (NW 41 (NW 34 (NW 30 (NW 28 (TL (LA AM A0)) (NW 29 (TL (LA (LA (LA (LA A4 (Nq (-2) 15)) (Nq (-2) 18)) (Nq 4 20)) AQ)) (WJ (Vk (OW (LA (LA (LA (LA AP (Nq (-2) 14)) AI) AN) AQ)) (OW (LA (LA (LA (Nq (-2) 14) AD) (Nq 2 17)) AN)))))) (NW 32 (NW 31 (TL (LA (LA (LA A6 AH) AD) AN)) (WJ (Vk (OW A0) (OW (LA (vH (Pk 2)) AN))))) (NW 33 (TL AL) (TL AT)))) (NW 37 (NW 35 (TL (LA (LA (Nq (-8) 4) AM) AI)) (NW 36 (TL (LA (LA (LA (Pk 1) (Nq 8 4)) A3) AR)) (TL (LA AG (Nq (-2) 5))))) (NW 39 (NW 38 (TL (LA (LA (Pk 1) Ag) (Nq 2 5))) (TL (LA (LA (Pk 1) A6) AR))) (NW 40 (TL (LA (LA (LA (LA (Nq (-4458) 3) (Nq (-1600) 5)) (Nq (-4458) 8)) A1) (Nq 200 13))) (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) Af) (Nq (-88) 7)) (Nq 13 10)) (Nq (-78) 11)) Aa) (Nq 85 13)) (Nq 101 14)) (Nq (-389) 15)) (Nq (-201) 16)) (Nq (-86) 18)) (Nq 573 20)) (Nq 68 21))))))) (NW 48 (NW 44 (NW 42 (WJ (Vk (OW (LA (Pk 5) Ag)) (OW (LA (vH (Pk 6)) AG)))) (NW 43 (WJ (Vk (OW Ae) (OW (LA (vH (Pk 1)) A4)))) Ap)) (NW 46 (NW 45 (WJ (Vk (OW (LA (Pk 1) Ad)) (OW (LA (vH (Pk 2)) A8)))) Aq) (NW 47 (WJ (Vk (OW (LA (vH (Pk 1)) AJ)) (OW AA))) Ao))) (NW 51 (NW 49 An (NW 50 As At)) (NW 53 (NW 52 (WJ (Vk (OW (LA (vH (Pk 3)) A9)) (OW (LA (Pk 2) AY)))) (WJ (Vk (OW (LA (Pk 1) AX)) (OW (LA (vH (Pk 2)) AQ))))) (NW 54 (WJ (Vk (OW (LA (Pk 2) AJ)) (OW (LA (vH (Pk 3)) AA)))) BB))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x406a506c482448202802405c80051c2c00562c263c245438343418100830044c5468480e3c088004401254141052483a40221c381046081a34608002104a582a4822144a800c1864800b383a0c5a043c34361c54800a2c668009402080088007503e382e5462304e5c3280064446280480033c005824340a201c4c425c18800180004c401458 0x5164824c44500000d02cc08c80f00000307d827ac2b00000a00ce1c844d000000000e1c843d00000c13c02bac29000000002e0cd03f000000000e1c844d000000000c08c80f000000001e00d009000000001827ac2b000000001402c0150403a316c40fb81b
  (pC 20838 12 0x8a28d7b0357318514c556b635f33a3da0aefe25112281324b8f60402ab2868f19bbee6effc15c7c4a00682c94972093c3a32c19d18501c5c981b1456179138aa593d85411590298aea0ffe1d1988ce8c2ec42cd1be23d8591880f0e88b467472815d1c4e0d5c1d4d89a2b05c822a4f0cb4674617368450452051c02b69a0c5d21b17ace8e5017d1c4d8e00d14527b0a822a4f0e8cb467461783a9a034560b904549e1968ce8c2e6e50a40a38056d800a8558ba4233059d185b18a4ff71e8da2e4b5a11cc8d071c1ab115748445db3a394033a389d49e6cea72e3835600c43494b5e33a30a8010911cb4d9e572003445833a30bc010952cbe8ac8800db91168ce8c2e20952cbec8d7439001a4a5ac99d1e9e57331382d6a4f367555ec0d5cc61453155252d88ce8c2a0e5f7f80ad6a8f0920156e445a33a30a8a9a54d09150988e07845b1027e19d1e502ba3e6dee503ea81997db5aa1ec91585b96ab68452051c02bdde68324486c5cb3a3880aed7280be8e36c6a4f36753971c1ab00621b5a5af19d185d0a46496524ab47e00d2d65b8574674626d68a40a387b5c15b496744d3668ac2d8454d2a684d092ce89a6d332ad0c1f135aa527c8a08c92cb005497e2ef73185164486362b3a3d413d6c4ba)
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (KX:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (AbA:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 ->e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 ->2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/2*g-r-i<=2*n):
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨BdK,CDK⟩:=Wu un np gp
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=(-b)+i:=OB bi
 have f2:0<=b:=OB bn
 have f3:0<=v:=OB vn
 have f4:0<=1+(-i)+(-v):=OB iv
 have f5:0<=1+(-e):=OB eu
 have f6:0<=(2)*((r-e)/2)+e+(-r):=OB er
 have f7:0<=(-2)*((r-e)/2)+(-e)+r:=OB er
 have f8:0<=((r-e)/2):=OE er rn en eu
 have f9:0<=i+k:=OB ki
 have MX:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=OB so
 have Pt:0<=a:=OB an
 have ZO:0<=z:=OB zn
 have Mv:0<=(32)*(g/32)+(-g):=OB gd
 have Qf:0<=(32)*(z/32)+(-z):=OB zd
 have Rc:0<=1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32):=OC gd zd
 have TZ:0<=k+(-r)+(-u)+w+z:=OB ord
 have OO:0<=(-k)+r+u+(-w)+(-z):=OB ord
 have W8:0<=i+r+(-2)*xx:=OB xu
 have MQ:0<=(2)*(χ/2)+(-χ):=OB xe
 have Ko:0<=(-2)*(χ/2)+χ:=OB xe
 have Om:0<=1+χ+xx:=OB xl
 have RF:0<=(uhd i v r w g):=OB sn
 have Uw:0<=(-32)+g:=OC ge gd
 have VQ:0<=(-1)+(g/32):=OC ge gd
 have Xt:0<=(-z):=OB zz
 have PA:0<=e+(-i):=OC ge no
 have Vu:0<=e+(-v):=OF ve vn iv ii en
 have Z9:0<=(uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w:=OB sg
 have f29:(0<=(-a)+(-2)*g+n+r+w \/0<=(-2)*g+i+(2)*n+r):=OB nv
 have Qb:0<=D+(-g)+i+r:=OB lg
 have Rm:(0<=(-v) \/0<=(-2)+r):=OE vr ii vn iv
 have yQ:0<=(-u):=OB un
 have XJ:0<=u:=OB un
 have Zc:0<=(-8)*((n+e)/8)+e+n:=OC np BdK
 have Xc:0<=1+(8)*((n+e)/8)+(-e)+(-n):=OC np BdK
 have WH:0<=((n+e)/8)+(-2)*(((n+e)/8)/2):=OC np BdK
 have ZC:0<=1+(-((n+e)/8))+(2)*(((n+e)/8)/2):=OC np BdK
 have kG:0<=1+D+(-n):=OB nd1
 have tH:0<=(-4458)*(((g-z)/32)/2)+(-1600)*(((n+e)/8)/2)+(-4458)*(z/32)+d+(200)*e:=OC CDK zd
 have f40:0<=(-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w:=OB KG
 have f41:(0<=5+(-((n+e)/8)) \/0<=(-6)+((n+e)/8)):=OB ii
 have qG:(0<=(-(uhd i v r w g)) \/0<=(-1)+(uhd i v r w g)):=OB ii
 have XW:(0<=(-1)+(-(χ/2)) \/0<=(χ/2)):=OB ii
 have f44:(0<=1+(-(((n+e)/8)/2)) \/0<=(-2)+(((n+e)/8)/2)):=OB ii
 have Sc:(0<=(-(((g-z)/32)/2)) \/0<=(-1)+(((g-z)/32)/2)):=OB ii
 have f46:(0<=(-1)+(-k) \/0<=k):=OB ii
 have Oy:(0<=(-i) \/0<=(-1)+i):=OB ii
 have ZE:(0<=(-e) \/0<=(-1)+e):=OB ii
 have Sp:(0<=(-w) \/0<=(-1)+w):=OB ii
 have f50:(0<=(-((r-e)/2)) \/0<=(-1)+((r-e)/2)):=OB ii
 have f51:(0<=(-3)+(-χ) \/0<=2+χ):=OB ii
 have f52:(0<=1+(-w) \/0<=(-2)+w):=OB ii
 have f53:(0<=2+(-k) \/0<=(-3)+k):=OB ii
 have f54:(0<=(-v) \/0<=(-1)+v):=OB ii
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (χ/2)) (.branch 2 (.leaf D) (.leaf (g/32)))) (.branch 4 (.leaf (((g-z)/32)/2)) (.branch 5 (.leaf ((n+e)/8)) (.leaf (((n+e)/8)/2))))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf (uhd i v r w g)) (.leaf (z/32)))) (.branch 10 (.leaf a) (.branch 11 (.leaf b) (.leaf χ))))) (.branch 18 (.branch 15 (.branch 13 (.leaf d) (.branch 14 (.leaf e) (.leaf g))) (.branch 16 (.leaf i) (.branch 17 (.leaf k) (.leaf n)))) (.branch 21 (.branch 19 (.leaf r) (.branch 20 (.leaf u) (.leaf v))) (.branch 22 (.leaf w) (.branch 23 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,MX⟩,⟨Pt,ZO⟩⟩⟩⟩,⟨⟨⟨Mv,⟨Qf,Rc⟩⟩,⟨⟨TZ,OO⟩,⟨W8,MQ⟩⟩⟩,⟨⟨Ko,⟨Om,RF⟩⟩,⟨⟨Uw,VQ⟩,⟨Xt,PA⟩⟩⟩⟩⟩,⟨⟨⟨⟨Vu,⟨Z9,f29⟩⟩,⟨⟨Qb,Rm⟩,⟨yQ,XJ⟩⟩⟩,⟨⟨Zc,⟨Xc,WH⟩⟩,⟨⟨ZC,kG⟩,⟨tH,f40⟩⟩⟩⟩,⟨⟨⟨f41,⟨qG,XW⟩⟩,⟨⟨f44,Sc⟩,⟨f46,Oy⟩⟩⟩,⟨⟨ZE,⟨Sp,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩⟩
end F74T0
namespace F74T1
open ugQ
private def Xo:Lean.RArray Lh:=(NW 24 (NW 12 (NW 6 (NW 3 (NW 1 (TL AC) (NW 2 (TL AE) (TL AT))) (NW 4 (TL (LA (LA (Pk 1) AH) AL)) (NW 5 (TL (LA (Pk 1) Aa)) (TL (LA (LA (Nq 2 6) A1) AR))))) (NW 9 (NW 7 (TL (LA (LA (Nq (-2) 6) Aa) AI)) (NW 8 (TL (LA Aa AI)) (TL (LA (LA (LA (LA AP (Nq 3 14)) (Nq 2 15)) (Nq (-4) 19)) A0)))) (NW 10 (TL AK) (NW 11 (TL A2) (TL (LA (Nq 32 2) A3)))))) (NW 18 (NW 15 (NW 13 (TL (LA (Nq (-32) 7) A2)) (NW 14 (TL (LA (Nq 32 7) A5)) BG)) (NW 16 (TL (LA (LA (LA (LA AD AR) AO) AW) A2)) (NW 17 (TL (LA (LA (LA (LA AZ AI) AN) A0) A5)) (TL (LA (LA AC AI) (Nq (-2) 21)))))) (NW 21 (NW 19 (TL (LA (Nq 2 0) AF)) (NW 20 (TL (LA (Nq (-2) 0) AB)) (TL (LA (LA (Pk 1) AB) AQ)))) (NW 22 (TL (LA (vH (Pk 32)) AM)) (NW 23 (TL A5) (TL (LA A1 AH))))))) (NW 36 (NW 30 (NW 27 (NW 25 (TL (LA A1 AL)) (NW 26 (WJ (Vk (OW (LA (LA (LA (LA Ac (Nq (-2) 13)) AA) AI) AW)) (OW (LA (LA (LA (Nq (-2) 13) AC) (Nq 2 16)) AI)))) (TL (LA (LA (LA A6 A3) AC) AI)))) (NW 28 (WJ (Vk (OW AL) (OW (LA (vH (Pk 2)) AI)))) (NW 29 (TL AO) (TL AN)))) (NW 33 (NW 31 (TL (LA (LA (Nq (-8) 4) A1) AA)) (NW 32 (TL (LA (LA (LA (Pk 1) (Nq 8 4)) Aa) AJ)) (TL (LA AG (Nq (-2) 5))))) (NW 34 (TL (LA (LA (Pk 1) Ag) (Nq 2 5))) (NW 35 (TL (LA (LA (Pk 1) A6) AJ)) (TL (LA (LA (LA (LA (Nq (-4458) 3) (Nq (-1600) 5)) (Nq (-4458) 7)) AY) (Nq 200 12))))))) (NW 42 (NW 39 (NW 37 (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) (Nq (-141) 1)) (Nq (-141) 10)) A9) (Nq 520 12)) (Nq 241 13)) (Nq (-948) 14)) (Nq (-341) 15)) (Nq (-661) 17)) (Nq 1211 19)) (Nq 325 20)) (Nq 129 22))) (NW 38 (WJ (Vk (OW (LA (vH (Pk 1)) AZ)) (OW AD))) (WJ (Vk (OW (LA (Pk 1) Ad)) (OW (LA (vH (Pk 2)) A8)))))) (NW 40 (WJ (Vk (OW (LA (vH (Pk 3)) AF)) (OW (LA (Pk 2) AB)))) (NW 41 At Aq))) (NW 45 (NW 43 (WJ (Vk (OW (LA (Pk 31) AJ)) (OW (LA (vH (Pk 32)) AA)))) (NW 44 Az As)) (NW 46 BB (NW 47 (WJ (Vk (OW Aa) (OW (LA (vH (Pk 1)) A1)))) Ap))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x4c30185080021c18305c005e440a40545020542844324c04483a302e8001440c3856505a54584c364422582c38063c203810103e1442081c341604343c4a342a8007144c284e34328006800580048003240238000c522c465814440e54221c1a3008800048380444 0x1804985100000000261bc839000005134821c03f00000900de08d82100000706c40b8c1d000000001201bc1100000000040b8c1d000000001623a829
  (pC 20838 14 0x71a34512a34850141492ca00a080ce4f3817d0c49c9a34512a348509241e0f7819108ec0141219c9e702fa189a40ad34987c47ba370071003767275d4672b13384c63f0d445974ac100b59c9c302fafd752f958d9916f868962d0f06a8d35c01c40140bd9c9d7519cac4bbc6618d8b54028292591065e3393a413c12e3313542156d4171819108e84901119c985454d3d0d22c5724b08835d4c536c91185394549415d7d63cff4448847424833019c98549f3eb29a4488474260f2a4f8cbd67261515e5497194c2deb96ac56706bab888b99ea10ab6a0a02554833059c985a94a802b4f856c5a7b6439b8038801db393e151bcac4cef1aacf045974ac100b59c9d752f95899872c2ba6ab2c15a1fec9118594d9c2330c6c5aa11413e0cf41492aa9011c03f93b103394e06786b2)
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (KX:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (AbA:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 ->e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 ->2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/2*g-r-i<=2*n):
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨BdK,CDK⟩:=Wu un np gp
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=b:=OB bn
 have f2:0<=v:=OB vn
 have f3:0<=1+(-i)+(-v):=OB iv
 have f4:0<=1+(-e):=OB eu
 have f5:0<=(2)*((r-e)/2)+e+(-r):=OB er
 have f6:0<=(-2)*((r-e)/2)+(-e)+r:=OB er
 have f7:0<=(-e)+r:=OE er rn en eu
 have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=OB so
 have f9:0<=a:=OB an
 have MX:0<=z:=OB zn
 have Pt:0<=(32)*(g/32)+(-g):=OB gd
 have ZO:0<=(-32)*(z/32)+z:=OB zd
 have Mv:0<=(32)*(z/32)+(-z):=OB zd
 have Qf:0<=1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32):=OC gd zd
 have Rc:0<=k+(-r)+(-u)+w+z:=OB ord
 have TZ:0<=(-k)+r+u+(-w)+(-z):=OB ord
 have OO:0<=i+r+(-2)*xx:=OB xu
 have W8:0<=(2)*(χ/2)+(-χ):=OB xe
 have MQ:0<=(-2)*(χ/2)+χ:=OB xe
 have Ko:0<=1+χ+xx:=OB xl
 have Om:0<=(-32)+g:=OC ge gd
 have RF:0<=(-z):=OB zz
 have Uw:0<=e+(-i):=OC ge no
 have VQ:0<=e+(-v):=OF ve vn iv ii en
 have Xt:(0<=(-a)+(-2)*g+n+r+w \/0<=(-2)*g+i+(2)*n+r):=OB nv
 have PA:0<=D+(-g)+i+r:=OB lg
 have Vu:(0<=(-v) \/0<=(-2)+r):=OE vr ii vn iv
 have Z9:0<=(-u):=OB un
 have f29:0<=u:=OB un
 have Qb:0<=(-8)*((n+e)/8)+e+n:=OC np BdK
 have Rm:0<=1+(8)*((n+e)/8)+(-e)+(-n):=OC np BdK
 have yQ:0<=((n+e)/8)+(-2)*(((n+e)/8)/2):=OC np BdK
 have XJ:0<=1+(-((n+e)/8))+(2)*(((n+e)/8)/2):=OC np BdK
 have Zc:0<=1+D+(-n):=OB nd1
 have Xc:0<=(-4458)*(((g-z)/32)/2)+(-1600)*(((n+e)/8)/2)+(-4458)*(z/32)+d+(200)*e:=OC CDK zd
 have WH:0<=(-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z:=OB KG
 have ZC:(0<=(-1)+(-k) \/0<=k):=OB ii
 have kG:(0<=1+(-(((n+e)/8)/2)) \/0<=(-2)+(((n+e)/8)/2)):=OB ii
 have tH:(0<=(-3)+(-χ) \/0<=2+χ):=OB ii
 have f40:(0<=(-((r-e)/2)) \/0<=(-1)+((r-e)/2)):=OB ii
 have f41:(0<=(-(((g-z)/32)/2)) \/0<=(-1)+(((g-z)/32)/2)):=OB ii
 have qG:(0<=31+(-n) \/0<=(-32)+n):=OB ii
 have XW:(0<=(-i) \/0<=(-1)+i):=OB ii
 have f44:(0<=(-xx) \/0<=(-1)+xx):=OB ii
 have Sc:(0<=(-w) \/0<=(-1)+w):=OB ii
 have f46:(0<=(-e) \/0<=(-1)+e):=OB ii
 have Oy:(0<=(-1)+(-(χ/2)) \/0<=(χ/2)):=OB ii
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((n+e)/8))))) (.branch 8 (.branch 6 (.leaf (((n+e)/8)/2)) (.branch 7 (.leaf ((r-e)/2)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf n)))) (.branch 20 (.branch 18 (.leaf r) (.branch 19 (.leaf u) (.leaf v))) (.branch 21 (.leaf w) (.branch 22 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨MX,Pt⟩⟩⟩⟩,⟨⟨⟨ZO,⟨Mv,Qf⟩⟩,⟨Rc,⟨TZ,OO⟩⟩⟩,⟨⟨W8,⟨MQ,Ko⟩⟩,⟨Om,⟨RF,Uw⟩⟩⟩⟩⟩,⟨⟨⟨⟨VQ,⟨Xt,PA⟩⟩,⟨Vu,⟨Z9,f29⟩⟩⟩,⟨⟨Qb,⟨Rm,yQ⟩⟩,⟨XJ,⟨Zc,Xc⟩⟩⟩⟩,⟨⟨⟨WH,⟨ZC,kG⟩⟩,⟨tH,⟨f40,f41⟩⟩⟩,⟨⟨qG,⟨XW,f44⟩⟩,⟨Sc,⟨f46,Oy⟩⟩⟩⟩⟩⟩
end F74T1
namespace F74L0
open ugQ
private def Xo:Lean.RArray Lh:=(NW 28 (NW 14 (NW 7 (NW 3 (NW 1 (TL AD) (NW 2 (TL (LA AF AD)) (TL AB))) (NW 5 (NW 4 (TL AT) (TL (LA (LA (Pk 1) AZ) AL))) (NW 6 (TL (LA (Pk 1) A3)) (TL (LA (LA (Nq 2 4) AM) AR))))) (NW 10 (NW 8 (TL (LA (LA (Nq (-2) 4) A3) AI)) (NW 9 (TL (LA (LA (LA (LA AF (Nq 3 15)) (Nq 2 16)) (Nq (-4) 19)) A0)) (TL AE))) (NW 12 (NW 11 (TL Ak) (TL (LA (Nq 32 2) AH))) (NW 13 (TL (LA (Nq 32 8) Al)) (TL (LA (LA (LA (Pk 1) Aj) (Nq 2 3)) AK)))))) (NW 21 (NW 17 (NW 15 (TL (LA (LA (LA (LA AA AR) AO) AW) Ak)) (NW 16 (TL (LA (LA (LA (LA AJ AI) AN) A0) Al)) (TL (LA (Pk 1) A6)))) (NW 19 (NW 18 (TL (LA (LA (Nq (-8) 6) AM) AN)) (TL (LA (LA (LA (Pk 1) (Nq 8 6)) A3) AO))) (NW 20 (TL (LA (LA (LA (LA (Pk 2) A6) (Nq 8 6)) (Nq (-2) 13)) AO)) (TL (LA (LA (LA (LA (LA (Nq (-4458) 3) (Nq (-1600) 6)) (Nq (-4458) 8)) A1) (Nq 200 13)) (Nq 200 18)))))) (NW 24 (NW 22 (TL (LA (LA AD AI) (Nq (-2) 21))) (NW 23 (TL A2) (TL (LA (Pk 1) A5)))) (NW 26 (NW 25 (TL (LA (Nq 2 0) A9)) (TL (LA (Nq (-2) 0) AY))) (NW 27 (TL (LA (LA (Pk 1) AY) AQ)) (TL (LA (Nq (-2) 7) AQ))))))) (NW 42 (NW 35 (NW 31 (NW 29 (WJ (Vk (OW AX) (Vk (OW (LA AH AQ)) (Vk (OW (LA (Nq 2 7) AX)) (OW (LA (LA (vH (Pk 1)) A9) AX)))))) (NW 30 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA (LA Af AE) A3) (Nq 2 14)) AR) AO) A0) (Nq 4 21)) A5) Ak)) (OW (LA (LA (LA (LA (LA (LA (LA (LA AE A9) A3) AC) AR) A0) (Nq 4 21)) A5) Ak)))) (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA AP AY) AM) AH) AI) AW) (Nq (-4) 21)) A2) Al)) (OW (LA (LA (LA Af AY) AC) AO)))))) (NW 33 (NW 32 (TL A8) (TL (LA (vH (Pk 32)) AC))) (NW 34 (TL (LA (vH (Pk 1)) Am)) (TL Al)))) (NW 38 (NW 36 (TL (LA AM AZ)) (NW 37 (TL (LA AM AL)) (TL (LA (LA (LA (LA A8 (Nq (-2) 15)) (Nq (-2) 17)) (Nq 4 19)) AW)))) (NW 40 (NW 39 (TL (LA (LA (LA AE (Nq 2 14)) AR) A0)) (TL (LA (LA (LA AP (Nq (-2) 14)) AI) AW))) (NW 41 (TL (LA (LA (LA (LA (LA (Pk 2) (Nq (-2) 13)) (Nq 4 14)) (Nq 5 15)) (Nq 4 17)) (Nq (-5) 20))) (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) Af) (Nq (-88) 5)) (Nq 13 10)) (Nq (-78) 11)) Aa) (Nq 85 13)) (Nq 101 14)) (Nq (-389) 15)) (Nq (-201) 16)) (Nq (-86) 17)) (Nq 573 19)) (Nq 68 20))))))) (NW 49 (NW 45 (NW 43 (WJ (Vk (OW (LA (Pk 6) AX)) (OW (LA (vH (Pk 7)) AQ)))) (NW 44 (WJ (Vk (OW (LA (Pk 3) Ae)) (OW (LA (vH (Pk 4)) A4)))) (WJ (Vk (OW (LA (Pk 5) AV)) (OW (LA (vH (Pk 6)) AU)))))) (NW 47 (NW 46 (WJ (Vk (OW (LA (Pk 10) Ag)) (OW (LA (vH (Pk 11)) AG)))) Aq) (NW 48 Ao (WJ (Vk (OW (LA (LA (LA (LA (LA (Pk 15) AS) A9) A3) AH) (Nq 2 21))) (OW (LA (LA (LA (LA (LA (vH (Pk 16)) Ai) AY) AM) AC) (Nq (-2) 21)))))))) (NW 52 (NW 50 An (NW 51 (WJ (Vk (OW (LA (Pk 23) AR)) (OW (LA (vH (Pk 24)) AI)))) (WJ (Vk (OW AL) (OW (LA (vH (Pk 1)) AT)))))) (NW 54 (NW 53 (WJ (Vk (OW (LA (vH (Pk 1)) Af)) (OW A6))) (WJ (Vk (OW (LA (vH (Pk 2)) Ai)) (OW (LA (Pk 1) AS))))) (NW 55 (WJ (Vk (OW (LA (Pk 1) Aj)) (OW (LA (vH (Pk 2)) Am)))) (WJ (Vk (OW (LA (Pk 11) Ag)) (OW (LA (vH (Pk 12)) AG))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0xc5c3028106e006a18583c5e4c660420504e3c00081654385c44444a084204684464440e384c3462401e4c08244c54544c06384e481e086c582e444e105a280434482c3420183816800780068005143e8004384080038002144a2c3c800104265c148000340a2412 0x18ba205d00db02900000000100c9825000000000e2bd437000000002e0ad82f00000000060db029000000000c2cc825000000001e00cc09000000001402c011
  (pC 20838 18 0xaa0065c62128b8cb2431d807f4fea0677f136210100c882544e4b086da02f90b81de8ebe01fdec6d8c484044b739a9cf617658840403220951392c21b680be42e077a3af807f7b1ad2420228d1c0ba3ba397d923e0770593140fc38ce404faae03bcd89d9650a0489fc052122a0b1b13843e80fe9e7017def482b8f8d33c9cb63f0154920ee808be63910c03fa796b1bcfc49941b08549202c688de031302b67b946033a7940ae7e253450a368bbada140ad8e97baa04f394583355aa679bff02fd8703393e8ea32835f54649f4d20ee808be639f807f4f2d6379f89d064da01b5d50607af222b118533aa0c0552445e0f811c774045f31c88e01fd3cb58de7e27364d510418734e4f000c9e88bc8fe738bc674f380bec7240be0dc562da06819f5c39a9cf61705eb8610ac46f403696c0f5e2711608c2dab0627af88e616b38b5185a62af1528e724e32c8d58e442808f4e15c30855615c3c5db2dcc4b681a1299fa0ee16a2b0b2029310945c559218ec03fa79a033c18956164052621288c97455de0aab264300fe9e680cf0625e3a)
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (KX:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (AbA:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 ->e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/w<=2*r+i-4*v) (va:g<=r \/(v=1 ->a=1)):
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=(-b)+i:=OB bi
 have f2:0<=b:=OB bn
 have f3:0<=v:=OB vn
 have f4:0<=1+(-i)+(-v):=OB iv
 have f5:0<=1+(-e):=OB eu
 have f6:0<=(2)*((r-e)/2)+e+(-r):=OB er
 have f7:0<=(-2)*((r-e)/2)+(-e)+r:=OB er
 have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=OB so
 have f9:0<=a:=OB an
 have MX:0<=z:=OB zn
 have Pt:0<=(32)*(g/32)+(-g):=OB gd
 have ZO:0<=(32)*(z/32)+(-z):=OB zd
 have Mv:0<=1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32):=OC gd zd
 have Qf:0<=k+(-r)+(-u)+w+z:=OB ord
 have Rc:0<=(-k)+r+u+(-w)+(-z):=OB ord
 have TZ:0<=1+D:=OB lo
 have OO:0<=(-8)*((e+u)/8)+e+u:=OB tw
 have W8:0<=1+(8)*((e+u)/8)+(-e)+(-u):=OB tw
 have MQ:0<=2+D+(8)*((e+u)/8)+(-2)*e+(-u):=OE tw en eu lo
 have Ko:0<=(-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u:=OC KX zd
 have Om:0<=i+r+(-2)*xx:=OB xu
 have RF:0<=y0:=OB yn
 have Uw:0<=1+(-y0):=OB yu
 have VQ:0<=(2)*(χ/2)+(-χ):=OB xe
 have Xt:0<=(-2)*(χ/2)+χ:=OB xe
 have PA:0<=1+χ+xx:=OB xl
 have Vu:0<=(-2)*(xx/2)+xx:=OB xn
 have Z9:(0<=(-xx) \/(0<=(-g)+xx \/(0<=(2)*(xx/2)+(-xx) \/0<=(-1)+(-χ)+(-xx)))):=OB odd
 have f29:(0<=(-D)+a+(-e)+(2)*g+(-r)+(-u)+(-w)+(4)*xx+(-y0)+z \/0<=a+(-χ)+(-e)+g+(-r)+(-w)+(4)*xx+(-y0)+z):=OB tie
 have Qb:(0<=(-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/0<=(-D)+χ+g+(-u)):=OB tie
 have Rm:0<=(uhd i v r w g):=OB sn
 have yQ:0<=(-32)+g:=OC ge gd
 have XJ:0<=(-1)+(g/32):=OC ge gd
 have Zc:0<=(-z):=OB zz
 have Xc:0<=e+(-i):=OC ge no
 have WH:0<=e+(-v):=OF ve vn iv ii en
 have ZC:0<=(uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w:=OB sg
 have kG:0<=a+(2)*g+(-r)+(-w):=OB wm
 have tH:0<=(-a)+(-2)*g+r+w:=OB wm
 have f40:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=OB wp
 have f41:0<=(-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w:=OB KG
 have qG:(0<=6+(-xx) \/0<=(-7)+xx):=OB ii
 have XW:(0<=3+(-(xx/2)) \/0<=(-4)+(xx/2)):=OB ii
 have f44:(0<=5+(-((e+u)/8)) \/0<=(-6)+((e+u)/8)):=OB ii
 have Sc:(0<=10+(-((r-e)/2)) \/0<=(-11)+((r-e)/2)):=OB ii
 have f46:(0<=(-(((g-z)/32)/2)) \/0<=(-1)+(((g-z)/32)/2)):=OB ii
 have Oy:(0<=(-i) \/0<=(-1)+i):=OB ii
 have ZE:(0<=15+(χ/2)+(-χ)+(-e)+(-g)+(2)*xx \/0<=(-16)+(-(χ/2))+χ+e+g+(-2)*xx):=OB ii
 have Sp:(0<=(-e) \/0<=(-1)+e):=OB ii
 have f50:(0<=23+(-r) \/0<=(-24)+r):=OB ii
 have f51:(0<=(-v) \/0<=(-1)+v):=OB ii
 have f52:(0<=(-1)+(-D) \/0<=D):=OB ii
 have f53:(0<=(-2)+(-(χ/2)) \/0<=1+(χ/2)):=OB ii
 have f54:(0<=1+(-(g/32)) \/0<=(-2)+(g/32)):=OB ii
 have f55:(0<=11+(-((r-e)/2)) \/0<=(-12)+((r-e)/2)):=OB ii
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (χ/2)) (.branch 2 (.leaf D) (.leaf (g/32)))) (.branch 4 (.leaf (((g-z)/32)/2)) (.branch 5 (.leaf ((r-e)/2)) (.leaf (uhd i v r w g))))) (.branch 9 (.branch 7 (.leaf ((e+u)/8)) (.branch 8 (.leaf (xx/2)) (.leaf (z/32)))) (.branch 10 (.leaf a) (.branch 11 (.leaf b) (.leaf χ))))) (.branch 18 (.branch 15 (.branch 13 (.leaf d) (.branch 14 (.leaf e) (.leaf g))) (.branch 16 (.leaf i) (.branch 17 (.leaf k) (.leaf r)))) (.branch 21 (.branch 19 (.leaf u) (.branch 20 (.leaf v) (.leaf w))) (.branch 22 (.leaf xx) (.branch 23 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨MX,Pt⟩,⟨ZO,Mv⟩⟩⟩⟩,⟨⟨⟨Qf,⟨Rc,TZ⟩⟩,⟨⟨OO,W8⟩,⟨MQ,Ko⟩⟩⟩,⟨⟨Om,⟨RF,Uw⟩⟩,⟨⟨VQ,Xt⟩,⟨PA,Vu⟩⟩⟩⟩⟩,⟨⟨⟨⟨Z9,⟨f29,Qb⟩⟩,⟨⟨Rm,yQ⟩,⟨XJ,Zc⟩⟩⟩,⟨⟨Xc,⟨WH,ZC⟩⟩,⟨⟨kG,tH⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨qG,⟨XW,f44⟩⟩,⟨⟨Sc,f46⟩,⟨Oy,ZE⟩⟩⟩,⟨⟨Sp,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,f55⟩⟩⟩⟩⟩⟩
end F74L0
namespace F74L1
open ugQ
private def Xo:Lean.RArray Lh:=(NW 26 (NW 13 (NW 6 (NW 3 (NW 1 (TL AC) (NW 2 (TL AE) (TL AN))) (NW 4 (TL (LA (LA (Pk 1) AH) AO)) (NW 5 (TL (LA (Pk 1) Aa)) (TL (LA (LA (Nq 2 4) A1) AJ))))) (NW 9 (NW 7 (TL (LA (LA (Nq (-2) 4) Aa) AA)) (NW 8 (TL (LA (LA (LA (LA AP (Nq 3 14)) (Nq 2 15)) (Nq (-4) 18)) AL)) (TL AK))) (NW 11 (NW 10 (TL A2) (TL (LA (Nq 32 2) A3))) (NW 12 (TL (LA (Nq (-32) 7) A2)) (TL (LA (Nq 32 7) A5)))))) (NW 19 (NW 16 (NW 14 BG (NW 15 (TL (LA (LA (LA (LA AD AJ) AR) AT) A2)) (TL (LA (LA (LA (LA AZ AA) AI) AL) A5)))) (NW 17 (TL (LA (Pk 1) A6)) (NW 18 (TL (LA (LA (Nq (-8) 5) A1) AI)) (TL (LA (LA (LA (Pk 1) (Nq 8 5)) Aa) AR))))) (NW 22 (NW 20 (TL (LA (LA (LA (LA (Pk 2) A6) (Nq 8 5)) (Nq (-2) 12)) AR)) (NW 21 (TL (LA (LA (LA (LA (LA (Nq (-4458) 3) (Nq (-1600) 5)) (Nq (-4458) 7)) AY) (Nq 200 12)) (Nq 200 17))) (TL (LA (LA AC AA) (Nq (-2) 20))))) (NW 24 (NW 23 (TL AQ) (TL (LA (Pk 1) AX))) (NW 25 (TL (LA (Nq 2 0) AF)) (TL (LA (Nq (-2) 0) AB))))))) (NW 39 (NW 32 (NW 29 (NW 27 (TL (LA (LA (Pk 1) AB) AW)) (NW 28 (TL (LA (Nq (-2) 6) AW)) (WJ (Vk (OW A0) (Vk (OW (LA A3 AW)) (Vk (OW (LA (Nq 2 6) A0)) (OW (LA (LA (vH (Pk 1)) AF) A0)))))))) (NW 30 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA (LA Af AK) Aa) (Nq 2 13)) AJ) AR) AL) (Nq 4 20)) AX) A2)) (OW (LA (LA (LA (LA (LA (LA (LA (LA AK AF) Aa) AM) AJ) AL) (Nq 4 20)) AX) A2)))) (NW 31 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA Ac AB) A1) A3) AA) AT) (Nq (-4) 20)) AQ) A5)) (OW (LA (LA (LA Af AB) AM) AR)))) (TL (LA (vH (Pk 32)) AM))))) (NW 35 (NW 33 (TL (LA (vH (Pk 1)) Am)) (NW 34 (TL A5) (TL (LA A1 AH)))) (NW 37 (NW 36 (TL (LA A1 AO)) (WJ (Vk (OW (LA A3 AA)) (OW (LA (LA (LA AC (Nq 2 16)) (Nq (-4) 18)) AL))))) (NW 38 (TL (LA (LA (LA AK (Nq 2 13)) AJ) AL)) (TL (LA (LA (LA Ac (Nq (-2) 13)) AA) AT)))))) (NW 46 (NW 42 (NW 40 (TL (LA (LA (LA (LA (LA (Pk 2) (Nq (-2) 12)) (Nq 4 13)) (Nq 5 14)) (Nq 4 16)) (Nq (-5) 19))) (NW 41 (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) (Nq (-141) 1)) (Nq (-141) 10)) A9) (Nq 520 12)) (Nq 241 13)) (Nq (-948) 14)) (Nq (-341) 15)) (Nq (-661) 16)) (Nq 1211 18)) (Nq 325 19)) (Nq 129 22))) (WJ (Vk (OW (LA (Pk 6) A0)) (OW (LA (vH (Pk 7)) AW)))))) (NW 44 (NW 43 (WJ (Vk (OW (LA (vH (Pk 3)) Ai)) (OW (LA (Pk 2) AS)))) Aq) (NW 45 (WJ (Vk (OW (LA (Pk 3) AV)) (OW (LA (vH (Pk 4)) AU)))) (WJ (Vk (OW (LA (Pk 43) AR)) (OW (LA (vH (Pk 44)) AI))))))) (NW 49 (NW 47 (WJ (Vk (OW (LA (Pk 5) Ad)) (OW (LA (vH (Pk 6)) A8)))) (NW 48 (WJ (Vk (OW (LA (Pk 10) Ag)) (OW (LA (vH (Pk 11)) AG)))) Ap)) (NW 51 (NW 50 (WJ (Vk (OW (LA (Pk 21) AZ)) (OW (LA (vH (Pk 22)) AD)))) (WJ (Vk (OW (LA (Pk 23) AJ)) (OW (LA (vH (Pk 24)) AA))))) (NW 52 Az BA))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x420445a40643866400c4868300c0060480e4c4c18580814542c5038204c384e441e4c4e283230243c623c1e5818404c084024020054542e50524804304648068000105e800880078006800580048003343e14248002145c8001204a58421c1828345812283c2c28380004263008 0xa2ec425000000001008b44d00000315c40a9c1b0382e315c40db415000000001a1fa011000012125201bc0f00000000060dac290000150bcc2cd037000000001201bc0f
  (pC 20838 19 0x13d02eabcb2e992a7db7086c809f4742067049034012825acf68c25da05720b710f3f3d40fef76626727225a520a0539e463d85ac40d004a0fb46315112e408e68b0df3f1e95c9c6c080a084fe54949ed147bcee644cba674761067231358965486c42585b92a0b0c8e15564d15894521abc86b875f318a88a03393e0677407eff9a027a2b0328f889066c7f0933ea889c33a3e00ae4e26041d008c88cd014d2409a33a3ce05f3f12aa24c0fe1b64d418c68eb8e7027acecc0578bdc02fb3e6aa4405d61484451634d541f0aaa593456252667f8527024c823a05019d185d19b24280a2b03243e88a490d5e4c278ce8e340cec764279f8dc582b2802b01780ba9288a2b83e6ab0f85bd72d14b888e616c1034012825acf68c25da05720b710f3f3d40fef7662672723405018a98f231ec294b888e616c56a8e0b78ca482bc0aac959ee3a32ed36e051a023d185710692925e10b1850770b4a0d2ca4bc21630a0ee15c009e81755e592a3c5477b8e70874809f474206704ba790e424e4a2bc0aa3a32ed1ce1827d011e8c2c8)
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (KX:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (AbA:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 ->e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/w<=2*r+i-4*v) (va:g<=r \/(v=1 ->a=1)):
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=b:=OB bn
 have f2:0<=v:=OB vn
 have f3:0<=1+(-i)+(-v):=OB iv
 have f4:0<=1+(-e):=OB eu
 have f5:0<=(2)*((r-e)/2)+e+(-r):=OB er
 have f6:0<=(-2)*((r-e)/2)+(-e)+r:=OB er
 have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=OB so
 have f8:0<=a:=OB an
 have f9:0<=z:=OB zn
 have MX:0<=(32)*(g/32)+(-g):=OB gd
 have Pt:0<=(-32)*(z/32)+z:=OB zd
 have ZO:0<=(32)*(z/32)+(-z):=OB zd
 have Mv:0<=1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32):=OC gd zd
 have Qf:0<=k+(-r)+(-u)+w+z:=OB ord
 have Rc:0<=(-k)+r+u+(-w)+(-z):=OB ord
 have TZ:0<=1+D:=OB lo
 have OO:0<=(-8)*((e+u)/8)+e+u:=OB tw
 have W8:0<=1+(8)*((e+u)/8)+(-e)+(-u):=OB tw
 have MQ:0<=2+D+(8)*((e+u)/8)+(-2)*e+(-u):=OE tw en eu lo
 have Ko:0<=(-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u:=OC KX zd
 have Om:0<=i+r+(-2)*xx:=OB xu
 have RF:0<=y0:=OB yn
 have Uw:0<=1+(-y0):=OB yu
 have VQ:0<=(2)*(χ/2)+(-χ):=OB xe
 have Xt:0<=(-2)*(χ/2)+χ:=OB xe
 have PA:0<=1+χ+xx:=OB xl
 have Vu:0<=(-2)*(xx/2)+xx:=OB xn
 have Z9:(0<=(-xx) \/(0<=(-g)+xx \/(0<=(2)*(xx/2)+(-xx) \/0<=(-1)+(-χ)+(-xx)))):=OB odd
 have f29:(0<=(-D)+a+(-e)+(2)*g+(-r)+(-u)+(-w)+(4)*xx+(-y0)+z \/0<=a+(-χ)+(-e)+g+(-r)+(-w)+(4)*xx+(-y0)+z):=OB tie
 have Qb:(0<=(-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/0<=(-D)+χ+g+(-u)):=OB tie
 have Rm:0<=(-32)+g:=OC ge gd
 have yQ:0<=(-1)+(g/32):=OC ge gd
 have XJ:0<=(-z):=OB zz
 have Zc:0<=e+(-i):=OC ge no
 have Xc:0<=e+(-v):=OF ve vn iv ii en
 have WH:(0<=(-g)+r \/0<=i+(2)*r+(-4)*v+(-w)):=OB wv
 have ZC:0<=a+(2)*g+(-r)+(-w):=OB wm
 have kG:0<=(-a)+(-2)*g+r+w:=OB wm
 have tH:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=OB wp
 have f40:0<=(-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z:=OB KG
 have f41:(0<=6+(-xx) \/0<=(-7)+xx):=OB ii
 have qG:(0<=(-3)+(-(χ/2)) \/0<=2+(χ/2)):=OB ii
 have XW:(0<=(-(((g-z)/32)/2)) \/0<=(-1)+(((g-z)/32)/2)):=OB ii
 have f44:(0<=3+(-(xx/2)) \/0<=(-4)+(xx/2)):=OB ii
 have Sc:(0<=43+(-u) \/0<=(-44)+u):=OB ii
 have f46:(0<=5+(-((e+u)/8)) \/0<=(-6)+((e+u)/8)):=OB ii
 have Oy:(0<=10+(-((r-e)/2)) \/0<=(-11)+((r-e)/2)):=OB ii
 have ZE:(0<=(-1)+(-(χ/2)) \/0<=(χ/2)):=OB ii
 have Sp:(0<=21+(-k) \/0<=(-22)+k):=OB ii
 have f50:(0<=23+(-r) \/0<=(-24)+r):=OB ii
 have f51:(0<=(-i) \/0<=(-1)+i):=OB ii
 have f52:(0<=(-v) \/0<=(-1)+v):=OB ii
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf ((e+u)/8)) (.branch 7 (.leaf (xx/2)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf r)))) (.branch 20 (.branch 18 (.leaf u) (.branch 19 (.leaf v) (.leaf w))) (.branch 21 (.leaf xx) (.branch 22 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,MX⟩,⟨Pt,ZO⟩⟩⟩⟩,⟨⟨⟨Mv,⟨Qf,Rc⟩⟩,⟨TZ,⟨OO,W8⟩⟩⟩,⟨⟨MQ,⟨Ko,Om⟩⟩,⟨⟨RF,Uw⟩,⟨VQ,Xt⟩⟩⟩⟩⟩,⟨⟨⟨⟨PA,⟨Vu,Z9⟩⟩,⟨f29,⟨Qb,Rm⟩⟩⟩,⟨⟨yQ,⟨XJ,Zc⟩⟩,⟨⟨Xc,WH⟩,⟨ZC,kG⟩⟩⟩⟩,⟨⟨⟨tH,⟨f40,f41⟩⟩,⟨⟨qG,XW⟩,⟨f44,Sc⟩⟩⟩,⟨⟨f46,⟨Oy,ZE⟩⟩,⟨⟨Sp,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩
end F74L1
namespace F74B0
open ugQ
private def Xo:Lean.RArray Lh:=(NW 9 (NW 4 (NW 2 (NW 1 (TL AY) (TL AU)) (NW 3 (TL (LA (LA (Pk 1) A9) AZ)) (TL (LA (Pk 1) AP)))) (NW 6 (NW 5 (TL (LA (LA (LA (LA AV (Nq 3 11)) (Nq 2 12)) (Nq (-4) 15)) AJ)) (TL AN)) (NW 7 (TL (LA (Nq 32 5) AO)) (NW 8 (TL (LA (LA (LA (Pk 1) Af) (Nq 2 2)) A8)) (TL (LA (LA (LA (Pk 1) (Nq 8 4)) AP) AH)))))) (NW 14 (NW 11 (NW 10 (TL (LA (LA (LA (LA (Pk 2) AS) (Nq 8 4)) (Nq (-2) 9)) AH)) (TL (LA (LA (LA (LA (LA (Nq (-4458) 2) (Nq (-1600) 4)) (Nq (-4458) 5)) AK) (Nq 200 9)) (Nq 200 14)))) (NW 12 (TL (LA (LA AY AM) (Nq (-2) 17))) (NW 13 (TL (LA (LA (Pk 1) A4) AI)) (TL (LA (vH (Pk 32)) AB))))) (NW 16 (NW 15 (TL (LA (vH (Pk 1)) A6)) (TL (LA (LA (LA (LA A7 (Nq (-2) 11)) (Nq (-2) 13)) (Nq 4 15)) AA))) (NW 17 (TL (LA AF AM)) (NW 18 (TL (LA (LA AY AM) AJ)) (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) Ai) (Nq (-88) 3)) (Nq 13 6)) (Nq (-78) 7)) Ac) (Nq 85 9)) (Nq 101 10)) (Nq (-389) 11)) (Nq (-201) 12)) (Nq (-86) 13)) (Nq 573 15)) (Nq 68 16))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 Ac5 c Xo
  (pC 20817 1 0x9154d6c1608ae11788c161123298880b847428ec1bc0992ce585)
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (KX:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (AbA:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 ->e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/a+2*g<=w+r):
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=b:=OB bn
 have f2:0<=1+(-i)+(-v):=OB iv
 have f3:0<=1+(-e):=OB eu
 have f4:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=OB so
 have f5:0<=z:=OB zn
 have f6:0<=(32)*(z/32)+(-z):=OB zd
 have f7:0<=1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32):=OC gd zd
 have f8:0<=1+(8)*((e+u)/8)+(-e)+(-u):=OB tw
 have f9:0<=2+D+(8)*((e+u)/8)+(-2)*e+(-u):=OE tw en eu lo
 have MX:0<=(-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u:=OC KX zd
 have Pt:0<=i+r+(-2)*xx:=OB xu
 have ZO:0<=1+χ+xx:=OB xl
 have Mv:0<=(-32)+g:=OC ge gd
 have Qf:0<=(-1)+(g/32):=OC ge gd
 have Rc:0<=(uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w:=OB sg
 have TZ:0<=(-g)+r:=OB gr
 have OO:0<=i+r+(-w):=OB wi
 have W8:0<=(-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w:=OB KG
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/32))) (.branch 3 (.leaf (((g-z)/32)/2)) (.leaf (uhd i v r w g)))) (.branch 6 (.branch 5 (.leaf ((e+u)/8)) (.leaf (z/32))) (.branch 7 (.leaf b) (.branch 8 (.leaf χ) (.leaf d))))) (.branch 14 (.branch 11 (.branch 10 (.leaf e) (.leaf g)) (.branch 12 (.leaf i) (.branch 13 (.leaf k) (.leaf r)))) (.branch 16 (.branch 15 (.leaf u) (.leaf v)) (.branch 17 (.leaf w) (.branch 18 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,MX⟩,⟨Pt,⟨ZO,Mv⟩⟩⟩,⟨⟨Qf,Rc⟩,⟨TZ,⟨OO,W8⟩⟩⟩⟩⟩
end F74B0
namespace F74B1
open ugQ
private def Xo:Lean.RArray Lh:=(NW 9 (NW 4 (NW 2 (NW 1 (TL AB) (TL A8)) (NW 3 (TL (LA (LA (Pk 1) AF) AH)) (TL (LA (Pk 1) Ac)))) (NW 6 (NW 5 (TL (LA (LA (LA (LA Ad (Nq 3 10)) (Nq 2 11)) (Nq (-4) 14)) AZ)) (TL (LA (Nq 32 4) AR))) (NW 7 (TL (LA (LA (LA (Pk 1) Af) (Nq 2 2)) AG)) (NW 8 (TL (LA (Pk 1) AS)) (TL (LA (LA (LA (Pk 1) (Nq 8 3)) Ac) A3)))))) (NW 13 (NW 11 (NW 10 (TL (LA (LA (LA (LA (LA (Nq (-4458) 2) (Nq (-1600) 3)) (Nq (-4458) 4)) A4) (Nq 200 8)) (Nq 200 13))) (TL (LA (LA AB A1) (Nq (-2) 16)))) (NW 12 (TL (LA (LA (Pk 1) AU) AA)) (TL (LA (vH (Pk 32)) AE)))) (NW 15 (NW 14 (TL (LA (vH (Pk 1)) A6)) (TL AR)) (NW 16 (TL (LA AP A1)) (NW 17 (TL (LA (LA AB A1) AZ)) (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) (Nq (-141) 0)) (Nq (-141) 6)) Ae) (Nq 520 8)) (Nq 241 9)) (Nq (-948) 10)) (Nq (-341) 11)) (Nq (-661) 12)) (Nq 1211 14)) (Nq 325 15)) (Nq 129 17))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 Ac5 c Xo
  (pC 20817 1 0x22e4b18f5020a7c1c22856440c851a02d118e932c078ace385)
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (KX:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (AbA:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 ->e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/a+2*g<=w+r):
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=b:=OB bn
 have f2:0<=1+(-i)+(-v):=OB iv
 have f3:0<=1+(-e):=OB eu
 have f4:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=OB so
 have f5:0<=(32)*(z/32)+(-z):=OB zd
 have f6:0<=1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32):=OC gd zd
 have f7:0<=1+D:=OB lo
 have f8:0<=1+(8)*((e+u)/8)+(-e)+(-u):=OB tw
 have f9:0<=(-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u:=OC KX zd
 have MX:0<=i+r+(-2)*xx:=OB xu
 have Pt:0<=1+χ+xx:=OB xl
 have ZO:0<=(-32)+g:=OC ge gd
 have Mv:0<=(-1)+(g/32):=OC ge gd
 have Qf:0<=(-z):=OB zz
 have Rc:0<=(-g)+r:=OB gr
 have TZ:0<=i+r+(-w):=OB wi
 have OO:0<=(-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z:=OB KG
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/32))) (.branch 3 (.leaf (((g-z)/32)/2)) (.leaf ((e+u)/8)))) (.branch 6 (.branch 5 (.leaf (z/32)) (.leaf b)) (.branch 7 (.leaf χ) (.branch 8 (.leaf d) (.leaf e))))) (.branch 13 (.branch 11 (.branch 10 (.leaf g) (.leaf i)) (.branch 12 (.leaf k) (.leaf r))) (.branch 15 (.branch 14 (.leaf u) (.leaf v)) (.branch 16 (.leaf w) (.branch 17 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,MX⟩,⟨Pt,ZO⟩⟩,⟨⟨Mv,Qf⟩,⟨Rc,⟨TZ,OO⟩⟩⟩⟩⟩
end F74B1
theorem SDT (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (KX:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (AbA:ush i r e w g a z u D χ):
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g/\
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z:=by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero,one_mul,cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 . exact ⟨F74A0.row ft tw nd no OJ src mid AA0 KX Wu AbA g0 wi zero z3 zl,
          F74A1.row ft tw nd no OJ src mid AA0 KX Wu AbA g0 wi zero z3 zl⟩
 have gp:0<g:=by omega
 have K2:=F74T1.row ft tw nd no OJ src mid AA0 KX Wu AbA ge zz ve
 have DQT:=F74T0.row ft tw nd no OJ src mid AA0 KX Wu AbA ge zz ve
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 . by_cases away:2*g<=r+i \/a+2*g<=w+r
   . by_cases wi:w<=r+i
     . exact ⟨F74B0.row ft tw nd no OJ src mid AA0 KX Wu AbA ge zz ve gr X4 fd wi wc away,
          F74B1.row ft tw nd no OJ src mid AA0 KX Wu AbA ge zz ve gr X4 fd wi wc away⟩
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.ZU
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact ⟨F74L0.row ft tw nd no OJ src mid AA0 KX Wu AbA ge zz ve wm wp (.inl gr) (.inl gr),
          F74L1.row ft tw nd no OJ src mid AA0 KX Wu AbA ge zz ve wm wp (.inl gr) (.inl gr)⟩
   obtain ⟨un,np,nv⟩:=AA0 gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact ⟨DQT (OD un ord zz) (OE gr ii lo np) (OC ge gr) un np nv,
          K2 (OD un ord zz) (OE gr ii lo np) (OC ge gr) un np nv⟩
 . exact ⟨DQT kn lg vr un np nv0,
          K2 kn lg vr un np nv0⟩
 . exact ⟨F74L0.row ft tw nd no OJ src mid AA0 KX Wu AbA ge zz ve wm wp (.inr wv) (.inr va),
          F74L1.row ft tw nd no OJ src mid AA0 KX Wu AbA ge zz ve wm wp (.inr wv) (.inr va)⟩
variable {AHl AHT:ℤ}
namespace F75A
open ugQ
private def Xo:Lean.RArray Lh:=(NW 35 (NW 17 (NW 8 (NW 4 (NW 2 (NW 1 (TL AS) (TL A6)) (NW 3 Aw (TL Am))) (NW 6 (NW 5 Au (TL A7)) (NW 7 Av (TL AG)))) (NW 12 (NW 10 (NW 9 (TL A8) (TL AU)) (NW 11 (TL (LA (LA AG Ah) (Nq (-2) 7))) (TL (LA (LA Ag A7) (Nq 2 7))))) (NW 14 (NW 13 (TL A4) (TL (LA AK AS))) (NW 15 Ay (NW 16 (TL (LA AB (Nq (-32) 11))) (TL (LA AF (Nq 32 11)))))))) (NW 26 (NW 21 (NW 19 (NW 18 (TL (LA AU (Nq (-32) 12))) (TL (LA AV (Nq 32 12)))) (NW 20 (TL (LA (LA AY Aa) (Nq (-2) 13))) BC)) (NW 23 (NW 22 (TL (LA (LA (LA (LA AK Ag) AE) AU) AH)) (TL (LA (LA (LA (LA Ac AG) AP) AV) AC))) (NW 24 (TL (LA (LA A7 AC) (Nq (-8) 15))) (NW 25 (TL (LA (LA (LA (Pk 1) Ah) AH) (Nq 8 15))) (TL (LA (LA (LA (LA (Pk 2) (Nq (-2) 3)) AA) AH) (Nq 8 15))))))) (NW 30 (NW 28 (NW 27 (TL (LA (LA AI (Nq (-2) 12)) (Nq (-2) 13))) (TL AN)) (NW 29 (TL (LA (LA AG AS) (Nq (-2) 18))) (TL (LA (Pk 1) AL)))) (NW 32 (NW 31 (TL (LA AW (Nq (-2) 21))) (TL (LA A0 (Nq 2 21)))) (NW 33 (TL (LA (LA (Pk 1) AW) AN)) (NW 34 (TL (LA AN (Nq (-2) 22))) (TL (LA (LA (Pk 1) AO) (Nq 2 22))))))))) (NW 53 (NW 44 (NW 39 (NW 37 (NW 36 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA AG A7) AE) AF) AV) Ad) AW) (Nq (-4) 18)) AT)) (OW (LA (LA (LA AB AJ) AH) AW)))) (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA (LA AG A7) AE) (Nq (-2) 10)) AA) AV) Ad) AC) (Nq (-4) 18)) AT)) (OW (LA (LA (LA AF AA) AC) A0))))) (NW 38 (TL AB) (TL AF))) (NW 41 (NW 40 (TL (LA (LA AG AP) AS)) (WJ (Vk (OW AE) (OW (LA AK AE))))) (NW 42 (WJ (Vk (OW Aj) (_qp (OW (LA (vH (Pk 2)) AG)) (OW AP)))) (NW 43 (WJ (Vk (OW (LA (LA (LA AK Ag) AE) AA)) (OW (LA (LA (LA Ac AG) AP) AA)))) (WJ (Vk (OW AP) (Vk (OW (LA (vH (Pk 1)) AS)) (OW (LA (vH (Pk 2)) A8))))))))) (NW 48 (NW 46 (NW 45 (WJ (Vk (OW Ah) (OW (LA Ai Aj)))) (TL AI)) (NW 47 (TL (LA (LA AK AE) AS)) (TL Ak))) (NW 50 (NW 49 (TL (LA (LA (LA (Nq 2 3) (Nq 2 14)) (Nq (-16) 15)) Ar)) (TL (LA (Pk 2) Ar))) (NW 51 (TL (LA (LA (LA (Nq 2 3) AA) AC) (Nq (-8) 15))) (NW 52 (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) (Nq (-54) 8)) (Nq (-19) 4)) (Nq 19 3)) (Nq 16 9)) (Nq 27 10)) (Nq (-108) 0)) (Nq 38 1)) (Nq 108 2)) (Nq (-174) 17)) (Nq 12 6)) (Nq (-19) 20)) (Nq (-27) 24)) (Nq (-19) 23))) As))))) (NW 62 (NW 57 (NW 55 (NW 54 (WJ (Vk (OW (LA (vH (Pk 1)) A3)) (OW AM))) (WJ (Vk (OW Ac) (OW (LA (vH (Pk 1)) AK))))) (NW 56 (WJ (Vk (OW (LA (vH (Pk 1)) AZ)) (OW AD))) BD)) (NW 59 (NW 58 (WJ (Vk (OW AP) (OW (LA (vH (Pk 1)) AE)))) BF) (NW 60 (WJ (Vk (OW (LA (vH (Pk 1)) AX)) (OW AQ))) (NW 61 (WJ (Vk (OW A5) (OW (LA (vH (Pk 1)) A2)))) (WJ (Vk (OW (LA (Pk 1) Ae)) (OW (LA (vH (Pk 2)) A4)))))))) (NW 66 (NW 64 (NW 63 Ao (WJ (Vk (OW (LA (Pk 2) AJ)) (OW (LA (vH (Pk 3)) AA))))) (NW 65 (WJ (Vk (OW (LA (Pk 3) Ae)) (OW (LA (vH (Pk 4)) A4)))) Aq)) (NW 68 (NW 67 (WJ (Vk (OW (LA (Pk 3) AJ)) (OW (LA (vH (Pk 4)) AA)))) (WJ (Vk (OW (LA (vH (Pk 1)) A0)) (OW AW)))) (NW 69 (WJ (Vk (OW (LA (vH (Pk 3)) AX)) (OW (LA (Pk 2) AQ)))) (NW 70 (WJ (Vk (OW (LA (Pk 4) AO)) (OW (LA (vH (Pk 5)) AN)))) (WJ (Vk (OW (LA (Pk 1) Ac)) (OW (LA (vH (Pk 2)) AK)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x800c800f208c801d0870488a548810381074386480105048606280123024247258780806102a800a30222c28242a0402245c2848384800388013100e244e1c7a30340004382e2c2030281822800d0c820c0a242c382c24533c7c3830284a18468002802e5468802d802c802b802a40320c3080298028382a08528027802680251016241c80241410503e40848023800b80010c601052105480221c18802180200c143860000880094c3a104e801f483610465086801e182c4054801c801b801a800680088019102c005680188007205c04048017801680158014407e201c50468011547680050000245648400c585040800e202a1456445a24505c5e346a1c80101480031812284c18240c0c206c3c6e800080044434 0x2a34d03d000018186e2fc435000000000000c839000000000c129039000012126820c45b00000100c02ca41d00000000122a206d00000f1bc62cb861020563057030dc5f00000604c8168c31078de3035c18a84d048a20174202881d0000000044048405000000000c129053000000002a3bd03d00001818ee2fcc3b0000101fd426b847000000002820c45b00000a136823c45b000000001036880700000000442c8405000000000c099411000000004202881d0c0c7717ea3bd03d00000214c000840500000000040380590a07f30ee420c45b000000001c18a84d000000001426d047000000000e0c982500000000042c84050000140fe61dc84100001818ee2fc45b000000001426b847000000003030dc5f000000000c09902d00000000261dc8410000000004048405000000001e378c0d000000001e378c5900001818ee2fd477000000174202881d068d6a13560fb027000000000202881d000000001a35a84d00000000160fb027000000003031dc5f
  (pS 35 (pC 22374 9 0x1144000ec54da7ce6c3eab440f51eec416e539cd872145f19dda62e7e26d9626eeb15b331a2600fcd0caab401ce94152619cf09c78945f0e6e56d1da8286785f88a202b6829a9414673c2f245102d5545938d0cf9496673c2d6451006505352828ce785ad48c27102ca7c6b408ce78530803b1fd1174e663404b40aadce6c3d6ccc689803f3432a23a01a94152619cf09c789a560f42af0baad103d4eb5938d80b3abce785b158c219414f8d6815539cf0b588517c677699a99fcc9bbb62a728786ccb804765542d84c98cf29389693970f7001544aaa59b0e454e5170d101083ca6db2a599cf0b49a4e5ce265f2c005512a6785d9a25391cd54a319b7d23a71808b60b3af678569391cd4358c66dc007a531f42dd4ba109ddecf0bf3d783d0abc2a77ec1a6e42ccef2b37654448e6e792e3c4b49cb9c4cbe56111894b3c2ecb159a4e5c32861544b6a59e15a4e5c32c22312aa86785b04ae5b2986318ca375434a3c2a77c28615d21093b2f3f0a478fc011e4dddb2b768d0d9914c04765542da669584c9acf2a1898d0d9914f75665542da669584c9acf2a189ad231be14cbb2cc64abdd544aab19e16b6a) (pS 42 (pC 5990 6 0x801e0bcc08375536a59b0faf510f7620af25a0b9567361c8490bd20dd4c09a0b9f89b6589bbac2e78a0da2d61422f4ea82b6796ac4d2309c40b29f1792d02739e14801e0bcfaad787d58c0aab19e6c3ebd44c3ac15e4b41f29fa4b339e1695821242f48375302686a67f326eed97262414cbb2ccabbd20cb7d6b52d2c31dde4ea) (pS 53 (pC 4449 1 0x1093141b75c17659956baa8e7ec0fdf8c4d) (pS 52 (pS 40 (pC 22375 10 0x98a0dbaf119ada80e785309c40b29f18502339e14961447b0a4bb22aca61890c3d66d2346d83b0aed0cd812ca35e0d3436f2b1764e70d73439e17442754a3cd519382767922bab842f25c40b6287626d673158991d5e140ea276a3e8084726273c2a4423612c4dd0330d1038c92f39e1608c7a9b68027d272d85806e10c4cbdfd2d510ec8539cfb03fa38023bf9cc7c8e884c0e6889539f09c926a624cf35ec57193ca149310ac807e73c26ae2644d544f3e0ea6c005742393139e1521f9b960f42af0a21acce989d6f2267e96a8876c39e7e81fbf8958d145f19dda64e7c2724b71e855e149765458b7151e174426073444a9cf84e491535312635e10bc9599d310ac8071cf3e17376047571ad2726aa235aca0de89b0aea1726073c2a43f372c3b2b6b04330d10196947b602b06cce6c38862e60a2aecfd2d510ed5579cfd9bf8958d4288061929c5a02a0af39e14961447b0ba25d9151019694658c982fc9f692fce785768535ab2752c5b8e8f0ae90ca5a213aa51e6a8c9c13b3c92589ba0661a206aa0632c0560dd9cf0b23abc3c1d4db51f7742393139e15221082be81e589ba1f69afb26073c098220afa079611a1f69afb26073c095831ea6da009f49cb6174426073444a9cf84e49588035312679af62b8c9e50a498856403f39e135713226bc3c1d4d615d08e4a4e785487e6e56) (pC 22375 7 0x1196941b5af001e0beac606d60cf361c43b931c179133f4b5443b59cf3f40fdfc4ac10d8a0dbaa2d61422d056cf0aa4613881653e30a04673c292c288f61497645594c312187acda468db07615da1843d928f192cbd510ec855607f673f80fe8e308eae4561b096550336ee05c381173ab0e78570f8d9a374251d858c259540cdbb814408b6cd2581cf0ae08e19623b91ab0d1002b52f39f19c9246ac344040ea276654c999cf0b14d86451ed004fa4c5b0b00d1d1ee6a618d0324ce630ad1ec8a9ab903c64dc988564029c73cfb023ab89881d4d9489af0b0ae846909e7f20fe49487e6e)) (pC 4454 4 0x3698904b102c54839cb023dde4dc98904b102c44507396047bbc9b025f8a3c1a68bd7db5511058cf4a594ac6ae66120a716891a963be84b03739e7384ec212097e33bb4e5cfb2e9fd937752)))))
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (As3:(g-z)/32-((g-z)/32)%2+2*(z/32)<=AHl)
 (AyZ:-2*((e+u)%8)<=AHT)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=AHT)
 (AbA:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl:-(k-r+w)<=D \/k-r+w<=D):
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*AHl+19*uhd i v r w g-12*z+27*AHT:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have sm0:=mid.small g0
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=b:=OB bn
 have f2:0<=i+(-b):=OB bi
 have f3:0<=v:=OB vn
 have f4:0<=(1)+(-i)+(-v):=OB iv
 have f5:0<=e:=OB en
 have f6:0<=(1)+(-e):=OB eu
 have f7:0<=r:=OB rn
 have f8:0<=a:=OB an
 have f9:0<=z:=OB zn
 have MX:0<=r+(-e)+(-2)*((r-e)/2):=OB er
 have Pt:0<=(-r)+e+(2)*((r-e)/2):=OB er
 have ZO:0<=((r-e)/2):=OE er rn en eu
 have Mv:0<=k+i:=OB ki
 have Qf:0<=(2)*k+(-w)+(3)*i+(-b)+(-4)*v:=OB so
 have Rc:0<=g+(-32)*(g/32):=OB gd
 have TZ:0<=(-g)+(32)*(g/32):=OB gd
 have OO:0<=z+(-32)*(z/32):=OB zd
 have W8:0<=(-z)+(32)*(z/32):=OB zd
 have MQ:0<=(g/32)+(-(z/32))+(-2)*(((g-z)/32)/2):=OC gd zd
 have Ko:0<=(1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2):=OC gd zd
 have Om:0<=k+(-r)+w+z+(-u):=OB ord
 have RF:0<=(-k)+r+(-w)+(-z)+u:=OB ord
 have Uw:0<=e+u+(-8)*((e+u)/8):=OB tw
 have VQ:0<=(1)+(-e)+(-u)+(8)*((e+u)/8):=OB tw
 have Xt:0<=(2)+(-2)*e+D+(-u)+(8)*((e+u)/8):=OE tw en eu lo
 have PA:0<=AHl+(-2)*(z/32)+(-2)*(((g-z)/32)/2):=OC As3 zd
 have Vu:0<=xx:=OB xn
 have Z9:0<=r+i+(-2)*xx:=OB xu
 have f29:0<=(1)+(-y0):=OB yu
 have Qb:0<=χ+(-2)*(χ/2):=OB xe
 have Rm:0<=(-χ)+(2)*(χ/2):=OB xe
 have yQ:0<=(1)+χ+xx:=OB xl
 have XJ:0<=xx+(-2)*(xx/2):=OB xn
 have Zc:0<=(1)+(-xx)+(2)*(xx/2):=OB xn
 have Xc:(0<=r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/0<=g+(-D)+(-u)+χ):=OB tie
 have WH:(0<=r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 \/0<=(-g)+D+u+(-χ)):=OB tie
 have ZC:0<=g:=OB g0
 have kG:0<=(-g):=OB g0
 have tH:0<=r+(-w)+i:=OB wi
 have f40:(0<=w \/0<=k+w):=OB zero
 have f41:(0<=(-v) \/(0<=(-2)+r/\ 0<=(-w))):=OE z3 vn iv ii
 have qG:(0<=k+(-r)+w+D \/0<=(-k)+r+(-w)+D):=OB zl
 have XW:(0<=(-w) \/(0<=(-1)+i \/0<=(-2)+a)):=OC OJ g0
 have f44:(0<=(-e) \/0<=(-i)+(-v)):=OD src g0 eu
 have Sc:0<=AHl:=OF As3 g0 gd zd zn
 have f46:0<=k+w+i:=OD zero ki ii
 have Oy:0<=(uhd i v r w g):=OB sn
 have ZE:0<=(2)*e+(2)*u+(-16)*((e+u)/8)+AHT:=OB AyZ
 have Sp:0<=(2)+AHT:=OC AyZ tw
 have f50:0<=(2)*e+D+u+(-8)*((e+u)/8):=OE tw en eu lo
 have f51:0<=(-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*AHl+(12)*z+(-19)*χ+(-27)*AHT+(-19)*(uhd i v r w g):=OB KG
 have f52:(0<=(-(χ/2)) \/0<=(-1)+(χ/2)):=OB ii
 have f53:(0<=(-1)+(-(((g-z)/32)/2)) \/0<=(((g-z)/32)/2)):=OB ii
 have f54:(0<=(-k) \/0<=(-1)+k):=OB ii
 have f55:(0<=(-1)+(-((e+u)/8)) \/0<=((e+u)/8)):=OB ii
 have f56:(0<=(-v) \/0<=(-1)+v):=OB ii
 have f57:(0<=(-w) \/0<=(-1)+w):=OB ii
 have f58:(0<=(-r) \/0<=(-1)+r):=OB ii
 have f59:(0<=(-1)+(-(χ/2)) \/0<=(χ/2)):=OB ii
 have f60:(0<=(-(xx/2)) \/0<=(-1)+(xx/2)):=OB ii
 have f61:(0<=(1)+(-((r-e)/2)) \/0<=(-2)+((r-e)/2)):=OB ii
 have f62:(0<=(-((e+u)/8)) \/0<=(-1)+((e+u)/8)):=OB ii
 have f63:(0<=(2)+(-D) \/0<=(-3)+D):=OB ii
 have f64:(0<=(3)+(-((r-e)/2)) \/0<=(-4)+((r-e)/2)):=OB ii
 have f65:(0<=(-e) \/0<=(-1)+e):=OB ii
 have f66:(0<=(3)+(-D) \/0<=(-4)+D):=OB ii
 have f67:(0<=(-1)+(-χ) \/0<=χ):=OB ii
 have f68:(0<=(-3)+(-(χ/2)) \/0<=(2)+(χ/2)):=OB ii
 have f69:(0<=(4)+(-xx) \/0<=(-5)+xx):=OB ii
 have f70:(0<=(1)+(-k) \/0<=(-2)+k):=OB ii
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf r) (.leaf a)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 10 (.leaf w) (.branch 11 (.leaf g) (.leaf (g/32)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (z/32)) (.branch 14 (.leaf (((g-z)/32)/2)) (.leaf u))) (.branch 16 (.leaf ((e+u)/8)) (.branch 17 (.leaf D) (.leaf AHl)))) (.branch 21 (.branch 19 (.leaf xx) (.branch 20 (.leaf y0) (.leaf χ))) (.branch 23 (.branch 22 (.leaf (χ/2)) (.leaf (xx/2))) (.branch 24 (.leaf (uhd i v r w g)) (.leaf AHT)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨MX,Pt⟩⟩,⟨⟨ZO,Mv⟩,⟨Qf,⟨Rc,TZ⟩⟩⟩⟩⟩,⟨⟨⟨⟨OO,W8⟩,⟨MQ,Ko⟩⟩,⟨⟨Om,RF⟩,⟨Uw,⟨VQ,Xt⟩⟩⟩⟩,⟨⟨⟨PA,Vu⟩,⟨Z9,f29⟩⟩,⟨⟨Qb,Rm⟩,⟨yQ,⟨XJ,Zc⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xc,WH⟩,⟨ZC,kG⟩⟩,⟨⟨tH,f40⟩,⟨f41,⟨qG,XW⟩⟩⟩⟩,⟨⟨⟨f44,Sc⟩,⟨f46,Oy⟩⟩,⟨⟨ZE,Sp⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩,⟨⟨⟨⟨f53,f54⟩,⟨f55,f56⟩⟩,⟨⟨f57,f58⟩,⟨f59,⟨f60,f61⟩⟩⟩⟩,⟨⟨⟨f62,f63⟩,⟨f64,f65⟩⟩,⟨⟨f66,f67⟩,⟨f68,⟨f69,f70⟩⟩⟩⟩⟩⟩⟩
end F75A
namespace F75B
open ugQ
private def Xo:Lean.RArray Lh:=(NW 8 (NW 4 (NW 2 (NW 1 (TL AS) Aw) (NW 3 Au Av)) (NW 6 (NW 5 (TL (LA (LA (LA (LA (Nq 2 4) Ad) (Nq 3 0)) Af) (Nq (-4) 2))) (TL (LA AV (Nq 32 7)))) (NW 7 (TL (LA (LA AK AS) (Nq (-2) 9))) (TL (LA (LA (Pk 1) AB) AE))))) (NW 12 (NW 10 (NW 9 (TL (LA (vH (Pk 32)) AU)) (TL A9)) (NW 11 (TL (LA AK AV)) (TL (LA (LA AK Ad) AS)))) (NW 14 (NW 13 (TL (LA (LA (LA (LA (Nq (-2) 8) A8) (Nq (-2) 0)) (Nq 4 2)) A1)) (TL (LA (LA (Pk 1) AM) Ae))) (NW 15 (TL (LA (Pk 2) AC)) (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) (Nq (-54) 4)) (Nq (-19) 8)) (Nq 19 3)) (Nq 16 5)) (Nq 27 6)) (Nq (-108) 0)) (Nq 38 1)) (Nq 108 2)) (Nq (-174) 13)) (Nq 12 11)) (Nq (-19) 10)) (Nq (-27) 14)) (Nq (-19) 12)))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 Ac5 c Xo
  (pC 16705 1 0x77343aeec5002d91665ccb5388a219bc67f85)
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (As3:(g-z)/32-((g-z)/32)%2+2*(z/32)<=AHl)
 (AyZ:-2*((e+u)%8)<=AHT)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=AHT)
 (AbA:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 ->e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/a+2*g<=w+r):
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*AHl+19*uhd i v r w g-12*z+27*AHT:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=i+(-b):=OB bi
 have f2:0<=(1)+(-i)+(-v):=OB iv
 have f3:0<=(1)+(-e):=OB eu
 have f4:0<=(2)*k+(-w)+(3)*i+(-b)+(-4)*v:=OB so
 have f5:0<=(-g)+(32)*(g/32):=OB gd
 have f6:0<=r+i+(-2)*xx:=OB xu
 have f7:0<=(1)+χ+xx:=OB xl
 have f8:0<=(-32)+g:=OC ge gd
 have f9:0<=(-z):=OB zz
 have MX:0<=r+(-g):=OB gr
 have Pt:0<=r+(-w)+i:=OB wi
 have ZO:0<=(-2)*r+w+(-2)*i+(4)*v+(uhd i v r w g):=OB sg
 have Mv:0<=(1)+AHl+(-(g/32)):=OD As3 zz gd
 have Qf:0<=(2)+AHT:=OC AyZ tw
 have Rc:0<=(-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*AHl+(12)*z+(-19)*χ+(-27)*AHT+(-19)*(uhd i v r w g):=OB KG
 exact cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf e) (.leaf k)) (.branch 6 (.leaf w) (.leaf g)))) (.branch 11 (.branch 9 (.branch 8 (.leaf (g/32)) (.leaf r)) (.branch 10 (.leaf xx) (.leaf χ))) (.branch 13 (.branch 12 (.leaf z) (.leaf (uhd i v r w g))) (.branch 14 (.leaf AHl) (.leaf AHT))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨MX,Pt⟩⟩,⟨⟨ZO,Mv⟩,⟨Qf,Rc⟩⟩⟩⟩
end F75B
namespace F75L
open ugQ
private def Xo:Lean.RArray Lh:=(NW 47 (NW 23 (NW 11 (NW 5 (NW 2 (NW 1 (TL AS) (TL A6)) (NW 3 Aw (NW 4 (TL Am) Au))) (NW 8 (NW 6 (TL A7) (NW 7 Av (TL AG))) (NW 9 (TL A8) (NW 10 (TL (LA (LA AU Ah) (Nq (-2) 7))) (TL (LA (LA AV A7) (Nq 2 7))))))) (NW 17 (NW 14 (NW 12 Ay (NW 13 (TL (LA AB (Nq (-32) 11))) (TL (LA AF (Nq 32 11))))) (NW 15 (TL (LA A8 (Nq (-32) 12))) (NW 16 (TL (LA Ad (Nq 32 12))) BC))) (NW 20 (NW 18 (TL (LA (LA (LA (LA AK AV) AE) A8) AH)) (NW 19 (TL (LA (LA (LA (LA Ac AU) AP) Ad) AC)) (TL (LA (LA (LA (Pk 1) Ah) AH) (Nq 8 15))))) (NW 21 (TL (LA (LA (LA (LA (Pk 2) (Nq (-2) 3)) AA) AH) (Nq 8 15))) (NW 22 (TL (LA (LA AI (Nq (-2) 12)) (Nq (-2) 13))) (TL AN)))))) (NW 35 (NW 29 (NW 26 (NW 24 (TL (LA (Pk 1) AO)) (NW 25 (TL (LA AT (Nq (-2) 20))) (TL (LA AL (Nq 2 20))))) (NW 27 (TL (LA (LA (Pk 1) AT) AQ)) (NW 28 (TL (LA AQ (Nq (-2) 22))) (TL (LA (LA (Pk 1) AX) (Nq 2 22)))))) (NW 32 (NW 30 (WJ (Vk (OW AX) (Vk (OW (LA AF AQ)) (Vk (OW (LA AX (Nq 2 22))) (OW (LA (LA (vH (Pk 1)) AL) AX)))))) (NW 31 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA (LA AV Ah) AP) (Nq 2 10)) AJ) A8) AG) AH) (Nq 4 21)) AO)) (OW (LA (LA (LA (LA (LA (LA (LA (LA AV Ah) AP) AB) A8) AG) AL) (Nq 4 21)) AO)))) (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA AU A7) AE) AF) Ad) Ag) AT) (Nq (-4) 21)) AN)) (OW (LA (LA (LA AB AJ) AH) AT)))))) (NW 33 (TL (LA (vH (Pk 32)) AB)) (NW 34 (TL Ad) (TL (LA A7 Ai)))))) (NW 41 (NW 38 (NW 36 (TL (LA A7 Aj)) (NW 37 (TL (LA (LA (LA AV AP) (Nq 2 10)) AG)) (TL (LA (LA (LA AU AE) (Nq (-2) 10)) Ag)))) (NW 39 (TL (LA (LA (LA (LA (LA (Pk 2) (Nq 4 6)) (Nq (-2) 3)) (Nq (-5) 9)) (Nq 4 10)) (Nq 5 0))) (NW 40 (WJ (Vk (OW (LA AU AF)) (OW (LA (LA (LA (Nq 2 6) AP) AS) (Nq (-4) 2))))) (WJ (Vk (OW (LA AU AF)) (Vk (OW Aj) (_qp (OW (LA (vH (Pk 1)) AG)) (OW (LA (Pk 1) Ag))))))))) (NW 44 (NW 42 (TL (LA (LA (LA (LA (Nq (-2) 6) AE) (Nq (-2) 0)) (Nq 4 2)) Ak)) (NW 43 (TL (LA (LA (Pk 1) AI) A9)) (TL Ak))) (NW 45 (TL (LA (LA (LA (Nq 2 3) (Nq 2 14)) (Nq (-16) 15)) Ar)) (NW 46 (TL (LA (Pk 2) Ar)) (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) (Nq (-54) 8)) (Nq (-19) 6)) (Nq 19 3)) (Nq 16 9)) (Nq 27 10)) (Nq (-108) 0)) (Nq 38 1)) (Nq 108 2)) (Nq (-174) 17)) (Nq 12 5)) (Nq (-19) 19)) (Nq (-27) 24)) (Nq (-19) 23))))))))) (NW 71 (NW 59 (NW 53 (NW 50 (NW 48 (WJ (Vk (OW (LA (Pk 5) AZ)) (OW (LA (vH (Pk 6)) AD)))) (NW 49 (WJ (Vk (OW (LA (vH (Pk 4)) A0)) (OW (LA (Pk 3) AW)))) (WJ (Vk (OW (LA (Pk 3) A5)) (OW (LA (vH (Pk 4)) A2)))))) (NW 51 (WJ (Vk (OW (LA (Pk 12) Ae)) (OW (LA (vH (Pk 13)) A4)))) (NW 52 (WJ (Vk (OW AR) (OW (LA (vH (Pk 1)) AI)))) (WJ (Vk (OW (LA (Pk 26) AV)) (OW (LA (vH (Pk 27)) AU))))))) (NW 56 (NW 54 (WJ (Vk (OW (LA (vH (Pk 1)) AL)) (OW AT))) (NW 55 (WJ (Vk (OW (LA (vH (Pk 1)) A0)) (OW AW))) (WJ (Vk (OW (LA (Pk 22) AV)) (OW (LA (vH (Pk 23)) AU)))))) (NW 57 (WJ (Vk (OW (LA (Pk 10) Ae)) (OW (LA (vH (Pk 11)) A4)))) (NW 58 (WJ (Vk (OW (LA (Pk 21) Ac)) (OW (LA (vH (Pk 22)) AK)))) (WJ (Vk (OW (LA (Pk 23) AV)) (OW (LA (vH (Pk 24)) AU)))))))) (NW 65 (NW 62 (NW 60 (WJ (Vk (OW (LA (Pk 11) Ae)) (OW (LA (vH (Pk 12)) A4)))) (NW 61 (WJ (Vk (OW (LA (Pk 36) AF)) (OW (LA (vH (Pk 37)) AB)))) (WJ (Vk (OW Af) (OW (LA (vH (Pk 1)) A6)))))) (NW 63 (WJ (Vk (OW (LA (Pk 24) Ac)) (OW (LA (vH (Pk 25)) AK)))) (NW 64 (WJ (Vk (OW (LA (Pk 6) AZ)) (OW (LA (vH (Pk 7)) AD)))) (WJ (Vk (OW (LA (vH (Pk 5)) A0)) (OW (LA (Pk 4) AW))))))) (NW 68 (NW 66 (WJ (Vk (OW (LA (Pk 4) A5)) (OW (LA (vH (Pk 5)) A2)))) (NW 67 (WJ (Vk (OW (LA (Pk 57) AP)) (OW (LA (vH (Pk 58)) AE)))) (WJ (Vk (OW (LA (Pk 30) AV)) (OW (LA (vH (Pk 31)) AU)))))) (NW 69 (WJ (Vk (OW (LA (Pk 14) Ae)) (OW (LA (vH (Pk 15)) A4)))) (NW 70 (WJ (Vk (OW (LA (Pk 1) A9)) (OW (LA (vH (Pk 2)) AY)))) (WJ (Vk (OW (LA (Pk 7) AZ)) (OW (LA (vH (Pk 8)) AD))))))))) (NW 83 (NW 77 (NW 74 (NW 72 An (NW 73 (WJ (Vk (OW (LA (Pk 49) Ac)) (OW (LA (vH (Pk 50)) AK)))) (WJ (Vk (OW (LA (Pk 73) AF)) (OW (LA (vH (Pk 74)) AB)))))) (NW 75 (WJ (Vk (OW (LA (Pk 24) Ae)) (OW (LA (vH (Pk 25)) A4)))) (NW 76 (WJ (Vk (OW (LA (Pk 7) A5)) (OW (LA (vH (Pk 8)) A2)))) (WJ (Vk (OW (LA (Pk 2) A9)) (OW (LA (vH (Pk 3)) AY))))))) (NW 80 (NW 78 (WJ (Vk (OW (LA (vH (Pk 9)) A0)) (OW (LA (Pk 8) AW)))) (NW 79 (WJ (Vk (OW (LA (Pk 19) AX)) (OW (LA (vH (Pk 20)) AQ)))) (WJ (Vk (OW (LA (Pk 2) Al)) (OW (LA (vH (Pk 3)) Ak)))))) (NW 81 (WJ (Vk (OW (LA (Pk 63) Ac)) (OW (LA (vH (Pk 64)) AK)))) (NW 82 (WJ (Vk (OW (LA (Pk 64) AV)) (OW (LA (vH (Pk 65)) AU)))) (WJ (Vk (OW (LA (Pk 2) AR)) (OW (LA (vH (Pk 3)) AI)))))))) (NW 89 (NW 86 (NW 84 (WJ (Vk (OW (LA (Pk 15) AZ)) (OW (LA (vH (Pk 16)) AD)))) (NW 85 (WJ (Vk (OW (LA (Pk 128) AP)) (OW (LA (vH (Pk 129)) AE)))) (WJ (Vk (OW (LA (Pk 130) AH)) (OW (LA (vH (Pk 131)) AC)))))) (NW 87 (WJ (Vk (OW (LA (Pk 31) Ae)) (OW (LA (vH (Pk 32)) A4)))) (NW 88 (WJ (Vk (OW (LA (Pk 20) AZ)) (OW (LA (vH (Pk 21)) AD)))) (WJ (Vk (OW (LA (Pk 41) Ae)) (OW (LA (vH (Pk 42)) A4))))))) (NW 92 (NW 90 (WJ (Vk (OW (LA (Pk 1) A3)) (OW (LA (vH (Pk 2)) AM)))) (NW 91 (WJ (Vk (OW (LA (Pk 41) AF)) (OW (LA (vH (Pk 42)) AB)))) (WJ (Vk (OW (LA (Pk 58) AP)) (OW (LA (vH (Pk 59)) AE)))))) (NW 93 (WJ (Vk (OW (LA (vH (Pk 18)) AL)) (OW (LA (Pk 17) AT)))) (NW 94 BD (WJ (Vk (OW (LA (Pk 13) Ae)) (OW (LA (vH (Pk 14)) A4)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x800880141cbc08ba801b244a24b628b4301c2c201cb038aa1cac0c0a24a818245896289250803c8c0402207c80172448187420722424284a1c7018148004801a800f0808382440283cae80090c3c5c9e244c482e1c94209024841868244e047a2c5404161850506c186e184e4cb8800d34b2509a281a143e30205436004c18861c642022004e4c6a181210511c76482c58628010800e803344a48032549c44541c88803180303c7e802f3826802e0c46802d802c2024802b4c30802a802920a08028348e58828027802628788025084e10488007800c8024802350608022802180200806801f801e3858801d80038006243e00440008801c3c5e8019084618a23ca6040480181050543a8016801580058013281880120c1280112c982c8a4c3e800b800a08505c56000028405c520c0c800244668001800014101442605a 0x201e612ca218c0d00001129562aa81b000000002233bc7f0a10330cea1ac82f0000150e661ac82d000000000807a84b0000000004288001000000000824cc3f000000000403840302822403c606983f000000002a4ec82f00000d23d80fc42b000014186619c82f000000002e29c46700000510c8258c3d00000f17c606b827000000000807a44b000000002840cc3100001527661ac82d000000001645a81b0000000006069815000000000403804f00001618ea1bc82f00000510c8258c0b000000000606983f0000130cea1ac82f0000050448248c0d000000000828984b000000001e2f8c0d000000000000880900000105f02ddc53000000002a1ac82f000000000000dc5300000e1650118405000000001c13a02500000000162aa81b0000000008248c0d000000000a218c0d00000000180fc42b000000000a08900f00000000302ddc57000000004202881700000000101184050000000000008405000000002c31d437000000002619c82f000000000807984b00000000261ac82d00000000302ddc5300000000160dc455000000000202a01700000000261ac82f
  (pS 31 (pS 30 (pC 20833 1 0x90eb904640822c6fb3ab727bf98e99d1827d789) (pS 39 (pC 4449 1 0xd232c4b9d00b5c1885d01fdde008fa604f7fcd) (pS 47 (pC 14182 12 0x2492eef2c8c49a2422db1633bb59a25271bbcb21d268d0845b6306776b344d08d912a0e31308b6c4cceee004f4b1340db16c4630b68d25d4f2689d6065e1f298bb4c240a0ac4325dd14c4b6ee0ca4f21cb98710db370c5617b4a9b6ba9326adb323465ad3eb3f85e808d6acd323479a0bf0652d66fcc7601fdd85e51bb2834c8c2caa0af5545bb19a589a11b241a20e3130c2e4b1733bb8013d2c4d0cd2a6daeb2669c886aca484e6aab0b262f131b264d8b89268e6a8a45e1786ed9aa1724a43b92698f614332985c90ee49a73d857419c8a46730ae8a58392690f615d62855ef1524249485485da64c28d855ed415a294fe17360) (pS 60 (pC 12646 4 0x1c36910c53a4ea2a3eccb4baaa706ef30e240e1b4886c5886b6d35832f0f94e5da4bc4f60067d29342d235d274d6ca600eee9724e3ed8fcbc8e25056e4118cc299b2488ad4777a793f721fbfe6e6) (pS 51 (pC 4417 1 0x1479d28db85) (pS 48 (pS 49 (pC 4433 1 0x33e9a54d23d85) (pS 50 (pC 16742 3 0x1cdc5d4fb00ba07065e12794e5b9761656b5cb753ed464bf8ac2a52ed472627e4ad68e6e322b206da93ee0beb5da8e4c4fa) (pS 52 (pC 8550 2 0xc85c48e620d6da9ed11536efdc4b7fcd95ad1cd0b910d5907684ba748bf52e5d98e4c4fe) (pS 40 (pC 4449 1 0x1a94e312e7402d7528536ef9c4b7fcd) (pS 40 (pC 20855 17 0x1c81b511763aed00a7e6bbd9a6ce6331b6a02498881d858e018ec41b858a8edd818ed03ead2252d515df2d3626d3b5dcbb2842ca4bb0c0ab85715d88c4625fb855e482fe837a3f57794d946634c0d9665d9e7cd1ed04f5de804fd560be7fce02f8df44c598a338aca388c36899cce2009aa62306aee4b3feba6d91a237189136c01354c454d5dfb8967fcdb03037654c274004d00381b51ce33fe8d7016ec0c7cc116ac36a5aa2bbe5a6c4d2181bb437a3a0026801c0da8e719ff440059eba899e21824d5431abb0a01956bb099e86baaaa0722a3fd6498500cab5d84dc64564041cec197a6aea03f5dc991d2626b2880b755132e64e6f44e23dd859e183e3ade5d943e24032ad7714e42764858919aee5c8e9359a369a8292a8145475d6804edf7f50250d85d94fe4bed0e065872227c7033d1e80fd77640bf4534de8f229d9cc17cb0191fb55129ee9a82f0b4cfb019ed0e0032c42466bb7da3c4d459f417f4e454f685a46b6d35617614c738dde5bd23f7c232061ab61a2bcfe808ebb980ae7f1b4d44fa0a2b7b439aaa9da0a795843f9b413d393400528d23c6e8a744ce0f9916959356e51b35965761661f3e948c7441b6d905ca16f393353e504f3de6cb1923718926e9cb946e74d57e07ebbb023a6e824f118d947ad1b1d6d3acce26d86e54f35df58ff6911ccd33d63ae26f973a45a09ebba013d37e195c46364a42d404931103b0b1d6245bc6baf28a61fc2c558f4808aa6947b0a67944c7b14c8cff06083a9431abbc7498a30f713f220d6da976c454d5dfb8967fcdf1f91ee443565db09cd555152617898c01151ee25d54468b9c9b0af289fce14469b98532c2a43006bb719ff90fc56362a221bc513c5c0cfa889cbba83f49898482f1c5ed09d92151cbb4a4c28d7e80) (pC 14199 13 0x1c81b5117662ed00a7e6bbd9a6ce6331b6a02498881d858eb122eb5e514a3f858a81290ee6382c531479edead235a0ce6e5cfe3d847f2bcfb129810ee850463b7a88a85773db1fcf43f99ed8fc533aa529ad4520fe14e8a583a54d20f614ea0a63715140cb59b840fab4894b614d77b927a6c4de4ad690b653ed092521528bb4a4c28d7ee1860bfa6211e8fd5de5365198d30294662e26f973a4da09ebba013d37e195c463660c62119665d9e7cd22d04f5de804fd560be7fce02f8df44c621196719c57c04f498daeef3d56473fe708e37d1b202e5ba197336c108fc7222b2dcf974716002cf44b6ee5b19c123bc862e61ee80330d2b216ca672124a42c58cd772e4749acd1b4d4801986959e90b5cb2020e760cbd357d01faee4c8e9313458262477af4839d2162a012bdcf80fd770827a36800fa0a2a7a25c96250d0467f50d5cc3be828a9e96c96250d5524d85a29c30e6b0528d14a3f8598b8b50124c440ec2c758916f1aebca2987f0b1563d2022a9a51ec2bcc87f225e91c3554e99878af1f971216acbaa8a09262620c022b2198846041195216d5d92cfe27c5e51463f858ab68280)))))) (pC 4449 1 0xe42e4a81bd18be7dbbccd8d))))))) (pC 8545 1 0x4874960041163eceadf98c99d1827d789))
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (As3:(g-z)/32-((g-z)/32)%2+2*(z/32)<=AHl)
 (AyZ:-2*((e+u)%8)<=AHT)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=AHT)
 (AbA:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 ->e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/w<=2*r+i-4*v) (va:g<=r \/(v=1 ->a=1)):
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*AHl+19*uhd i v r w g-12*z+27*AHT:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=b:=OB bn
 have f2:0<=i+(-b):=OB bi
 have f3:0<=v:=OB vn
 have f4:0<=(1)+(-i)+(-v):=OB iv
 have f5:0<=e:=OB en
 have f6:0<=(1)+(-e):=OB eu
 have f7:0<=a:=OB an
 have f8:0<=z:=OB zn
 have f9:0<=r+(-e)+(-2)*((r-e)/2):=OB er
 have MX:0<=(-r)+e+(2)*((r-e)/2):=OB er
 have Pt:0<=(2)*k+(-w)+(3)*i+(-b)+(-4)*v:=OB so
 have ZO:0<=g+(-32)*(g/32):=OB gd
 have Mv:0<=(-g)+(32)*(g/32):=OB gd
 have Qf:0<=z+(-32)*(z/32):=OB zd
 have Rc:0<=(-z)+(32)*(z/32):=OB zd
 have TZ:0<=(1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2):=OC gd zd
 have OO:0<=k+(-r)+w+z+(-u):=OB ord
 have W8:0<=(-k)+r+(-w)+(-z)+u:=OB ord
 have MQ:0<=(1)+(-e)+(-u)+(8)*((e+u)/8):=OB tw
 have Ko:0<=(2)+(-2)*e+D+(-u)+(8)*((e+u)/8):=OE tw en eu lo
 have Om:0<=AHl+(-2)*(z/32)+(-2)*(((g-z)/32)/2):=OC As3 zd
 have RF:0<=y0:=OB yn
 have Uw:0<=(1)+(-y0):=OB yu
 have VQ:0<=χ+(-2)*(χ/2):=OB xe
 have Xt:0<=(-χ)+(2)*(χ/2):=OB xe
 have PA:0<=(1)+χ+xx:=OB xl
 have Vu:0<=xx+(-2)*(xx/2):=OB xn
 have Z9:0<=(1)+(-xx)+(2)*(xx/2):=OB xn
 have f29:(0<=(-xx) \/(0<=(-g)+xx \/(0<=(-xx)+(2)*(xx/2) \/0<=(-1)+(-χ)+(-xx)))):=OB odd
 have Qb:(0<=(-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) \/0<=(-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)):=OB tie
 have Rm:(0<=r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/0<=g+(-D)+(-u)+χ):=OB tie
 have yQ:0<=(-32)+g:=OC ge gd
 have XJ:0<=(-z):=OB zz
 have Zc:0<=e+(-i):=OC ge no
 have Xc:0<=e+(-v):=OF ve vn iv ii en
 have WH:0<=(-r)+(-w)+(2)*g+a:=OB wm
 have ZC:0<=r+w+(-2)*g+(-a):=OB wm
 have kG:0<=(2)+(4)*r+(-2)*e+(-5)*w+(4)*g+(5)*i:=OB wp
 have tH:(0<=r+(-g) \/0<=(2)*r+(-w)+i+(-4)*v):=OB wv
 have f40:(0<=r+(-g) \/(0<=(-v) \/(0<=(-1)+a/\ 0<=(1)+(-a)))):=OE va vn iv ii
 have f41:0<=(-2)*r+w+(-2)*i+(4)*v+(uhd i v r w g):=OB sg
 have qG:0<=(1)+AHl+(-(g/32)):=OD As3 zz gd
 have XW:0<=(uhd i v r w g):=OB sn
 have f44:0<=(2)*e+(2)*u+(-16)*((e+u)/8)+AHT:=OB AyZ
 have Sc:0<=(2)+AHT:=OC AyZ tw
 have f46:0<=(-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*AHl+(12)*z+(-19)*χ+(-27)*AHT+(-19)*(uhd i v r w g):=OB KG
 have Oy:(0<=(5)+(-((e+u)/8)) \/0<=(-6)+((e+u)/8)):=OB ii
 have ZE:(0<=(-4)+(-(χ/2)) \/0<=(3)+(χ/2)):=OB ii
 have Sp:(0<=(3)+(-(xx/2)) \/0<=(-4)+(xx/2)):=OB ii
 have f50:(0<=(12)+(-((r-e)/2)) \/0<=(-13)+((r-e)/2)):=OB ii
 have f51:(0<=(-AHl) \/0<=(-1)+AHl):=OB ii
 have f52:(0<=(26)+(-r) \/0<=(-27)+r):=OB ii
 have f53:(0<=(-1)+(-χ) \/0<=χ):=OB ii
 have f54:(0<=(-1)+(-(χ/2)) \/0<=(χ/2)):=OB ii
 have f55:(0<=(22)+(-r) \/0<=(-23)+r):=OB ii
 have f56:(0<=(10)+(-((r-e)/2)) \/0<=(-11)+((r-e)/2)):=OB ii
 have f57:(0<=(21)+(-k) \/0<=(-22)+k):=OB ii
 have f58:(0<=(23)+(-r) \/0<=(-24)+r):=OB ii
 have f59:(0<=(11)+(-((r-e)/2)) \/0<=(-12)+((r-e)/2)):=OB ii
 have f60:(0<=(36)+(-g) \/0<=(-37)+g):=OB ii
 have f61:(0<=(-b) \/0<=(-1)+b):=OB ii
 have f62:(0<=(24)+(-k) \/0<=(-25)+k):=OB ii
 have f63:(0<=(6)+(-((e+u)/8)) \/0<=(-7)+((e+u)/8)):=OB ii
 have f64:(0<=(-5)+(-(χ/2)) \/0<=(4)+(χ/2)):=OB ii
 have f65:(0<=(4)+(-(xx/2)) \/0<=(-5)+(xx/2)):=OB ii
 have f66:(0<=(57)+(-w) \/0<=(-58)+w):=OB ii
 have f67:(0<=(30)+(-r) \/0<=(-31)+r):=OB ii
 have f68:(0<=(14)+(-((r-e)/2)) \/0<=(-15)+((r-e)/2)):=OB ii
 have f69:(0<=(1)+(-(g/32)) \/0<=(-2)+(g/32)):=OB ii
 have f70:(0<=(7)+(-((e+u)/8)) \/0<=(-8)+((e+u)/8)):=OB ii
 have f71:(0<=(-(((g-z)/32)/2)) \/0<=(-1)+(((g-z)/32)/2)):=OB ii
 have f72:(0<=(49)+(-k) \/0<=(-50)+k):=OB ii
 have f73:(0<=(73)+(-g) \/0<=(-74)+g):=OB ii
 have f74:(0<=(24)+(-((r-e)/2)) \/0<=(-25)+((r-e)/2)):=OB ii
 have f75:(0<=(7)+(-(xx/2)) \/0<=(-8)+(xx/2)):=OB ii
 have f76:(0<=(2)+(-(g/32)) \/0<=(-3)+(g/32)):=OB ii
 have f77:(0<=(-9)+(-(χ/2)) \/0<=(8)+(χ/2)):=OB ii
 have f78:(0<=(19)+(-xx) \/0<=(-20)+xx):=OB ii
 have f79:(0<=(2)+(-(uhd i v r w g)) \/0<=(-3)+(uhd i v r w g)):=OB ii
 have f80:(0<=(63)+(-k) \/0<=(-64)+k):=OB ii
 have f81:(0<=(64)+(-r) \/0<=(-65)+r):=OB ii
 have f82:(0<=(2)+(-AHl) \/0<=(-3)+AHl):=OB ii
 have f83:(0<=(15)+(-((e+u)/8)) \/0<=(-16)+((e+u)/8)):=OB ii
 have f84:(0<=(128)+(-w) \/0<=(-129)+w):=OB ii
 have f85:(0<=(130)+(-u) \/0<=(-131)+u):=OB ii
 have f86:(0<=(31)+(-((r-e)/2)) \/0<=(-32)+((r-e)/2)):=OB ii
 have f87:(0<=(20)+(-((e+u)/8)) \/0<=(-21)+((e+u)/8)):=OB ii
 have f88:(0<=(41)+(-((r-e)/2)) \/0<=(-42)+((r-e)/2)):=OB ii
 have f89:(0<=(1)+(-(((g-z)/32)/2)) \/0<=(-2)+(((g-z)/32)/2)):=OB ii
 have f90:(0<=(41)+(-g) \/0<=(-42)+g):=OB ii
 have f91:(0<=(58)+(-w) \/0<=(-59)+w):=OB ii
 have f92:(0<=(-18)+(-χ) \/0<=(17)+χ):=OB ii
 have f93:(0<=(-v) \/0<=(-1)+v):=OB ii
 have f94:(0<=(13)+(-((r-e)/2)) \/0<=(-14)+((r-e)/2)):=OB ii
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf a) (.leaf z)))) (.branch 9 (.branch 7 (.leaf r) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 10 (.leaf w) (.branch 11 (.leaf g) (.leaf (g/32)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (z/32)) (.branch 14 (.leaf (((g-z)/32)/2)) (.leaf u))) (.branch 16 (.leaf ((e+u)/8)) (.branch 17 (.leaf D) (.leaf AHl)))) (.branch 21 (.branch 19 (.leaf y0) (.branch 20 (.leaf χ) (.leaf (χ/2)))) (.branch 23 (.branch 22 (.leaf xx) (.leaf (xx/2))) (.branch 24 (.leaf (uhd i v r w g)) (.leaf AHT)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,MX⟩⟩⟩⟩,⟨⟨⟨Pt,⟨ZO,Mv⟩⟩,⟨Qf,⟨Rc,TZ⟩⟩⟩,⟨⟨OO,⟨W8,MQ⟩⟩,⟨Ko,⟨Om,RF⟩⟩⟩⟩⟩,⟨⟨⟨⟨Uw,⟨VQ,Xt⟩⟩,⟨PA,⟨Vu,Z9⟩⟩⟩,⟨⟨f29,⟨Qb,Rm⟩⟩,⟨yQ,⟨XJ,Zc⟩⟩⟩⟩,⟨⟨⟨Xc,⟨WH,ZC⟩⟩,⟨kG,⟨tH,f40⟩⟩⟩,⟨⟨f41,⟨qG,XW⟩⟩,⟨f44,⟨Sc,f46⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Oy,⟨ZE,Sp⟩⟩,⟨f50,⟨f51,f52⟩⟩⟩,⟨⟨f53,⟨f54,f55⟩⟩,⟨f56,⟨f57,f58⟩⟩⟩⟩,⟨⟨⟨f59,⟨f60,f61⟩⟩,⟨f62,⟨f63,f64⟩⟩⟩,⟨⟨f65,⟨f66,f67⟩⟩,⟨f68,⟨f69,f70⟩⟩⟩⟩⟩,⟨⟨⟨⟨f71,⟨f72,f73⟩⟩,⟨f74,⟨f75,f76⟩⟩⟩,⟨⟨f77,⟨f78,f79⟩⟩,⟨f80,⟨f81,f82⟩⟩⟩⟩,⟨⟨⟨f83,⟨f84,f85⟩⟩,⟨f86,⟨f87,f88⟩⟩⟩,⟨⟨f89,⟨f90,f91⟩⟩,⟨f92,⟨f93,f94⟩⟩⟩⟩⟩⟩⟩
end F75L
namespace F75T
open ugQ
private def Xo:Lean.RArray Lh:=(NW 40 (NW 20 (NW 10 (NW 5 (NW 2 (NW 1 (TL AS) (TL A6)) (NW 3 Aw (NW 4 (TL Am) Au))) (NW 7 (NW 6 (TL A7) Av) (NW 8 (TL AG) (NW 9 (TL A8) (TL AU))))) (NW 15 (NW 12 (NW 11 (TL (LA (LA AG Ah) (Nq (-2) 7))) (TL (LA (LA Ag A7) (Nq 2 7)))) (NW 13 (TL A4) (NW 14 Ay (TL (LA AB (Nq (-32) 11)))))) (NW 17 (NW 16 (TL (LA AF (Nq 32 11))) (TL (LA AU (Nq (-32) 12)))) (NW 18 (TL (LA AV (Nq 32 12))) (NW 19 BC (TL (LA (LA (LA (LA AK Ag) AE) AU) AH))))))) (NW 30 (NW 25 (NW 22 (NW 21 (TL (LA (LA (LA (LA Ac AG) AP) AV) AC)) (TL (LA (LA AD (Nq (-2) 12)) (Nq (-2) 13)))) (NW 23 (TL AA) (NW 24 (TL (LA (LA AG AS) (Nq (-2) 16))) (TL (LA (Pk 1) AR))))) (NW 27 (NW 26 (TL (LA AN (Nq (-2) 19))) (TL (LA AO (Nq 2 19)))) (NW 28 (TL (LA (LA (Pk 1) AN) AA)) (NW 29 (TL (LA AA (Nq (-2) 20))) (TL (LA (LA (Pk 1) AJ) (Nq 2 20))))))) (NW 35 (NW 32 (NW 31 (WJ (Vk (OW AJ) (Vk (OW (LA AF AA)) (Vk (OW (LA AJ (Nq 2 20))) (OW (LA (LA (vH (Pk 1)) AO) AJ)))))) (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA AG A7) AE) AF) AV) Ad) AN) (Nq (-4) 16)) AI)) (OW (LA (LA (LA AB AX) AH) AN))))) (NW 33 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA (LA AG A7) AE) (Nq (-2) 10)) AQ) AV) Ad) AC) (Nq (-4) 16)) AI)) (OW (LA (LA (LA AF AQ) AC) AO)))) (NW 34 (TL (LA (vH (Pk 32)) AB)) (TL AV)))) (NW 37 (NW 36 (TL (LA A7 Ai)) (TL (LA A7 Aj))) (NW 38 (TL AC) (NW 39 (TL AH) (TL (LA (LA (Pk 1) AQ) A5)))))))) (NW 60 (NW 50 (NW 45 (NW 42 (NW 41 (TL (LA (LA (LA AG AF) AS) AQ)) (WJ (Vk (OW Aj) (OW (LA (vH (Pk 2)) AG))))) (NW 43 (TL (LA (LA A7 A2) (Nq (-8) 23))) (NW 44 (TL (LA (LA (LA (Pk 1) Ah) A5) (Nq 8 23))) (TL (LA (LA (Pk 1) Al) (Nq 2 24)))))) (NW 47 (NW 46 (TL (LA (LA (Nq 2 3) (Nq (-16) 24)) Ax)) (WJ (Vk (OW (LA (LA (LA (LA AG AE) (Nq (-2) 10)) Ad) A2)) (OW (LA (LA (LA AG (Nq (-2) 10)) AS) (Nq 2 22)))))) (NW 48 (WJ (Vk (OW (LA Ah AX)) (_qp (OW (LA (LA (Nq 2 3) AQ) (Nq (-8) 26))) (OW (LA (LA (Nq (-2) 3) AX) (Nq 8 26)))))) (NW 49 (TL (LA (Nq 2 3) Ax)) (TL (LA (LA (LA (LA (Nq (-2) 4) AE) (Nq (-2) 0)) (Nq 4 2)) BI)))))) (NW 55 (NW 52 (NW 51 (TL (LA (LA (Pk 1) AD) A9)) (TL BI)) (NW 53 (TL (LA (Pk 2) Ax)) (NW 54 (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) (Nq (-54) 8)) (Nq (-19) 4)) (Nq 19 3)) (Nq 16 9)) (Nq 27 10)) (Nq (-108) 0)) (Nq 38 1)) (Nq 108 2)) (Nq (-174) 15)) (Nq 12 6)) (Nq (-19) 18)) (Nq (-27) 25)) (Nq (-19) 27))) (WJ (Vk (OW (LA (Pk 1) BK)) (OW (LA (vH (Pk 2)) Ar))))))) (NW 57 (NW 56 (WJ (Vk (OW (LA (Pk 31) BL)) (OW (LA (vH (Pk 32)) Ax)))) (WJ (Vk (OW (LA (Pk 31) A5)) (OW (LA (vH (Pk 32)) A2))))) (NW 58 (WJ (Vk (OW Ae) (OW (LA (vH (Pk 1)) A4)))) (NW 59 BB (WJ (Vk (OW (LA (vH (Pk 1)) Ac)) (OW AK)))))))) (NW 70 (NW 65 (NW 62 (NW 61 (WJ (Vk (OW AJ) (OW (LA (vH (Pk 1)) AA)))) (WJ (Vk (OW (LA (vH (Pk 1)) AL)) (OW AT)))) (NW 63 BF (NW 64 (WJ (Vk (OW Ac) (OW (LA (vH (Pk 1)) AK)))) (WJ (Vk (OW Ai) (OW (LA (vH (Pk 1)) AS))))))) (NW 67 (NW 66 (WJ (Vk (OW (LA (Pk 36) AF)) (OW (LA (vH (Pk 37)) AB)))) (WJ (Vk (OW (LA (Pk 4) Al)) (OW (LA (vH (Pk 5)) Ak))))) (NW 68 (WJ (Vk (OW (LA (Pk 5) BJ)) (OW (LA (vH (Pk 6)) BH)))) (NW 69 Ao (WJ (Vk (OW (LA (Pk 38) AF)) (OW (LA (vH (Pk 39)) AB)))))))) (NW 75 (NW 72 (NW 71 (WJ (Vk (OW (LA (Pk 4) BJ)) (OW (LA (vH (Pk 5)) BH)))) (WJ (Vk (OW (LA (Pk 1) A9)) (OW (LA (vH (Pk 2)) AY))))) (NW 73 (WJ (Vk (OW (LA (Pk 32) A5)) (OW (LA (vH (Pk 33)) A2)))) (NW 74 (WJ (Vk (OW (LA (Pk 1) Ae)) (OW (LA (vH (Pk 2)) A4)))) (WJ (Vk (OW (LA (Pk 32) AF)) (OW (LA (vH (Pk 33)) AB))))))) (NW 78 (NW 76 An (NW 77 (WJ (Vk (OW (LA (Pk 39) AF)) (OW (LA (vH (Pk 40)) AB)))) (WJ (Vk (OW (LA (vH (Pk 2)) AL)) (OW (LA (Pk 1) AT)))))) (NW 79 (WJ (Vk (OW (LA (Pk 2) Ac)) (OW (LA (vH (Pk 3)) AK)))) (NW 80 BD (WJ (Vk (OW (LA (Pk 44) A5)) (OW (LA (vH (Pk 45)) A2)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x8001803480480808089e1052402c483e34968029801e80115854802b24400c5a804b5890285058705c586468802680428015382610500402001a1026543e104008068005102854500c48645a803858a0241a802a80174430803c5440288a801b606c1410806b806a80692898806880678066285c806580648063806280618060802f283e805f805e0c5f801f805d805c805b805a802d8059805880578056585c2842209c80550c0a802500500c1480540c56805380528051801300088050804f804e804d804c804a801d8049800f0c4680472882804680451c1880238044800c20288043545f101480418040803f800228402428646e0848803e803d28944836004668868003803b107c4078803a2076803980378036803580338032102e803180301016802e801a544e80041828002e80088010802c800d0c0c105c181280281c92688c8027802480223c8880218020207e58565074242680076c668012801c800b5c841c7218448000403c801980188016085280068009800a80140000041a545e0080800e6c620404384a384c 0x624901500000000264dc83300001326e41ac0370709681fcc22902700000100c023881b00001b18f237dc85000000000202881b0000081fcc22a427000000004431841b00001a21c606d45f00000a10560fbc65000000000e499813000000001647a81d000000003631e88d0302650448148c0d0a8c131ee419bc89000000001e44ac65050bab07de3284050907eb07de3284050000000004038009000000000623901500000000121384030000a806cc22902f0000120dde44a85d098f720cde44a85d0709a81fce3998130a8bea17641fbc8900000706483e8c15000000002c38d44f010a6101500d9845098f720d5c25a83f0d8c781b722ddc8500000000103f984500000a17560fbc650d8c7a21f036e45b000000002a2fa85d00001a21c606d460000000001c26a07700000000142eb83f00001715f02ce45b000000000017880900000000264dc835000000000606d45f00000000203cc83d000000001c2588530692ec08de15a85d0591ea07e41fbc8900001518263dc8330302641f521488530181a405d2148853000000001c26a84300000001500d9845000000002218c02d0000120fd60fbc65000000002017c83700000d25d811bc2b0a0eb00e5c26a07f038e661148138c15000000001c268853000000004202a01b000000000c0994110000181b4606e45b00000e12d03f9845000000003443e46f000000000002a01b00000000302ce45b000000001811bc2b0692eb23d812984500000201c201801b00000000060690170000131ee41ab84b000000002a30584f00000101500d98450181b816ee2cd8570b90a3036c2ad44f07912e12d632a81f00000b07de328405000000001e44b84b000000001647a81f0d8c7816ee2cd8570000000004038403000000000e399813038e661146069015000022024202a01b000000002e428c0d0000141d601dc83700000000241fbc8907912b19540fc83f000000002c2ad44f000000003631e46f00000b19540fc83f000000001e44a85d000000001c26a07f00001b18f443e46f00000000263dc8350000000000008809000000001c25a07f00001b18f036e45b00000000283ac0390000000012148853000000000606901500000000263dc833000000003036e45b000000000e39984500001816ee2cd857000000003631e887000000000202a01b00000000160fbc65
  (pS 46 (pC 4449 1 0xc2d25338ad943b3568481843373680ff5f289) (pS 31 (pC 12641 1 0x940c21dcc7866e4cd3b6910ed62bb170cf5f0709) (pS 47 (pC 8545 1 0x11373dffb68365c2cd5a12a99cf9e1e004f53c811e51) (pS 54 (pC 4449 1 0x8cf130ee9335b912d94d45d684b267af0027a989) (pS 41 (pS 55 (pS 56 (pC 4454 3 0x5d8894c2b45b2ce8129c03fd7800aea6271bb9bd8dc15de94dab6919eb8515e8a61aa9a96a19c6e17b72) (pS 60 (pC 5991 11 0x276640474eb2c75d66a62403990166eab648e5d719a9898838f0608d136c876b8538f06045af79190ed5878620f360cdc8b244435c2c439106c351ea0cdc665db2745e32362da33d5d6162e306404b74a4689b6e4b5c2ae721887e16235543dca6090cc8187d5b5048672c1c96a34b154cf578815efe2d02186404b74aa62430972867ae1628638dc152344db221ae1463cd57ec8b244435c2c40c79aafd915efe4886ac3ae635887e162073b500d77b1b2beb15a5030e810ce431e6a8d222a698d6ada467ae1463cd51a4454d70b5a567ae16120857a1b925b1d99671b857658f24b63b5146e1601fbc63330c6b70af8db8a237857a) (pC 22391 13 0x9d99590d291dad75445aeb3298900e656434a4a334e482b5c66531311319ac4ac8370ad16cb3a04af00fdaf0015ca62612a5bbc17d468f46ada166d70b52dde0befe8acd729fcb16a19eac38e72de2dcacb672ba1866a26159aec5d33d587408619012dd5b769a344db49ae146404b5448b648e56b8588a90db2f4fbfa2b8b1c4503a2e5370dce59eac570b1ce5bc5b9596ce57430cd44c2b35d8ba67ab0e810cfce292c2ad665553397616a5bbc17d22d34fb2203ab0e82da7a31fc2c44338a4b0ab599554ce5d85b08a06fab196e88b4d3edcb0eafb1b1682da7a31fc2c4433f3d4c66b136dd7d16cb311a04af00fdaf0015ca720278ac6c2491c652f2a1de3a91016b8538ca5e54519a72220d70b10e292c02c4d5ea8365322afb032b5c66531be3199c79d836f30fd08f88bf24687561c0bb9b0e5b6cda6bb0cf5075115a6b8512810c82059e8c7f0b10638a21ec29e18a660a31dc29e0284f30a79002b959c679836f30a716b52cdae1611c52580589abccd536550d41b8531c510f614f0c46b0518ee14f014279853c19a5acf65c45a6f1d521d5c8e1682059e8c7f0b10638a21ec29e188d60a31dc29e0284f30a790c2a21af333cf65954310df4e04b066d7e01fb930832025aa34e0d612899b5c2c13f4ecc80d32be1367c03f6bc005729899074b08b4ecd0942f0ae292c02c4d588caeca4bb0baad188b272bb2650c3aa82605889328fe163a1954bbc51164f6684e2d878c31c510f614f0c5330518ee14f014279853c7472))) (pS 63 (pS 74 (pC 4449 1 0x946740bce61b65f8f0d376229a06d19b983fc7c9) (pS 58 (pC 6007 10 0xc70621ec28cd2bf63bc75305af09b92e5b69e8c7f0b10f4334afd8e98829f670b5e1372466151b06cb5450c924ad70b107863c20a31dc29e0cd2bf63a0a7d982d784dc9198546c1b2d51432492b5c2c41e0cd2d67b2e426f1d521d5e41fc2d040b3d18fe1620e615454bbad011e2eeb86a19eae782bcac5da906c1fcef6a242128a54af2b99b5f102b9ec6a03c1cc2a8a9775a0233105dd70d633d5cf057958bd5b50709cb072592f8d8ba6b19eaf80fefe2d00f0c7841463b853c39855152eeb40460bbae1a867ab9e0af2b17ab6a0e13960e4b25f1b174d633d5f01fdfc5a01e430cd2d67b2e7ccd6b49b4acdafb015d13093aaecf2604c938e949cdaf947e2712ba110c2cb006a12f25009f29cad71994c4c7006a12f25009c8e56b8cca62622f74a24e79281ed7b07cc0b1ab0e31e6a885064439ae1620940c351a9e3716908ed62bf9b16beff6b3d5d491f163d0063cd53e63d9ae16b42cdae161057a1b925b1d99670dc2bb432c7925b1da8a1b85802530f471b986ed6283d6725af1b72d70aba110c2cb12b8986c172bb6e9a0d70b1c4ae261b363d6ddb83c6935c2c46aa3611b4793b2650c392aaf8986c172bb6e9a4d70b1c4aabe261b363d6ddb74d26b8588551546f5308ca9d878c15c09ab42d3b3cfb44b25f145645aef353c4c9e430f915cf8441f858884867c2af5a5dc70229b4993b10fab59cdaff3328fc4e3574221859672d1324c63f858e1ccabbd8d957942c85148a6ac3a0b69e8c7f0b110d319a956232a85dee89399084c0b567ab24f5de4c20af4530d54d4b50ce1b85767a72) (pC 5991 6 0x2c73a32c939d0992777730ddadeb7675c2ae8486165ac01a46804f94c5d78cd4fd9363ad01e9f5c81ed34fb4a757585c35963d197425a42832729ae1622cb1e8cba12d7cc7b35dd26dcc59eb8584))) (pC 22647 9 0x2a585542f264986dd48a0b5c2d4b0aa85e5009c88935c2c454b0aa85e503da6c36b5a966d58786b4ea4664986dd4e4381c5aeb3298db00691a01391bb032b5c66531b10e389e769b69d48cd0dbaa88701c5abf1ab6b328c9d80348c850646ec0cad71994c6c4435a75237ce933586c9b44809f03c03f6bc0057298d848084e774ba181324baa086ff8b5d868b1ae5df67a31fc2c44273aa12e8503da6baa62d5acca316837d9e8c7f0b110d1309be8b6598a9e6421292dbfe66d7f63f47c1c9e5323091309be8b65999a44345490e0716bacca63506fb3d18fe162226137d16cb3153cc842532027c0f00fdafec4749c0057299184809a20f360649c7491196b855d0886165971fc1620fc2c71079b030a681e8bd74dde64585ae157382c41f85887cc020bb0ce586171bc90a28a68191c6b8520c5361297983e669c88a35c2c44c0ae00d5c2e34ecf3d1cb0fa90b16e59b5e90fd262612766444a604779d2839b5f28fc4e2574221859672d1324c63f858ed546d340d1f6d06ca610f88ac2b57d46c66518f5500e6616a340d849ef7037c85159d6b8ccbe263a1954136d3d20fe162157549a6c1948361f52156d6336aed6a18b8c2ace637050b327621a291416b8572db4f463f85881ccab398d957942c85148a3561d7382c41f85888644e0bb0ce637050b2162d2336b8598727a74))) (pS 58 (pC 5991 15 0x18e0c47b0a04ae34a7d43b1de749159d70aba12185964144c9319fc2c7012b8d29f5ed81466bc5ad6b3d70b0824ae97b6dbb4c779d29cebc324ae84861659051324c67f0b1c24ae97b6dbb4ca335e3aa93af493085db69e8cfe162271e81e1129811dc74a0e7af947e4e25742430b2c2f0092cf621c4f2a0bae634f131d3d81a3f06b290e115a545d719a9891780495c59ca72eb98d3c4c75000460f1c470284d3ad32bfd80f574b898f8619a57ec74eb2875e13725f85e014689b662eb8cd4c483d0b11916bdfc9cbab19a8c58e76b72d9d7619876ea5e6a6ac30b40866e178059baad923975c66a6262154bb0327db330a0dd304daf008fab8005f518b8c316d0519bc2bd1e18a660a33b853c07844a604771d2839ebe51f93895d090c2cb0bc024b3d88713ca82eb98d3c4c74f6068fc1aca43845695175c66a6245e0125716729cbae634f131d4001183c711c0a134eb4caff603d5d2e263e186695fb1d3aca1d784dc97e178051a26d98bae3353120f42c4645af7f272eac66a31639dadcb675d8661dba979a9ab0c2d0219b85e0166eab648e5d719a98988552ec0c9f6ccc28374c136bc023eae0017d462e31b41446f0af47823c5b48c5e15cb1b070f83594d23c0954cf5e004f531204ae34a7d43ba73858b50cf5c2892b85e4e2350ccb38dc283939901a738425133d78013d4c4cf4e4a08f16d2317857270) (pC 22375 8 0xf2c86948e9d678ebacd4c48bcb21a52519a724175c66a626201e5929811dade941cf5f28fc9c4ae84861659541344c9321fc2c72a8aa37a984654ec3c63d4c66b12b20dc2b45be6c4ba04b300ff5e002ba98984a96ef03f50ac74fb2203ae16c259c0c2b12ca334e492eb8cd4c4c454b7781fa856519ac4bd6ada967ae1612d01856649dde97233ae944ae8486165ad01857fb22ce57203ae44c75a030aff645927203ae44c45486d9615fec8ca6e1b9233d5e617aad29b6dd7d7add03bb7cdd115cd4eac30b416d3d19fc2c43d6a98cb7071ee4e58392d44c2b35d8b667abc40af7f16810d680c2b3488a9aee936e52cf5c6689847e92)))))))
  h (by decide+kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (As3:(g-z)/32-((g-z)/32)%2+2*(z/32)<=AHl)
 (AyZ:-2*((e+u)%8)<=AHT)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=AHT)
 (AbA:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 ->e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 ->2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/2*g-r-i<=2*n):
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*AHl+19*uhd i v r w g-12*z+27*AHT:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=AbA
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split<;>simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨BdK,CDK⟩:=Wu un np gp
 by_contra! KG
 have f0:0<=i:=OB ii
 have f1:0<=b:=OB bn
 have f2:0<=i+(-b):=OB bi
 have f3:0<=v:=OB vn
 have f4:0<=(1)+(-i)+(-v):=OB iv
 have f5:0<=e:=OB en
 have f6:0<=(1)+(-e):=OB eu
 have f7:0<=r:=OB rn
 have f8:0<=a:=OB an
 have f9:0<=z:=OB zn
 have MX:0<=r+(-e)+(-2)*((r-e)/2):=OB er
 have Pt:0<=(-r)+e+(2)*((r-e)/2):=OB er
 have ZO:0<=((r-e)/2):=OE er rn en eu
 have Mv:0<=(2)*k+(-w)+(3)*i+(-b)+(-4)*v:=OB so
 have Qf:0<=g+(-32)*(g/32):=OB gd
 have Rc:0<=(-g)+(32)*(g/32):=OB gd
 have TZ:0<=z+(-32)*(z/32):=OB zd
 have OO:0<=(-z)+(32)*(z/32):=OB zd
 have W8:0<=(1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2):=OC gd zd
 have MQ:0<=k+(-r)+w+z+(-u):=OB ord
 have Ko:0<=(-k)+r+(-w)+(-z)+u:=OB ord
 have Om:0<=AHl+(-2)*(z/32)+(-2)*(((g-z)/32)/2):=OC As3 zd
 have RF:0<=xx:=OB xn
 have Uw:0<=r+i+(-2)*xx:=OB xu
 have VQ:0<=(1)+(-y0):=OB yu
 have Xt:0<=χ+(-2)*(χ/2):=OB xe
 have PA:0<=(-χ)+(2)*(χ/2):=OB xe
 have Vu:0<=(1)+χ+xx:=OB xl
 have Z9:0<=xx+(-2)*(xx/2):=OB xn
 have f29:0<=(1)+(-xx)+(2)*(xx/2):=OB xn
 have Qb:(0<=(-xx) \/(0<=(-g)+xx \/(0<=(-xx)+(2)*(xx/2) \/0<=(-1)+(-χ)+(-xx)))):=OB odd
 have Rm:(0<=r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/0<=g+(-D)+(-u)+χ):=OB tie
 have yQ:(0<=r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 \/0<=(-g)+D+u+(-χ)):=OB tie
 have XJ:0<=(-32)+g:=OC ge gd
 have Zc:0<=(-z):=OB zz
 have Xc:0<=e+(-i):=OC ge no
 have WH:0<=e+(-v):=OF ve vn iv ii en
 have ZC:0<=u:=OB un
 have kG:0<=(-u):=OB un
 have tH:0<=(1)+D+(-n):=OB nd1
 have f40:0<=r+(-g)+i+D:=OB lg
 have f41:(0<=(-v) \/0<=(-2)+r):=OE vr vn iv ii
 have qG:0<=e+n+(-8)*((n+e)/8):=OB BdK
 have XW:0<=(1)+(-e)+(-n)+(8)*((n+e)/8):=OB BdK
 have f44:0<=(1)+(-((n+e)/8))+(2)*(((n+e)/8)/2):=OB BdK
 have Sc:0<=(2)*e+(-16)*(((n+e)/8)/2)+AHT:=OB CDK
 have f46:(0<=r+w+(-2)*g+(-a)+n \/0<=r+(-2)*g+i+(2)*n):=OB nv
 have Oy:(0<=(-e)+(-D) \/(0<=(2)*e+D+(-8)*((D+2*e)/8)/\ 0<=(-2)*e+(-D)+(8)*((D+2*e)/8))):=OB nd2
 have ZE:0<=(2)*e+AHT:=OD CDK np en
 have Sp:0<=(-2)*r+w+(-2)*i+(4)*v+(uhd i v r w g):=OB sg
 have f50:0<=(1)+AHl+(-(g/32)):=OD As3 zz gd
 have f51:0<=(uhd i v r w g):=OB sn
 have f52:0<=(2)+AHT:=OC AyZ tw
 have f53:0<=(-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*AHl+(12)*z+(-19)*χ+(-27)*AHT+(-19)*(uhd i v r w g):=OB KG
 have f54:(0<=(1)+(-(((n+e)/8)/2)) \/0<=(-2)+(((n+e)/8)/2)):=OB ii
 have f55:(0<=(31)+(-AHT) \/0<=(-32)+AHT):=OB ii
 have f56:(0<=(31)+(-n) \/0<=(-32)+n):=OB ii
 have f57:(0<=(-((r-e)/2)) \/0<=(-1)+((r-e)/2)):=OB ii
 have f58:(0<=(-(xx/2)) \/0<=(-1)+(xx/2)):=OB ii
 have f59:(0<=(-1)+(-k) \/0<=k):=OB ii
 have f60:(0<=(-xx) \/0<=(-1)+xx):=OB ii
 have f61:(0<=(-1)+(-(χ/2)) \/0<=(χ/2)):=OB ii
 have f62:(0<=(-r) \/0<=(-1)+r):=OB ii
 have f63:(0<=(-k) \/0<=(-1)+k):=OB ii
 have f64:(0<=(-i) \/0<=(-1)+i):=OB ii
 have f65:(0<=(36)+(-g) \/0<=(-37)+g):=OB ii
 have f66:(0<=(4)+(-((n+e)/8)) \/0<=(-5)+((n+e)/8)):=OB ii
 have f67:(0<=(5)+(-((D+2*e)/8)) \/0<=(-6)+((D+2*e)/8)):=OB ii
 have f68:(0<=(-AHl) \/0<=(-1)+AHl):=OB ii
 have f69:(0<=(38)+(-g) \/0<=(-39)+g):=OB ii
 have f70:(0<=(4)+(-((D+2*e)/8)) \/0<=(-5)+((D+2*e)/8)):=OB ii
 have f71:(0<=(1)+(-(g/32)) \/0<=(-2)+(g/32)):=OB ii
 have f72:(0<=(32)+(-n) \/0<=(-33)+n):=OB ii
 have f73:(0<=(1)+(-((r-e)/2)) \/0<=(-2)+((r-e)/2)):=OB ii
 have f74:(0<=(32)+(-g) \/0<=(-33)+g):=OB ii
 have f75:(0<=(-(((g-z)/32)/2)) \/0<=(-1)+(((g-z)/32)/2)):=OB ii
 have f76:(0<=(39)+(-g) \/0<=(-40)+g):=OB ii
 have f77:(0<=(-2)+(-(χ/2)) \/0<=(1)+(χ/2)):=OB ii
 have f78:(0<=(2)+(-k) \/0<=(-3)+k):=OB ii
 have f79:(0<=(-v) \/0<=(-1)+v):=OB ii
 have f80:(0<=(44)+(-n) \/0<=(-45)+n):=OB ii
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf e) (.leaf r)) (.branch 6 (.leaf a) (.leaf z)))) (.branch 10 (.branch 8 (.leaf ((r-e)/2)) (.branch 9 (.leaf k) (.leaf w))) (.branch 12 (.branch 11 (.leaf g) (.leaf (g/32))) (.branch 13 (.leaf (z/32)) (.leaf (((g-z)/32)/2)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf u) (.branch 16 (.leaf AHl) (.leaf xx))) (.branch 19 (.branch 18 (.leaf y0) (.leaf χ)) (.branch 20 (.leaf (χ/2)) (.leaf (xx/2))))) (.branch 24 (.branch 22 (.leaf D) (.branch 23 (.leaf n) (.leaf ((n+e)/8)))) (.branch 26 (.branch 25 (.leaf (((n+e)/8)/2)) (.leaf AHT)) (.branch 27 (.leaf ((D+2*e)/8)) (.leaf (uhd i v r w g))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨MX,Pt⟩,⟨ZO,⟨Mv,Qf⟩⟩⟩,⟨⟨Rc,TZ⟩,⟨OO,⟨W8,MQ⟩⟩⟩⟩⟩,⟨⟨⟨⟨Ko,Om⟩,⟨RF,⟨Uw,VQ⟩⟩⟩,⟨⟨Xt,PA⟩,⟨Vu,⟨Z9,f29⟩⟩⟩⟩,⟨⟨⟨Qb,Rm⟩,⟨yQ,⟨XJ,Zc⟩⟩⟩,⟨⟨Xc,WH⟩,⟨ZC,⟨kG,tH⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f40,f41⟩,⟨qG,⟨XW,f44⟩⟩⟩,⟨⟨Sc,f46⟩,⟨Oy,⟨ZE,Sp⟩⟩⟩⟩,⟨⟨⟨f50,f51⟩,⟨f52,⟨f53,f54⟩⟩⟩,⟨⟨f55,f56⟩,⟨f57,⟨f58,f59⟩⟩⟩⟩⟩,⟨⟨⟨⟨f60,f61⟩,⟨f62,⟨f63,f64⟩⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩,⟨⟨⟨f70,f71⟩,⟨f72,⟨f73,f74⟩⟩⟩,⟨⟨f75,⟨f76,f77⟩⟩,⟨f78,⟨f79,f80⟩⟩⟩⟩⟩⟩⟩
end F75T
theorem OvK (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (no:0<g ->i<=e) (OJ:g=0 ->w<=0 \/1<=i \/2<=a) (src:g=0 ->e=1 ->i+v=0)
 (mid:AZh i v k r e w g a)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (As3:(g-z)/32-((g-z)/32)%2+2*(z/32)<=AHl)
 (AyZ:-2*((e+u)%8)<=AHT)
 (Wu:u=0 ->0<n ->0<g ->(n+e)%8<=1/\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=AHT)
 (AbA:ush i r e w g a z u D χ):
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*AHl+19*uhd i v r w g-12*z+27*AHT:=by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero,one_mul,cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 . exact F75A.row ft tw nd no OJ src mid AA0 As3 AyZ Wu AbA g0 wi zero z3 zl
 have gp:0<g:=by omega
 have DQT:=F75T.row ft tw nd no OJ src mid AA0 As3 AyZ Wu AbA ge zz ve
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 . by_cases away:2*g<=r+i \/a+2*g<=w+r
   . by_cases wi:w<=r+i
     . exact F75B.row ft tw nd no OJ src mid AA0 As3 AyZ Wu AbA ge zz ve gr X4 fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.ZU
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact F75L.row ft tw nd no OJ src mid AA0 As3 AyZ Wu AbA ge zz ve wm wp (.inl gr) (.inl gr)
   obtain ⟨un,np,nv⟩:=AA0 gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact DQT (OD un ord zz) (OE gr ii lo np) (OC ge gr) un np nv
 . exact DQT kn lg vr un np nv0
 . exact F75L.row ft tw nd no OJ src mid AA0 As3 AyZ Wu AbA ge zz ve wm wp (.inr wv) (.inr va)
end ProximityPrize.SubmissionBinaryLower.T60
