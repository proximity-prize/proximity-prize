import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
private abbrev _r2 {a b c:Prop} (h:c):a\/b\/c:=Or.inr (Or.inr h)
private abbrev _r4 {a b c d e:Prop} (h:e):a\/b\/c\/d\/e:=_r2 (_r2 h)
private abbrev _r8 {a1 a2 a3 a4 a5 a6 a7 a8 b:Prop} (h:b):a1\/a2\/a3\/a4\/a5\/a6\/a7\/a8\/b:=_r4 (_r4 h)
private abbrev UO {a b c:Prop} (h:b):a\/b\/c:=Or.inr (Or.inl h)
private abbrev _l2 {a b c d:Prop} (h:c):a\/b\/c\/d:=_r2 (Or.inl h)
private abbrev _l3 {a b c d e:Prop} (h:d):a\/b\/c\/d\/e:=_r2 (UO h)
private abbrev _l4 {a b c d e f:Prop} (h:e):a\/b\/c\/d\/e\/f:=_r4 (Or.inl h)
private abbrev _l5 {a b c d e f g:Prop} (h:f):a\/b\/c\/d\/e\/f\/g:=_r4 (UO h)
private abbrev _l6 {a b c d e f g h0:Prop} (h:g):a\/b\/c\/d\/e\/f\/g\/h0:=_r4 (_l2 h)
private abbrev _l7 {a b c d e f g h0 i:Prop} (h:h0):a\/b\/c\/d\/e\/f\/g\/h0\/i:=_r4 (_l3 h)
private abbrev _l8 {a1 a2 a3 a4 a5 a6 a7 a8 b c:Prop} (h:b):a1\/a2\/a3\/a4\/a5\/a6\/a7\/a8\/b\/c:=_r8 (Or.inl h)
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
open jZ.jY
private theorem y0(z:iW)(h:((z.x18-z.x19)/2)=0):Qy z:=by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*h
private theorem y1(z:iW)(h:z.cr<=0):aci z:=h
private theorem y6(z:iW)(h:4096<=(z.x15-2*z.x19)):afP z:=by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem y7(z:iW)(h:z.joint<=278):ait z:=by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem z0(z:iW)(h:(z.x15-2*z.x19)=2048):ahZ z:=by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem z1(z:iW)(h:z.joint<=1):ajr z:=by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem z2(z:iW)(h:(z.x15-2*z.x19)<=3840):F70 z:=by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem z9(z:iW)(h:(z.x15-2*z.x19)=1536):anv z:=by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem w3(z:iW)(h:(z.x15-2*z.x19)=768):amo z:=by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem w8(z:iW)(h:(z.x15-2*z.x19)=1536):F81 z:=by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem y2(z:iW)(h:(z.x15-2*z.x19)=2048):F77 z:=by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem y3(z:iW)(h:(z.x15-2*z.x19)=512):arf z:=by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem y4(z:iW)(h:6400<=(z.x15-2*z.x19)):asd z:=by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem y5(z:iW)(h:(z.x15-2*z.x19)=1024):akI z:=by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem y8(z:iW)(h:2*z.joint+1370<=(z.x15-2*z.x19)):auq z:=by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem y9(z:iW)(h:z.xr<=0):atB z:=h
private theorem z3(z:iW)(h:(z.x15-2*z.x19)<=768):F88 z:=by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem z4(z:iW)(h:512*z.joint<=28735+148*(z.x15-2*z.x19)):F40 z:=by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem z5(z:iW)(h:z.joint<=596):F91 z:=by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem z6(z:iW)(h:(z.x15-2*z.x19)=3072):aqe z:=by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem z7(z:iW)(h:(z.x15-2*z.x19)=256):aAi z:=by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem z8(z:iW)(h:(z.x15-2*z.x19)=768):F88 z:=by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem w0(z:iW)(h:z.joint<=560):F92 z:=by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem w1(z:iW)(h:(z.x15-2*z.x19)=3584):aHD z:=by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem w4(z:iW)(h:2*z.joint+160<=(z.x15-2*z.x19)):aGJ z:=by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem w6(z:iW)(h:2304<=(z.x15-2*z.x19)):aFn z:=by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem w7(z:iW)(h:5120<=(z.x15-2*z.x19)):aFo z:=by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem w9(z:iW)(h:(z.x15-2*z.x19)<=512):F95 z:=by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem p0(z:iW)(h:2*z.joint+1460<=(z.x15-2*z.x19)):aNV z:=by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem p1(z:iW)(h:7936<=(z.x15-2*z.x19)):aNW z:=by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem p2(z:iW)(h:(z.x15-2*z.x19)=512):F95 z:=by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem p3(z:iW)(h:1024<=(z.x15-2*z.x19)):akI z:=by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem p4(z:iW)(h:(z.x15-2*z.x19)<=6144):F61 z:=by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem p5(z:iW)(h:z.joint<=1048):F84 z:=by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem p6(z:iW)(h:(z.x15-2*z.x19)=2560):aL2 z:=by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem p7(z:iW)(h:z.joint<=161):aRH z:=by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem p8(z:iW)(h:z.joint<=210):aRG z:=by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem p9(z:iW)(h:z.joint<=249):aRF z:=by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem j0(z:iW)(h:(z.x15-2*z.x19)=1280):aRI z:=by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem j1(z:iW)(h:z.joint<=316):aRE z:=by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem j2(z:iW)(h:z.joint<=350):F99 z:=by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem j3(z:iW)(h:(z.x15-2*z.x19)=1792):aRJ z:=by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem j4(z:iW)(h:z.joint<=698):F90 z:=by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem j5(z:iW)(h:4*z.joint+((z.x18-z.x19)/2)<=2200):F66 z:=by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*h
private theorem j6(z:iW)(h:(z.x15-2*z.x19)=3072):F72 z:=by change (-3072)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem j7(z:iW)(h:2*z.joint+((z.x18-z.x19)/2)<=(z.x15-2*z.x19)+120):aXK z:=by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*h
private theorem j8(z:iW)(h:(z.x15-2*z.x19)=4096):afP z:=by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem j9(z:iW)(h:z.joint<=128):bat z:=by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem h0(z:iW)(h:z.joint<=205):bas z:=by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem H0(z:iW)(h:2*z.joint+((z.x18-z.x19)/2)<=2048):F68 z:=by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*h
private theorem H1(z:iW)(h:((z.x18-z.x19)/2)=128):aD6 z:=by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem H2(z:iW)(h:((z.x18-z.x19)/2)<=128):aD6 z:=by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem H3(z:iW)(h:z.joint<=550):F93 z:=by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem H4(z:iW)(h:320*z.joint<=2097152+133*(z.x15-2*z.x19)):F22 z:=by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem H5(z:iW)(h:((z.x18-z.x19)/2)=256):F97 z:=by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem H6(z:iW)(h:((z.x18-z.x19)/2)<=256):F97 z:=by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem H7(z:iW)(h:z.joint<=64):anu z:=by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem H8(z:iW)(h:(z.x15-2*z.x19)=1024):F85 z:=by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem H9(z:iW)(h:(z.x15-2*z.x19)=1280):F83 z:=by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem L0(z:iW)(h:(z.x15-2*z.x19)=1792):F80 z:=by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem L1(z:iW)(h:z.joint<=172):boB z:=by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem L2(z:iW)(h:z.joint<=266):boA z:=by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem L3(z:iW)(h:2048<=(z.x15-2*z.x19)):ahZ z:=by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem L4(z:iW)(h:3072<=(z.x15-2*z.x19)):aqe z:=by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem L5(z:iW)(h:20*z.joint<=11*(z.x15-2*z.x19)):beP z:=by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem L6(z:iW)(h:z.x10=z.x11):aNX z:=by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*h
private theorem L7(z:iW)(h:z.x11<=z.x10):aNX z:=by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*h
private theorem L8(z:iW)(h:z.x11=(2*z.x8+4*z.x14)):boE z:=by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*h
private theorem J1(z:iW)(h:z.x10=z.x11):aL3 z:=by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*h
private theorem J2(z:iW)(h:z.x10<=z.x11):aL3 z:=by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*h
private theorem J3(z:iW)(h:((z.x18-z.x19)/2)=128):bu4 z:=by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*h
private theorem J4(z:iW)(h:((z.x18-z.x19)/2)=256):bu5 z:=by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*h
private theorem J5(z:iW)(h:((z.x18-z.x19)/2)=384):bu6 z:=by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*h
private theorem J6(z:iW)(h:32768<=(z.x15-2*z.x19)):a6y z:=by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem J7(z:iW)(h:(2*z.x8+4*z.x14)<=z.x10):aPC z:=by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*h
private theorem J8(z:iW)(h:z.x10=(2*z.x8+4*z.x14)):aPC z:=by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*h
private theorem S1(z:iW)(h:(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))):aPD z:=by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem S2(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))):aPD z:=by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*h
private theorem S3(z:iW)(h:((z.x18-z.x19)/2)<=512):F86 z:=by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem S4(z:iW)(h:5*z.joint<=2*(z.x15-2*z.x19)+400):F98 z:=by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem S5(z:iW)(h:8704<=(z.x15-2*z.x19)):arI z:=by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem S6(z:iW)(h:z.x10=(2*z.x8+4*z.x14)):bCi z:=by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*h
private theorem S7(z:iW)(h:(z.x15-2*z.x19)<=4608):F64 z:=by change (-4608)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem S8(z:iW)(h:((z.x18-z.x19)/2)=384):F89 z:=by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem S9(z:iW)(h:((z.x18-z.x19)/2)<=384):F89 z:=by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem D6(z:iW)(h:12032<=(z.x15-2*z.x19)):bSX z:=by change 12032+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem D7(z:iW)(h:10240<=(z.x15-2*z.x19)):beO z:=by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem D8(z:iW)(h:(z.x15-2*z.x19)<=7040):F59 z:=by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem D9(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)):a3b z:=by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*h
private theorem G0(z:iW)(h:(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))):a3b z:=by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem G1(z:iW)(h:7552*z.joint<=2097152+3771*(z.x15-2*z.x19)):F26 z:=by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem G2(z:iW)(h:((z.x18-z.x19)/2)<=1408):F73 z:=by change (-2816)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem G3(z:iW)(h:576*z.joint<=2097152+265*(z.x15-2*z.x19)):F25 z:=by change (-2097152)+(576*z.joint+((-265)*z.x15+(530*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem G4(z:iW)(h:z.x11=(2*z.x8+4*z.x14)):bJY z:=by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*h
private theorem G5(z:iW)(h:7*z.joint<=25794+(z.x15-2*z.x19)):F41 z:=by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem G6(z:iW)(h:z.joint<=532):F94 z:=by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem G7(z:iW)(h:z.joint<=834):F87 z:=by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem K0(z:iW)(h:(z.x15-2*z.x19)<=15744):F48 z:=by change (-15744)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem K1(z:iW)(h:(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))):b5p z:=by change z.x15+(4*z.x16+((-2)*z.x17))<=0;linear_combination (1:ℚ)*h
private theorem D0(z:iW)(h:1000*z.joint<=899376+246*(z.x15-2*z.x19)-276*((z.x18-z.x19)/2)):F33 z:=by change (-449688)+(500*z.joint+((-123)*z.x15+(69*z.x18+(177*z.x19))))<=0;linear_combination (1/2:ℚ)*h
private theorem D1(z:iW)(h:128*z.joint<=24576+65*(z.x15-2*z.x19)):F42 z:=by change (-24576)+(128*z.joint+((-65)*z.x15+(130*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem D2(z:iW)(h:(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))):cik z:=by change (-1)*z.x15+((-4)*z.x16+(2*z.x17))<=0;linear_combination (-1:ℚ)*h
private theorem D3(z:iW)(h:4096<=z.cash):b5l z:=by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*h
private theorem D4(z:iW)(h:32767<=(z.x15-2*z.x19)):cii z:=by change 32767+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem D5(z:iW)(h:(z.x15-2*z.x19)=256):b5j z:=by change (-256)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem G8(z:iW)(h:(z.x15-2*z.x19)<=20928):F44 z:=by change (-20928)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem G9(z:iW)(h:25088<=(z.x15-2*z.x19)):c1M z:=by change 25088+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Q0(z:iW)(h:(z.x15-2*z.x19)<=17248):F47 z:=by change (-17248)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Q1(z:iW)(h:640*z.joint<=4194304+138*(z.x15-2*z.x19)):F23 z:=by change (-2097152)+(320*z.joint+((-69)*z.x15+(138*z.x19)))<=0;linear_combination (1/2:ℚ)*h
private theorem Q2(z:iW)(h:(z.x15-2*z.x19)<=12416):F52 z:=by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Q3(z:iW)(h:14976<=(z.x15-2*z.x19)):b5n z:=by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Q4(z:iW)(h:8*z.joint<=17312+2*(z.x15-2*z.x19)):F55 z:=by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*h
private theorem Q5(z:iW)(h:(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+2048):a0l z:=by change 2048+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*h
private theorem Q6(z:iW)(h:(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+4096):ayu z:=by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*h
private theorem Q7(z:iW)(h:(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192):aRK z:=by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*h
private theorem Q8(z:iW)(h:13520<=(z.x15-2*z.x19)):b5m z:=by change 13520+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Q9(z:iW)(h:448*z.joint<=2097152+199*(z.x15-2*z.x19)):F24 z:=by change (-2097152)+(448*z.joint+((-199)*z.x15+(398*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem K3(z:iW)(h:4*((z.x18-z.x19)/2)+4096<=(z.x15-2*z.x19)):ayu z:=by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*h
private theorem K4(z:iW)(h:(z.x15-2*z.x19)<=1408):F82 z:=by change (-1408)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem K5(z:iW)(h:7104<=(z.x15-2*z.x19)):c1J z:=by change 7104+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem K6(z:iW)(h:128*z.joint<=17408+68*(z.x15-2*z.x19)):F67 z:=by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))<=0;linear_combination (1/4:ℚ)*h
private theorem K7(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)):bJZ z:=by change (-3)*z.x15+((-4)*z.x16+(2*z.x18+(z.x8+(z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem K8(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):bJZ z:=by change (-3)*z.x15+((-4)*z.x16+(2*z.x18+(z.x8+(z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem K9(z:iW)(h:1000*z.joint<=899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash):F32 z:=by change (-449688)+((-26)*z.cash+(500*z.joint+((-97)*z.x15+(17*z.x18+(177*z.x19)))))<=0;linear_combination (1/2:ℚ)*h
private theorem X0(z:iW)(h:10752<=(z.x15-2*z.x19)):dOr z:=by change 10752+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem X1(z:iW)(h:(z.x15-2*z.x19)<=12736):F51 z:=by change (-12736)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem X2(z:iW)(h:(z.x15-2*z.x19)<=14016):F50 z:=by change (-14016)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem X3(z:iW)(h:(z.x15-2*z.x19)<=15104):F49 z:=by change (-15104)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem X4(z:iW)(h:((z.x18-z.x19)/2)<=3744):F58 z:=by change (-7488)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem X5(z:iW)(h:((z.x18-z.x19)/2)<=3904):F57 z:=by change (-7808)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem X6(z:iW)(h:15808<=(z.x15-2*z.x19)):c1L z:=by change 15808+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem X7(z:iW)(h:18624<=(z.x15-2*z.x19)):ePv z:=by change 18624+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem X8(z:iW)(h:256*z.joint<=9258+132*(z.x15-2*z.x19)):F63 z:=by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*h
theorem ara(z:iW)(h:0<=1335600777190016-4178553200*z.x1-84921040*z.back-2717975113*z.x4-4976208520*z.x5+5074039447*z.x6-7665929200*z.db-1850840640*z.dt+4263474240*z.du-6793683200*z.ix-18059411353*z.j-12200000000*z.l+20840000000*z.g):F0 z:=by
 change (-1335600777190016)+(84921040*z.back+(7665929200*z.db+(1850840640*z.dt+((-4263474240)*z.du+((-20840000000)*z.g+(6793683200*z.ix+(18059411353*z.j+(12200000000*z.l+(4178553200*z.x1+(2717975113*z.x4+(4976208520*z.x5+((-5074039447)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem aPn(z:iW)(h:0<=1304065009476992-4080424400*z.x1-87101680*z.back-2577184851*z.x4-2789394400*z.x5+4978354149*z.x6-7862777960*z.db-2103794880*z.dt+4167526080*z.du-6968134400*z.ix-19906763251*z.j-12200000000*z.l+20840000000*z.g):F1 z:=by
 change (-1304065009476992)+(87101680*z.back+(7862777960*z.db+(2103794880*z.dt+((-4167526080)*z.du+((-20840000000)*z.g+(6968134400*z.ix+(19906763251*z.j+(12200000000*z.l+(4080424400*z.x1+(2577184851*z.x4+(2789394400*z.x5+((-4978354149)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem aiR(z:iW)(h:0<=1218400189236608-3807119600*z.x1-93175120*z.back-2173094689*z.x4-3814346440*z.x5+4687838271*z.x6-8411034840*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-17745870769*z.j-12200000000*z.l+20840000000*z.g):F2 z:=by
 change (-1218400189236608)+(93175120*z.back+(8411034840*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-20840000000)*z.g+(7454009600*z.ix+(17745870769*z.j+(12200000000*z.l+(3807119600*z.x1+(2173094689*z.x4+(3814346440*z.x5+((-4687838271)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem anP(z:iW)(h:0<=1126429950107264-3503538800*z.x1-99921360*z.back-1729438377*z.x4-2868127840*z.x5+4375527543*z.x6-9020027000*z.db-3590877760*z.dt+3603460160*z.du-7993708800*z.ix-17109353017*z.j-12200000000*z.l+20840000000*z.g):F3 z:=by
 change (-1126429950107264)+(99921360*z.back+(9020027000*z.db+(3590877760*z.dt+((-3603460160)*z.du+((-20840000000)*z.g+(7993708800*z.ix+(17109353017*z.j+(12200000000*z.l+(3503538800*z.x1+(1729438377*z.x4+(2868127840*z.x5+((-4375527543)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem aPo(z:iW)(h:0<=1407908966649856-4398279200*z.x1-80038240*z.back-5478925358*z.x4-5673928600*z.x5+5315231162*z.x6-7225152160*z.db-1284435840*z.dt+4478317440*z.du-6403059200*z.ix-17925546518*z.j-7600000000*z.l+20840000000*z.g):F4 z:=by
 change (-703954483324928)+(40019120*z.back+(3612576080*z.db+(642217920*z.dt+((-2239158720)*z.du+((-10420000000)*z.g+(3201529600*z.ix+(8962773259*z.j+(3800000000*z.l+(2199139600*z.x1+(2739462679*z.x4+(2836964300*z.x5+((-2657615581)*z.x6))))))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem aLU(z:iW)(h:0<=1407907670649856-4398279200*z.x1-80038240*z.back-3046649318*z.x4-5673928600*z.x5+5315231162*z.x6-7225152160*z.db-1284435840*z.dt+4478317440*z.du-6403059200*z.ix-17925441118*z.j-12200000000*z.l+20840000000*z.g):F5 z:=by
 change (-703953835324928)+(40019120*z.back+(3612576080*z.db+(642217920*z.dt+((-2239158720)*z.du+((-10420000000)*z.g+(3201529600*z.ix+(8962720559*z.j+(6100000000*z.l+(2199139600*z.x1+(1523324659*z.x4+(2836964300*z.x5+((-2657615581)*z.x6))))))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem ain(z:iW)(h:0<=1143611108699520-3561182000*z.x1-98640400*(z.back+z.lI)-1813420525*z.x4-3047282880*z.x5+4434357795*z.x6-8904392360*z.db-3442286400*z.dt+3659822400*z.du-7891232000*z.ix-17253281205*z.j-12200000000*z.l+20840000000*z.g):F6 z:=by
 change (-228722221739904)+(19728080*z.back+(19728080*z.lI+(1780878472*z.db+(688457280*z.dt+((-731964480)*z.du+((-4168000000)*z.g+(1578246400*z.ix+(3450656241*z.j+(2440000000*z.l+(712236400*z.x1+(362684105*z.x4+(609456576*z.x5+((-886871559)*z.x6)))))))))))))<=0
 linear_combination (1/5:ℚ)*h
theorem aiI(z:iW)(h:0<=1164022000809984-3629052800*z.x1-97132160*(z.back+z.lI)+1369518808*z.x4-3259896440*z.x5+4505231208*z.x6-9538319880*z.db-3267330560*z.dt+3726184960*z.du-7770572800*z.ix-17407055312*z.j-17968000000*z.l+27200000000*z.g):F7 z:=by
 change (-145502750101248)+(12141520*z.back+(12141520*z.lI+(1192289985*z.db+(408416320*z.dt+((-465773120)*z.du+((-3400000000)*z.g+(971321600*z.ix+(2175881914*z.j+(2246000000*z.l+(453631600*z.x1+((-171189851)*z.x4+(407487055*z.x5+((-563153901)*z.x6)))))))))))))<=0
 linear_combination (1/8:ℚ)*h
theorem afA(z:iW)(h:1000000*z.x1+2350477*z.x4+1175133*z.x5-1103560*z.x6-85519*z.x27<292512000000):F8 z:=by
 change (-292512000000)+(1000000*z.x1+((-85519)*z.x27+(2350477*z.x4+(1175133*z.x5+((-1103560)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem aeZ(z:iW)(h:1000000*z.x1+2308008*z.x4+1153875*z.x5-1087569*z.x6-89769*z.x27<291073285076):F9 z:=by
 change (-291073285076)+(1000000*z.x1+((-89769)*z.x27+(2308008*z.x4+(1153875*z.x5+((-1087569)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem aba(z:iW)(h:1000000*z.x1+2294668*z.x4+1147192*z.x5-1103801*z.x6-96674*z.x27<288648000000):F10 z:=by
 change (-288648000000)+(1000000*z.x1+((-96674)*z.x27+(2294668*z.x4+(1147192*z.x5+((-1103801)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem Lc(z:iW)(h:1000000*z.x1+2277384*z.x4+1138549*z.x5-1095446*z.x6-99008*z.x27<287910207163):F11 z:=by
 change (-287910207163)+(1000000*z.x1+((-99008)*z.x27+(2277384*z.x4+(1138549*z.x5+((-1095446)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem aar(z:iW)(h:1000000*z.x1+2244772*z.x4+1122289*z.x5-1101832*z.x6-109671*z.x27<285150000000):Tw z:=by
 change (-285150000000)+(1000000*z.x1+((-109671)*z.x27+(2244772*z.x4+(1122289*z.x5+((-1101832)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem amB(z:iW)(h:1000000*z.x1+2143824*z.x4+1071734*z.x5-1075335*z.x6-123822*z.x27<281605984639):F13 z:=by
 change (-281605984639)+(1000000*z.x1+((-123822)*z.x27+(2143824*z.x4+(1071734*z.x5+((-1075335)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem Nb(z:iW)(h:1000000*z.x1+2149203*z.x4+1074423*z.x5-1080019*z.x6-124132*z.x27<281506349798):aaA z:=by
 change (-281506349798)+(1000000*z.x1+((-124132)*z.x27+(2149203*z.x4+(1074423*z.x5+((-1080019)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem iu1(z:iW)(h:623107028+(-2366)*z.x4+(-2366)*z.x5+5992*z.x6+(-2694)*z.x27<0):b0z z:=by
 change (623107028+(((-2694)*z.x27)+(((-2366)*z.x4)+(((-2366)*z.x5)+(5992*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem iu2(z:iW)(h:(-2835008429227)+10000000*z.x1+21859579*z.x4+10928086*z.x5+(-10671644)*z.x6+(-1152919)*z.x27<0):b0A z:=by
 change ((-2835008429227)+((10000000*z.x1)+(((-1152919)*z.x27)+((21859579*z.x4)+((10928086*z.x5)+((-10671644)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem cto(z:iW)(h:623107028+(-2366)*z.x4+(-2366)*z.x5+5992*z.x6+(-2694)*z.x27<0\/(-2835008429227)+10000000*z.x1+21859579*z.x4+10928086*z.x5+(-10671644)*z.x6+(-1152919)*z.x27<0):b0z z\/b0A z:=Or.imp (iu1 z) (iu2 z) h
theorem iu5(z:iW)(h:668369656+(-2342)*z.x4+(-2342)*z.x5+4696*z.x6+(-2646)*z.x27<0):dAh z:=by
 change (668369656+(((-2646)*z.x27)+(((-2342)*z.x4)+(((-2342)*z.x5)+(4696*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem iu6(z:iW)(h:(-2859776467813)+10000000*z.x1+22452546*z.x4+11224681*z.x5+(-11215955)*z.x6+(-1057454)*z.x27<0):dAi z:=by
 change ((-2859776467813)+((10000000*z.x1)+(((-1057454)*z.x27)+((22452546*z.x4)+((11224681*z.x5)+((-11215955)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem dxl(z:iW)(h:668369656+(-2342)*z.x4+(-2342)*z.x5+4696*z.x6+(-2646)*z.x27<0\/(-2859776467813)+10000000*z.x1+22452546*z.x4+11224681*z.x5+(-11215955)*z.x6+(-1057454)*z.x27<0):dAh z\/dAi z:=Or.imp (iu5 z) (iu6 z) h
theorem iu3(z:iW)(h:657824990+(-2620)*z.x4+(-2620)*z.x5+6508*z.x6+(-2992)*z.x27<0):a82 z:=by
 change (657824990+(((-2992)*z.x27)+(((-2620)*z.x4)+(((-2620)*z.x5)+(6508*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem iu4(z:iW)(h:(-2824159980829)+10000000*z.x1+21552439*z.x4+10774626*z.x5+(-10555341)*z.x6+(-1199167)*z.x27<0):a83 z:=by
 change ((-2824159980829)+((10000000*z.x1)+(((-1199167)*z.x27)+((21552439*z.x4)+((10774626*z.x5)+((-10555341)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem bhE(z:iW)(h:657824990+(-2620)*z.x4+(-2620)*z.x5+6508*z.x6+(-2992)*z.x27<0\/(-2824159980829)+10000000*z.x1+21552439*z.x4+10774626*z.x5+(-10555341)*z.x6+(-1199167)*z.x27<0):a82 z\/a83 z:=Or.imp (iu3 z) (iu4 z) h
theorem abq(z:iW)(h:1000000*z.x1+2170494*z.x4+1085083*z.x5-1059403*z.x6-116374*z.x27<283268068883):ad9 z:=by
 change (-283268068883)+(1000000*z.x1+((-116374)*z.x27+(2170494*z.x4+(1085083*z.x5+((-1059403)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem aek(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):F17 z:=by
 change ((-1386568112)+(80*z.back+(80*z.lI+((-32000)*z.db+((-38720)*z.dt+((-4480)*z.du+(48000*z.g+((-33600)*z.ix+((-22079)*z.j+((-32400)*z.l+(4400*z.x1+(15453*z.x4+(5652*z.x5+(-5347)*z.x6)))))))))))))<=0
 have hn:0<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=le_max_left _ _
 linarith only[h,hn]
theorem iNU(z:iW):-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6-415800*z.db+318472*z.dt-15752*z.du+371360*z.ix-38236*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;exact le_max_left _ _
theorem iNW(z:iW):-1063244160+440*z.x1+9768*z.back-537240*z.x4-441804*z.x5-43001*z.x6-783200*z.db+693088*z.dt-10208*z.du+781440*z.ix-31944*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;exact le_max_left _ _
theorem iNX(z:iW):924501760-8840*z.x1+11752*z.back-646360*z.x4-551356*z.x5-41149*z.x6-904800*z.db+843232*z.dt-2912*z.du+904800*z.ix-18616*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;exact le_max_left _ _
theorem iNY(z:iW):4352913360-24490*z.x1+14322*z.back-787710*z.x4-700941*z.x5-34652*z.x6-1047800*z.db+1041352*z.dt+10168*z.du+1047800*z.ix+6324*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;exact le_max_left _ _
theorem iNZ(z:iW):-2113646640+5510*z.x1+8322*z.back-457710*z.x4-365541*z.x5-42437*z.x6-687800*z.db+585352*z.dt-13832*z.du+665760*z.ix-38076*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_right;exact le_max_left _ _
theorem iN0(z:iW):2855718160-17690*z.x1+13282*z.back-730510*z.x4-639421*z.x5-37809*z.x6-991800*z.db+960712*z.dt+4408*z.du+991800*z.ix-4756*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_right;exact le_max_right _ _
theorem iNV(z:iW):-2786557440+8960*z.x1+6912*z.back-380160*z.x4-294336*z.x5-40199*z.x6-588800*z.db+481792*z.dt-15872*z.du+552960*z.ix-40896*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;exact le_max_right _ _
theorem af5(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):af1 z:=by
 change ((-349711233040)+(24642*z.back+(20000*z.lI+((-8415800)*z.db+((-9361528)*z.dt+((-1135752)*z.du+(12000000*z.g+((-8028640)*z.ix+((-5557986)*z.j+((-8100000)*z.l+(1111110*z.x1+(3607940*z.x4+(1226099*z.x5+(-1369501)*z.x6)))))))))))))<=0
 linarith only[h,iNU z]
theorem imf(z:iW):-30692914130+99039*z.x1+6592*z.back+30210*z.x4-89872*z.x5-141128*z.x6-132159*z.db-422369*z.dt-105632*z.du-264000*z.ix+162930*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_left;linarith only[le_max_left (0:ℚ) (z.x5-z.j),le_max_left (0:ℚ) z.x6]
theorem bhF(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):euG z:=by
 change ((-377334942130)+(26592*z.back+(20000*z.lI+((-8132159)*z.db+((-10102369)*z.dt+((-1225632)*z.du+(12000000*z.g+((-8664000)*z.ix+((-5356820)*z.j+((-8100000)*z.l+(1199039*z.x1+(3893460*z.x4+(1323128*z.x5+(-1477878)*z.x6)))))))))))))<=0
 linarith only[h,imf z]
theorem imi(z:iW):-60713712813+189578*z.x1+14884*z.back+34417*z.x4-274880*z.x5-280145*z.x6-230313*z.db-851538*z.dt-204463*z.du-528000*z.ix+406046*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;linarith only[le_max_left (0:ℚ) (z.x5-z.j),le_max_left (0:ℚ) z.x6]
theorem aHe(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):bGK z:=by
 change ((-407355740813)+(34884*z.back+(20000*z.lI+((-8230313)*z.db+((-10531538)*z.dt+((-1324463)*z.du+(12000000*z.g+((-8928000)*z.ix+((-5113704)*z.j+((-8100000)*z.l+(1289578*z.x1+(3897667*z.x4+(1138120*z.x5+(-1616895)*z.x6)))))))))))))<=0
 linarith only[h,imi z]
theorem imj(z:iW):-71428786000+219951*z.x1+18409*z.back+28149*z.x4-370689*z.x5-330064*z.x6-255807*z.db-1009639*z.dt-238362*z.du-666775*z.ix+518500*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;linarith only[le_max_left (0:ℚ) (z.x5-z.j),le_max_left (0:ℚ) z.x6]
theorem aHf(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):bGL z:=by
 change ((-418070814000)+(38409*z.back+(20000*z.lI+((-8255807)*z.db+((-10689639)*z.dt+((-1358362)*z.du+(12000000*z.g+((-9066775)*z.ix+((-5001250)*z.j+((-8100000)*z.l+(1319951*z.x1+(3891399*z.x4+(1042311*z.x5+(-1666814)*z.x6)))))))))))))<=0
 linarith only[h,imj z]
theorem iml(z:iW):-84646032471+255684*z.x1+23263*z.back+13481*z.x4-515447*z.x5-391907*z.x6-278740*z.db-1209053*z.dt-278948*z.du-867479*z.ix+680137*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;linarith only[le_max_left (0:ℚ) (z.x5-z.j),le_max_left (0:ℚ) z.x6]
theorem avc(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):cSB z:=by
 change ((-431288060471)+(43263*z.back+(20000*z.lI+((-8278740)*z.db+((-10889053)*z.dt+((-1398948)*z.du+(12000000*z.g+((-9267479)*z.ix+((-4839613)*z.j+((-8100000)*z.l+(1355684*z.x1+(3876731*z.x4+(897553*z.x5+(-1728657)*z.x6)))))))))))))<=0
 linarith only[h,iml z]
theorem imh(z:iW):-52602546016+165851*z.x1+12429*z.back+36223*z.x4-213620*z.x5-242471*z.x6-207405*z.db-733720*z.dt-178281*z.du-456000*z.ix+330636*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_left;linarith only[le_max_left (0:ℚ) (z.x5-z.j),le_max_left (0:ℚ) z.x6]
theorem aMZ(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):bsV z:=by
 change ((-399244574016)+(32429*z.back+(20000*z.lI+((-8207405)*z.db+((-10413720)*z.dt+((-1298281)*z.du+(12000000*z.g+((-8856000)*z.ix+((-5189114)*z.j+((-8100000)*z.l+(1265851*z.x1+(3899473*z.x4+(1199380*z.x5+(-1579221)*z.x6)))))))))))))<=0
 linarith only[h,imh z]
theorem imk(z:iW):-79384042050+241706*z.x1+21258*z.back+20311*z.x4-454018*z.x5-367248*z.x6-270827*z.db-1129035*z.dt-262966*z.du-783720*z.ix+612511*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;linarith only[le_max_left (0:ℚ) (z.x5-z.j),le_max_left (0:ℚ) z.x6]
theorem aM0(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):cc6 z:=by
 change ((-426026070050)+(41258*z.back+(20000*z.lI+((-8270827)*z.db+((-10809035)*z.dt+((-1382966)*z.du+(12000000*z.g+((-9183720)*z.ix+((-4907239)*z.j+((-8100000)*z.l+(1341706*z.x1+(3883561*z.x4+(958982*z.x5+(-1703998)*z.x6)))))))))))))<=0
 linarith only[h,imk z]
theorem img(z:iW):-44432000478+141373*z.x1+10125*z.back+35731*z.x4-160765*z.x5-204611*z.x6-181493*z.db-616502*z.dt-151499*z.du-384000*z.ix+262310*z.j<=ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;linarith only[le_max_left (0:ℚ) (z.x5-z.j),le_max_left (0:ℚ) z.x6]
theorem a2a(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):cu7 z:=by
 change ((-391074028478)+(30125*z.back+(20000*z.lI+((-8181493)*z.db+((-10296502)*z.dt+((-1271499)*z.du+(12000000*z.g+((-8784000)*z.ix+((-5257440)*z.j+((-8100000)*z.l+(1241373*z.x1+(3898981*z.x4+(1252235*z.x5+(-1541361)*z.x6)))))))))))))<=0
 linarith only[h,img z]
theorem az5(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):bmM z:=by
 change ((-348755674640)+(28322*z.back+(20000*z.lI+((-8687800)*z.db+((-9094648)*z.dt+((-1133832)*z.du+(12000000*z.g+((-7734240)*z.ix+((-5557826)*z.j+((-8100000)*z.l+(1105510*z.x1+(3405540*z.x4+(1047459*z.x5+(-1379187)*z.x6)))))))))))))<=0
 linarith only[h,iNZ z]
theorem aSR(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):cu6 z:=by
 change ((-343786309840)+(33282*z.back+(20000*z.lI+((-8991800)*z.db+((-8719288)*z.dt+((-1115592)*z.du+(12000000*z.g+((-7408200)*z.ix+((-5524506)*z.j+((-8100000)*z.l+(1082310*z.x1+(3132740*z.x4+(773579*z.x5+(-1374559)*z.x6)))))))))))))<=0
 linarith only[h,iN0 z]
theorem am8(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):apG z:=by
 change ((-347705272160)+(29768*z.back+(20000*z.lI+((-8783200)*z.db+((-8986912)*z.dt+((-1130208)*z.du+(12000000*z.g+((-7618560)*z.ix+((-5551694)*z.j+((-8100000)*z.l+(1100440*z.x1+(3326010*z.x4+(971196*z.x5+(-1379751)*z.x6)))))))))))))<=0
 linarith only[h,iNW z]
theorem auL(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):aGd z:=by
 change ((-345717526240)+(31752*z.back+(20000*z.lI+((-8904800)*z.db+((-8836768)*z.dt+((-1122912)*z.du+(12000000*z.g+((-7495200)*z.ix+((-5538366)*z.j+((-8100000)*z.l+(1091160*z.x1+(3216890*z.x4+(861644*z.x5+(-1377899)*z.x6)))))))))))))<=0
 linarith only[h,iNX z]
theorem az4(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):bdl z:=by
 change ((-342289114640)+(34322*z.back+(20000*z.lI+((-9047800)*z.db+((-8638648)*z.dt+((-1109832)*z.du+(12000000*z.g+((-7352200)*z.ix+((-5513426)*z.j+((-8100000)*z.l+(1075510*z.x1+(3075540*z.x4+(712059*z.x5+(-1371402)*z.x6)))))))))))))<=0
 linarith only[h,iNY z]
theorem anK(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.acx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):aoo z:=by
 change ((-349428585440)+(26912*z.back+(20000*z.lI+((-8588800)*z.db+((-9198208)*z.dt+((-1135872)*z.du+(12000000*z.g+((-7847040)*z.ix+((-5560646)*z.j+((-8100000)*z.l+(1108960*z.x1+(3483090*z.x4+(1118664*z.x5+(-1376949)*z.x6)))))))))))))<=0
 linarith only[h,iNV z]
theorem ap8(z:iW)(h:0<=1218393266844288-3807119600*z.x1+73710311*z.x4-3814347280*z.x5+4687838871*z.x6-8851636600*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-93175120*z.back-17745886689*z.j-16200000000*z.l+24000000000*z.g-104094928*z.lI):apV z:=by
 change ((-1218393266844288)+(93175120*z.back+(104094928*z.lI+(8851636600*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-24000000000)*z.g+(7454009600*z.ix+(17745886689*z.j+(16200000000*z.l+(3807119600*z.x1+((-73710311)*z.x4+(3814347280*z.x5+(-4687838871)*z.x6)))))))))))))<=0
 linarith only[h]
theorem aGa(z:iW)(h:0<=1304048806696832-4080424400*z.x1+2563082469*z.x4-4675690320*z.x5+4978354989*z.x6-8698989720*z.db-2103794880*z.dt+4167526080*z.du-6968134400*z.ix-87101680*z.back-18020494251*z.j-20736000000*z.l+30720000000*z.g-107738992*z.lI):aE7 z:=by
 change ((-1304048806696832)+(87101680*z.back+(107738992*z.lI+(8698989720*z.db+(2103794880*z.dt+((-4167526080)*z.du+((-30720000000)*z.g+(6968134400*z.ix+(18020494251*z.j+(20736000000*z.l+(4080424400*z.x1+((-2563082469)*z.x4+(4675690320*z.x5+(-4978354989)*z.x6)))))))))))))<=0
 linarith only[h]
theorem cuB(z:iW)(h:0<=1218386156110208-3807119600*z.x1+3045495511*z.x4-3814348240*z.x5+4687839791*z.x6-9310778800*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-93175120*z.back-17745903529*z.j-20952000000*z.l+31040000000*z.g-104094928*z.lI):cfo z:=by
 change ((-1218386156110208)+(93175120*z.back+(104094928*z.lI+(9310778800*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-31040000000)*z.g+(7454009600*z.ix+(17745903529*z.j+(20952000000*z.l+(3807119600*z.x1+((-3045495511)*z.x4+(3814348240*z.x5+(-4687839791)*z.x6)))))))))))))<=0
 linarith only[h]
theorem az7(z:iW)(h:0<=1253317887820544-3919464800*z.x1-82901202*z.x4-4187967640*z.x5+4826499478*z.x6-8614463200*z.db-2518712960*z.dt+4010143360*z.du-7254284800*z.ix-90678560*z.back-17857749802*z.j-16200000000*z.l+24000000000*z.g-105592864*z.lI):azn z:=by
 change ((-626658943910272)+(45339280*z.back+(52796432*z.lI+(4307231600*z.db+(1259356480*z.dt+((-2005071680)*z.du+((-12000000000)*z.g+(3627142400*z.ix+(8928874901*z.j+(8100000000*z.l+(1959732400*z.x1+(41450601*z.x4+(2093983820*z.x5+(-2413249739)*z.x6)))))))))))))<=0
 linarith only[h]
theorem adB(z:iW)(h:1000*z.x1+1266*(2*z.x4+z.x5)<=319953000+1186*z.x6):F18 z:=by
 change (-159976500)+(500*z.x1+(1266*z.x4+(633*z.x5+((-593)*z.x6))))<=0
 linear_combination (1/2:ℚ)*h
theorem Sx(z:iW)(h:1000*z.x1+1278*(2*z.x4+z.x5)<=319555000+1210*z.x6):F19 z:=by
 change (-159777500)+(500*z.x1+(1278*z.x4+(639*z.x5+((-605)*z.x6))))<=0
 linear_combination (1/2:ℚ)*h
theorem ajC(z:iW)(h:1000*z.x1+1275*(2*z.x4+z.x5)<=319678000+1200*z.x6):F20 z:=by
 change (-12787120)+(40*z.x1+(102*z.x4+(51*z.x5+((-48)*z.x6))))<=0
 linear_combination (1/25:ℚ)*h
theorem dGK(z:iW)(h:4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)<=4380000+8*z.x6):F21 z:=by
 change (-2190000)+(6*z.x1+(4*z.x14+(3*z.x15+((-6)*z.x19+((-2)*z.x27+(10*z.x4+(10*z.x5+((-4)*z.x6+(2*z.x8)))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem btx(z:iW)(h:4*z.x1+5*(z.x4+z.x5)<=1048577+z.x27):F27 z:=by
 change (-1048577)+(4*z.x1+((-1)*z.x27+(5*z.x4+(5*z.x5))))<=0
 linear_combination (1:ℚ)*h
theorem awn(z:iW)(h:128*z.joint<=524288+((z.x18-z.x19)/2)):F28 z:=by
 change (-1048576)+(256*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem aAd(z:iW)(h:256*z.joint<=524288+((z.x18-z.x19)/2)):F29 z:=by
 change (-1048576)+(512*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem amC(z:iW)(h:512*z.joint<=524288+((z.x18-z.x19)/2)):F30 z:=by
 change (-1048576)+(1024*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem aA1(z:iW)(h:2048*z.joint<=524288+((z.x18-z.x19)/2)):F31 z:=by
 change (-1048576)+(4096*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem ahs(z:iW)(h:z.x27<193329):F34 z:=by
 change (-193329)+(z.x27)<0
 linear_combination (1:ℚ)*h
theorem aAe(z:iW)(h:2*z.x14+3*(z.x15-2*z.x19)+2*z.x4+2*z.x5<=150000):F35 z:=by
 change (-150000)+(2*z.x14+(3*z.x15+((-6)*z.x19+(2*z.x4+(2*z.x5)))))<=0
 linear_combination (1:ℚ)*h
theorem aAf(z:iW)(h:z.x4+z.x5+z.x6<=24100):F43 z:=by
 change (-24100)+(z.x4+(z.x5+(z.x6)))<=0
 linear_combination (1:ℚ)*h
theorem bHF(z:iW)(h:z.x6<=23813):F46 z:=by
 change (-23813)+(z.x6)<=0
 linear_combination (1:ℚ)*h
theorem aE6(z:iW)(h:3*z.joint<=4550+(z.x15-2*z.x19)):F65 z:=by
 change (-4550)+(3*z.joint+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem urv(z:iW)(h:2*z.x13+1<=z.x8+z.x9):aup z:=by
 change 1+(2*z.x13+((-1)*z.x8+((-1)*z.x9)))<=0
 linear_combination (1:ℚ)*h
theorem TZ(z:iW)(h:2*z.x17+z.x15+1<=z.x8+z.x9):agY z:=by
 change 1+(z.x15+(2*z.x17+((-1)*z.x8+((-1)*z.x9))))<=0
 linear_combination (1:ℚ)*h
theorem bNh(z:iW)(h:z.x9+2*z.ix+z.sl+2<=z.x1):cif z:=by
 change 2+(2*z.ix+(z.sl+((-1)*z.x1+(z.x9))))<=0
 linear_combination (1:ℚ)*h
theorem ue8(z:iW)(h:z.x9+2*z.ix+2<=z.x1):ajE z:=by
 change 2+(2*z.ix+((-1)*z.x1+(z.x9)))<=0
 linear_combination (1:ℚ)*h
theorem TC(z:iW)(h:z.x9+2<=z.x1):adM z:=by
 change 2+((-1)*z.x1+(z.x9))<=0
 linear_combination (1:ℚ)*h
theorem atm(z:iW)(h:2*z.x13+z.x12+5*z.ix+3<=2*z.x1):avp z:=by
 change 3+(5*z.ix+((-2)*z.x1+(z.x12+(2*z.x13))))<=0
 linear_combination (1:ℚ)*h
theorem uz4(z:iW)(h:2*z.x13+7*z.ix+3<=2*z.x1):anQ z:=by
 change 3+(7*z.ix+((-2)*z.x1+(2*z.x13)))<=0
 linear_combination (1:ℚ)*h
theorem Vj(z:iW)(h:2*z.x13+z.x12+3<=2*z.x1):VX z:=by
 change 3+((-2)*z.x1+(z.x12+(2*z.x13)))<=0
 linear_combination (1:ℚ)*h
theorem ud8(z:iW)(h:z.x10+z.x12+3*z.ix+5<=2*z.x1):asb z:=by
 change 5+(3*z.ix+((-2)*z.x1+(z.x10+(z.x12))))<=0
 linear_combination (1:ℚ)*h
theorem uen(z:iW)(h:z.x10+5*z.ix+5<=2*z.x1):amb z:=by
 change 5+(5*z.ix+((-2)*z.x1+(z.x10)))<=0
 linear_combination (1:ℚ)*h
theorem ueo(z:iW)(h:z.x10+z.x12+5<=2*z.x1):alB z:=by
 change 5+((-2)*z.x1+(z.x10+(z.x12)))<=0
 linear_combination (1:ℚ)*h
theorem uwd(z:iW)(h:9+2*z.x11+z.x17+z.x18<=3*z.x1+z.x12+2*z.x13):asc z:=by
 change 9+((-3)*z.x1+(2*z.x11+((-1)*z.x12+((-2)*z.x13+(z.x17+(z.x18))))))<=0
 linear_combination (1:ℚ)*h
theorem Sm(z:iW)(h:z.x8+(z.x15-2*z.x19)+4*(z.x10+z.x14-(524288+(z.x18-z.x19)/2))+2097176<=9*z.x1):RI z:=by
 change 24+((-9)*z.x1+(4*z.x10+(4*z.x14+(z.x15+((-2)*z.x18+(z.x8))))))<=0
 linear_combination (1:ℚ)*h
theorem up9(z:iW)(h:2*z.cr+32<=(z.x15-2*z.x19)):beN z:=by
 change 32+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uuD(z:iW)(h:4*((z.x18-z.x19)/2)+32<=(z.x15-2*z.x19)):bCf z:=by
 change 32+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem ueE(z:iW)(h:52+8*z.x11+16*z.x17+28*z.ix<=17*z.x1+7*z.x8+4*z.x12+16*z.x16):ak1 z:=by
 change 52+(28*z.ix+((-17)*z.x1+(8*z.x11+((-4)*z.x12+((-16)*z.x16+(16*z.x17+((-7)*z.x8)))))))<=0
 linear_combination (1:ℚ)*h
theorem VJ(z:iW)(h:52+8*z.x11+16*z.x17<=17*z.x1+7*z.x8+4*z.x12+16*z.x16):aaQ z:=by
 change 52+((-17)*z.x1+(8*z.x11+((-4)*z.x12+((-16)*z.x16+(16*z.x17+((-7)*z.x8))))))<=0
 linear_combination (1:ℚ)*h
theorem hEQ(z:iW)(h:z.JB+64<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):c1D z:=by
 change 64+(z.JB+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem umC(z:iW)(h:2*z.cr+64<=(z.x15-2*z.x19)):aI0 z:=by
 change 64+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uon(z:iW)(h:4*((z.x18-z.x19)/2)+64<=(z.x15-2*z.x19)):aC3 z:=by
 change 64+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem uk5(z:iW)(h:70+16*z.x11+9*z.x17+3*z.x18+25*z.ix<=22*z.x1+3*z.x8+15*z.x12+13*z.x13+6*z.x16):auS z:=by
 change 70+(25*z.ix+((-22)*z.x1+(16*z.x11+((-15)*z.x12+((-13)*z.x13+((-6)*z.x16+(9*z.x17+(3*z.x18+((-3)*z.x8)))))))))<=0
 linear_combination (1:ℚ)*h
theorem uoP(z:iW)(h:70+16*z.x11+9*z.x17+3*z.x18<=22*z.x1+3*z.x8+15*z.x12+13*z.x13+6*z.x16):ak2 z:=by
 change 70+((-22)*z.x1+(16*z.x11+((-15)*z.x12+((-13)*z.x13+((-6)*z.x16+(9*z.x17+(3*z.x18+((-3)*z.x8))))))))<=0
 linear_combination (1:ℚ)*h
theorem uiz(z:iW)(h:108+2*z.x8+8*z.x10+14*z.x11+4*z.x14+7*z.x17+7*z.x18<=39*z.x1+14*z.x13):aqd z:=by
 change 108+((-39)*z.x1+(8*z.x10+(14*z.x11+((-14)*z.x13+(4*z.x14+(7*z.x17+(7*z.x18+(2*z.x8))))))))<=0
 linear_combination (1:ℚ)*h
theorem lh6(z:iW)(h:z.JB+2*64<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):ePj z:=by
 change 128+(z.JB+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem hER(z:iW)(h:128<=z.cash):ePk z:=by
 change 128+((-1)*z.cash)<=0
 linear_combination (1:ℚ)*h
theorem ume(z:iW)(h:2*z.cr+128<=(z.x15-2*z.x19)):boC z:=by
 change 128+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uph(z:iW)(h:4*((z.x18-z.x19)/2)+128<=(z.x15-2*z.x19)):aFm z:=by
 change 128+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem urw(z:iW)(h:2*z.mix+160<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):jXw z:=by
 rw[max_eq_right e] at h
 change 160+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem edB(z:iW)(h:2*z.mix+160<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):jXx z:=by
 change 160+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem urx(z:iW)(h:2*z.mix+160<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):jXy z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 160+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem upJ(z:iW)(h:4*z.xr+192<=3*(z.x15-2*z.x19)):ayt z:=by
 change 192+((-3)*z.x15+(6*z.x19+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem hES(z:iW)(h:256<=z.cash):c1E z:=by
 change 256+((-1)*z.cash)<=0
 linear_combination (1:ℚ)*h
theorem umS(z:iW)(h:2*z.cr+256<=(z.x15-2*z.x19)):aNU z:=by
 change 256+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uoQ(z:iW)(h:4*((z.x18-z.x19)/2)+256<=(z.x15-2*z.x19)):aC4 z:=by
 change 256+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem u3q(z:iW)(h:2*z.mix+320<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):c1F z:=by
 rw[max_eq_right e] at h
 change 320+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem edC(z:iW)(h:2*z.mix+320<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):gAw z:=by
 change 320+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem u6H(z:iW)(h:2*z.mix+320<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):dOo z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 320+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem edD(z:iW)(h:4*z.sr+1536<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):ePl z:=by
 change 384+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem usm(z:iW)(h:4*z.xr+384<=3*(z.x15-2*z.x19)):aKf z:=by
 change 384+((-3)*z.x15+(6*z.x19+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem um2(z:iW)(h:2*z.cr+512<=(z.x15-2*z.x19)):bJX z:=by
 change 512+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem upi(z:iW)(h:4*((z.x18-z.x19)/2)+512<=(z.x15-2*z.x19)):aI1 z:=by
 change 512+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem uxe(z:iW)(h:2*z.mix+640<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):gAx z:=by
 rw[max_eq_right e] at h
 change 640+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem edE(z:iW)(h:2*z.mix+640<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):jXz z:=by
 change 640+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uxf(z:iW)(h:2*z.mix+640<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):gAy z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 640+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujJ(z:iW)(h:4*z.sr+672<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):jXA z:=by
 rw[max_eq_right e] at h
 change 672+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujK(z:iW)(h:4*z.sr+672<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):gAz z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 672+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem edF(z:iW)(h:4*z.sr+3072<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):jXB z:=by
 change 768+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem um3(z:iW)(h:2*z.cr+1024<=(z.x15-2*z.x19)):cB8 z:=by
 change 1024+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem un3(z:iW)(h:4*((z.x18-z.x19)/2)+1024<=(z.x15-2*z.x19)):a6x z:=by
 change 1024+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem u1g(z:iW)(h:2*z.mix+1280<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):ePm z:=by
 rw[max_eq_right e] at h
 change 1280+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem edG(z:iW)(h:2*z.mix+1280<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):ePn z:=by
 change 1280+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uz5(z:iW)(h:2*z.mix+1280<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):dOp z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 1280+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uim(z:iW)(h:4*z.sr+1344<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):b5k z:=by
 rw[max_eq_right e] at h
 change 1344+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem uin(z:iW)(h:4*z.sr+1344<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):cig z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 1344+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem edH(z:iW)(h:4*z.sr+6144<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):bSW z:=by
 change 1536+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem um4(z:iW)(h:2*z.cr+2048<=(z.x15-2*z.x19)):gAA z:=by
 change 2048+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem unM(z:iW)(h:4*((z.x18-z.x19)/2)+2048<=(z.x15-2*z.x19)):a0l z:=by
 change 2048+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem edI(z:iW)(h:2*z.mix+2560<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):gAB z:=by
 rw[max_eq_right e] at h
 change 2560+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem edJ(z:iW)(h:2*z.mix+2560<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):dOq z:=by
 change 2560+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem edK(z:iW)(h:2*z.mix+2560<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):gAC z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2560+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ui2(z:iW)(h:4*z.sr+2688<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):gAD z:=by
 rw[max_eq_right e] at h
 change 2688+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ui3(z:iW)(h:4*z.sr+2688<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):gAE z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2688+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem edL(z:iW)(h:4*z.sr+12288<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):jXD z:=by
 change 3072+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem um5(z:iW)(h:2*z.cr+4096<=(z.x15-2*z.x19)):ePp z:=by
 change 4096+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem unN(z:iW)(h:4*((z.x18-z.x19)/2)+4096<=(z.x15-2*z.x19)):ayu z:=by
 change 4096+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem fm8(z:iW)(h:2*z.mix+5120<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):gAF z:=by
 rw[max_eq_right e] at h
 change 5120+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem cM0(z:iW)(h:2*z.mix+5120<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):gAG z:=by
 change 5120+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem fm9(z:iW)(h:2*z.mix+5120<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):jXE z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5120+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ui4(z:iW)(h:4*z.sr+5376<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):c1H z:=by
 rw[max_eq_right e] at h
 change 5376+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ui5(z:iW)(h:4*z.sr+5376<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):c1I z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5376+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem edM(z:iW)(h:4*z.sr+24576<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):gAH z:=by
 change 6144+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem fna(z:iW)(h:2*z.mix+10240<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):jXF z:=by
 rw[max_eq_right e] at h
 change 10240+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem edN(z:iW)(h:2*z.mix+10240<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):gAI z:=by
 change 10240+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ec6(z:iW)(h:2*z.mix+10240<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):jXG z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 10240+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujL(z:iW)(h:4*z.sr+10752<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):gAJ z:=by
 rw[max_eq_right e] at h
 change 10752+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujM(z:iW)(h:4*z.sr+10752<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):jXH z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 10752+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ec7(z:iW)(h:4*z.sr+49152<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):jXI z:=by
 change 12288+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem ugb(z:iW)(h:15000<z.x4):jXJ z:=by
 change 15000+((-1)*z.x4)<0
 linear_combination (1:ℚ)*h
theorem ugS(z:iW)(h:20272<z.x4+z.x5):gAM z:=by
 change 20272+((-1)*z.x4+((-1)*z.x5))<0
 linear_combination (1:ℚ)*h
theorem uf9(z:iW)(h:23813<z.x6):cih z:=by
 change 23813+((-1)*z.x6)<0
 linear_combination (1:ℚ)*h
theorem fnb(z:iW)(h:2*z.mix+20480<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):gAN z:=by
 rw[max_eq_right e] at h
 change 20480+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ec8(z:iW)(h:2*z.mix+20480<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):jXK z:=by
 change 20480+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem eix(z:iW)(h:2*z.mix+20480<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):ePw z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 20480+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujN(z:iW)(h:4*z.sr+21504<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):ePx z:=by
 rw[max_eq_right e] at h
 change 21504+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujO(z:iW)(h:4*z.sr+21504<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):jXL z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 21504+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ugA(z:iW)(h:24100<z.x4+z.x5+z.x6):jXM z:=by
 change 24100+((-1)*z.x4+((-1)*z.x5+((-1)*z.x6)))<0
 linear_combination (1:ℚ)*h
theorem ec9(z:iW)(h:4*z.sr+98304<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):jXN z:=by
 change 24576+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem ugJ(z:iW)(h:3*z.x27+32500<=2*z.x1+4*(z.x4+z.x5)):jXO z:=by
 change 32500+((-2)*z.x1+(3*z.x27+((-4)*z.x4+((-4)*z.x5))))<=0
 linear_combination (1:ℚ)*h
theorem ujP(z:iW)(h:4*z.sr+43008<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):jXP z:=by
 rw[max_eq_right e] at h
 change 43008+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujQ(z:iW)(h:4*z.sr+43008<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):jXQ z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 43008+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujR(z:iW)(h:4*z.sr+86016<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):gAO z:=by
 rw[max_eq_right e] at h
 change 86016+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujS(z:iW)(h:4*z.sr+86016<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):gAP z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 86016+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ugK(z:iW)(h:108829+z.x27<z.x1+(z.x4+z.x5)):jXR z:=by
 change 108829+((-1)*z.x1+(z.x27+((-1)*z.x4+((-1)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem ugB(z:iW)(h:150000<2*z.x14+3*(z.x15-2*z.x19)+2*z.x4+2*z.x5):jXS z:=by
 change 150000+((-2)*z.x14+((-3)*z.x15+(6*z.x19+((-2)*z.x4+((-2)*z.x5)))))<0
 linear_combination (1:ℚ)*h
theorem ugC(z:iW)(h:348200<z.x1+3*(z.x4+z.x5)):c1N z:=by
 change 348200+((-1)*z.x1+((-3)*z.x4+((-3)*z.x5)))<0
 linear_combination (1:ℚ)*h
theorem fnc(z:iW)(h:4*z.x6-2*z.x5-3*z.x4<=z.x10+z.x14-(524288+(z.x18-z.x19)/2)):jXT z:=by
 change 1048576+((-2)*z.x10+((-2)*z.x14+(z.x18+((-1)*z.x19+((-6)*z.x4+((-4)*z.x5+(8*z.x6)))))))<=0
 linear_combination (2:ℚ)*h
theorem u1h(z:iW)(h:524288+(z.x18-z.x19)/2+2*(z.x15-2*z.x19)<=z.x10/2+(z.x17+z.x15-z.x19)+z.x14+2*z.x6+2*(z.x4+z.x5)):cij z:=by
 change 1048576+((-1)*z.x10+((-2)*z.x14+(2*z.x15+((-2)*z.x17+(z.x18+((-7)*z.x19+((-4)*z.x4+((-4)*z.x5+((-4)*z.x6)))))))))<=0
 linear_combination (2:ℚ)*h
theorem ugL(z:iW)(h:1048577+z.x27<4*z.x1+5*(z.x4+z.x5)):jXU z:=by
 change 1048577+((-4)*z.x1+(z.x27+((-5)*z.x4+((-5)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem ugD(z:iW)(h:1640000<150*z.db+230*z.dt+90*z.x4+183*z.ix):gAQ z:=by
 change 1640000+((-150)*z.db+((-230)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem ugE(z:iW)(h:4380000+8*z.x6<4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)):jXV z:=by
 change 2190000+((-6)*z.x1+((-4)*z.x14+((-3)*z.x15+(6*z.x19+(2*z.x27+((-10)*z.x4+((-10)*z.x5+(4*z.x6+((-2)*z.x8)))))))))<0
 linear_combination (1/2:ℚ)*h
theorem umf(z:iW)(h:3145727+6*z.x6<8*(z.x1+z.x4+z.x5)+6*(z.x8-z.x27)+6*(z.x4+z.x5)+6*z.x14+8*(z.x15-2*z.x19)):c1O z:=by
 change 3145727+((-8)*z.x1+((-6)*z.x14+((-8)*z.x15+(16*z.x19+(6*z.x27+((-14)*z.x4+((-14)*z.x5+(6*z.x6+((-6)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem atom6818268(z:iW)(h:3145727+6*z.x6<8*(z.x1+z.x4+z.x5)+6*(z.x8-z.x27)+6*(z.x4+z.x5)+6*z.x14+6*(z.x15-2*z.x19)):F6818268 z:=by
 change 3145727+((-8)*z.x1+((-6)*z.x14+((-6)*z.x15+(12*z.x19+(6*z.x27+((-14)*z.x4+((-14)*z.x5+(6*z.x6+((-6)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem ugj(z:iW)(h:4194303+8*z.x6<4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)):jXW z:=by
 change 4194303+((-12)*z.x1+((-8)*z.x14+((-6)*z.x15+(12*z.x19+(4*z.x27+((-20)*z.x4+((-20)*z.x5+(8*z.x6+((-4)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem ulD(z:iW)(h:4*z.x6+z.x23<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):aD7 z:=by
 change 5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+(2*z.x23+((-20)*z.x4+((-20)*z.x5+(8*z.x6))))))))))<=0
 linear_combination (2:ℚ)*h
theorem amy(z:iW)(h:6*z.x6+z.x23<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):anb z:=by
 change (5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+(2*z.x23+((-20)*z.x4+((-20)*z.x5+12*z.x6))))))))))<=0
 linarith only[h]
theorem amY(z:iW)(hx:0<=z.x6)(h:6*z.x6+z.x23<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):aD7 z:=by
 exact ulD z (by linarith only[hx,h])
theorem uhR(z:iW)(h:4*z.x6+z.x6<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):bCg z:=by
 change 5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+((-20)*z.x4+((-20)*z.x5+(10*z.x6)))))))))<=0
 linear_combination (2:ℚ)*h
theorem amz(z:iW)(h:6*z.x6+(z.x6+z.x23-(z.x15-2*z.x19))<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):anc z:=by
 change (5242880+((-4)*z.x10+((-2)*z.x14+((-10)*z.x15+((-8)*z.x17+(z.x18+(11*z.x19+(2*z.x23+((-20)*z.x4+((-20)*z.x5+14*z.x6))))))))))<=0
 linarith only[h]
theorem azd(z:iW)(h:6*z.x6+z.x6<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):aym z:=by
 change (5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+((-20)*z.x4+((-20)*z.x5+14*z.x6)))))))))<=0
 linarith only[h]
theorem ajp(z:iW)(hx:0<=z.x6)(h:6*z.x6+z.x6<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):bCg z:=by
 exact uhR z (by linarith only[hx,h])
theorem eiy(z:iW)(h:40*524288-40*z.x14+28*((524288+(z.x18-z.x19)/2)-524288)-12*z.x10-50*(z.x17+z.x15-z.x19)+15*(z.x15-2*z.x19)-72*(z.x4+z.x5)+120*z.x6<=0):gAR z:=by
 change 20971520+((-12)*z.x10+((-40)*z.x14+((-35)*z.x15+((-50)*z.x17+(14*z.x18+(6*z.x19+((-72)*z.x4+((-72)*z.x5+(120*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem hET(z:iW)(h:44*(524288-z.x14)+16*z.x18-22*z.x19<=12*z.x10+60*z.x17+27*z.x15+4*(-13*z.x6+28*z.x5+30*z.x4)):dOs z:=by
 change 23068672+((-12)*z.x10+((-44)*z.x14+((-27)*z.x15+((-60)*z.x17+(16*z.x18+((-22)*z.x19+((-120)*z.x4+((-112)*z.x5+(52*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem u3r(z:iW)(h:80*524288-80*z.x14+60*((524288+(z.x18-z.x19)/2)-524288)-40*z.x10-60*(z.x17+z.x15-z.x19)+15*(z.x15-2*z.x19)-200*(z.x4+z.x5)+176*z.x6+16*z.x5<=0):a0m z:=by
 change 41943040+((-40)*z.x10+((-80)*z.x14+((-45)*z.x15+((-60)*z.x17+(30*z.x18+((-200)*z.x4+((-184)*z.x5+(176*z.x6))))))))<=0
 linear_combination (1:ℚ)*h
theorem ury(z:iW)(h:4*(111*524288-57*z.x14+66*((524288+(z.x18-z.x19)/2)-524288)-52*z.x10-95*(z.x17+z.x15-z.x19)- 260*(z.x4+z.x5)+260*z.x6)+127*(z.x15-2*z.x19)<=0):b5o z:=by
 change 232783872+((-208)*z.x10+((-228)*z.x14+((-253)*z.x15+((-380)*z.x17+(132*z.x18+((-6)*z.x19+((-1040)*z.x4+((-1040)*z.x5+(1040*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem ugM(z:iW)(h:0< -1698485929350144+3601720800*z.x1-80038240*z.back+8753350682*z.x4+34526071400*z.x5+12915231162*z.x6-7225152160*z.db-6883288640*z.dt-3521682560*z.du+8003824000*z.ix-10525441118*z.j):gAS z:=by
 change 849242964675072+(40019120*z.back+(3612576080*z.db+(3441644320*z.dt+(1760841280*z.du+((-4001912000)*z.ix+(5262720559*z.j+((-1800860400)*z.x1+((-4376675341)*z.x4+((-17263035700)*z.x5+((-6457615581)*z.x6))))))))))<0
 linear_combination (1/2:ℚ)*h
theorem hEU(z:iW)(h:z.JB+z.cash<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):ePz z:=by
 change z.JB+(z.cash+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem hEV(z:iW)(h:z.JB+2*z.cash<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):c1Q z:=by
 change z.JB+(2*z.cash+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem unh(z:iW)(h:0<=z.back):aI2 z:=by
 change (-1)*z.back<=0
 linear_combination (1:ℚ)*h
theorem uft(z:iW)(h:0<=z.lI):aur z:=by
 change (-1)*z.lI<=0
 linear_combination (1:ℚ)*h
theorem u3s(z:iW)(h:z.lI<=50*z.dt):aus z:=by
 change z.lI+((-50)*z.dt)<=0
 linear_combination (1:ℚ)*h
theorem lh7(z:iW)(h:4*((z.x18-z.x19)/2)+z.cash<=(z.x15-2*z.x19)):ePA z:=by
 change z.cash+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem fnd(z:iW)(h:2*z.mix+5*z.cash<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):dOt z:=by
 rw[max_eq_right e] at h
 change 5*z.cash+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem fx0(z:iW)(h:2*z.mix+5*z.cash<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):dOu z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5*z.cash+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem fnf(z:iW)(h:4*z.sr+21*z.cash<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):dOv z:=by
 rw[max_eq_right e] at h
 change 21*z.cash+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ei7(z:iW)(h:4*z.sr+21*z.cash<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):c1R z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 21*z.cash+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem QY(z:iW)(h:4*z.cr<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):Lg z:=by
 change 4*z.cr+((-1)*z.x15+((-2)*z.x18+(4*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem Tq(z:iW)(h:0<=z.db):ajF z:=by
 change (-1)*z.db<=0
 linear_combination (1:ℚ)*h
theorem uiY(z:iW)(h:z.du<=z.db):azv z:=by
 change (-1)*z.db+(z.du)<=0
 linear_combination (1:ℚ)*h
theorem uid(z:iW)(h:z.g<=z.db):azw z:=by
 change (-1)*z.db+(z.g)<=0
 linear_combination (1:ℚ)*h
theorem ujr(z:iW)(h:z.x8-z.x27-(2*z.dt+z.du)<=z.x20):aAj z:=by
 change (-2)*z.dt+((-1)*z.du+((-1)*z.x20+((-1)*z.x27+(z.x8))))<=0
 linear_combination (1:ℚ)*h
theorem HA(z:iW)(h:0<=z.dt):Gm z:=by
 change (-1)*z.dt<=0
 linear_combination (1:ℚ)*h
theorem ulq(z:iW)(h:z.j<=z.dt):boD z:=by
 change (-1)*z.dt+(z.j)<=0
 linear_combination (1:ℚ)*h
theorem ui6(z:iW)(h:z.dt=0):aeb z:=by
 change z.dt<=0
 linear_combination (1:ℚ)*h
theorem ugu(z:iW)(h:z.x27+4*z.dt<=z.x8):azx z:=by
 change 4*z.dt+(z.x27+((-1)*z.x8))<=0
 linear_combination (1:ℚ)*h
theorem udy(z:iW)(h:0<=z.du):aov z:=by
 change (-1)*z.du<=0
 linear_combination (1:ℚ)*h
theorem uiE(z:iW)(h:0<=z.g):alC z:=by
 change (-1)*z.g<=0
 linear_combination (1:ℚ)*h
theorem ujs(z:iW)(h:0<=z.ix):aHE z:=by
 change (-1)*z.ix<=0
 linear_combination (1:ℚ)*h
theorem ufd(z:iW)(h:z.x8+4*z.ix+z.sl<=z.x1):ago z:=by
 change 4*z.ix+(z.sl+((-1)*z.x1+(z.x8)))<=0
 linear_combination (1:ℚ)*h
theorem ug3(z:iW)(h:0<=z.j):axG z:=by
 change (-1)*z.j<=0
 linear_combination (1:ℚ)*h
theorem RL(z:iW)(h:z.joint<=(z.x15-2*z.x19)):abf z:=by
 change z.joint+((-1)*z.x15+(2*z.x19))<=0
 linear_combination (1:ℚ)*h
theorem umJ(z:iW)(h:0<=z.l):anR z:=by
 change (-1)*z.l<=0
 linear_combination (1:ℚ)*h
theorem uge(z:iW)(h:z.l<=z.x4):anf z:=by
 change z.l+((-1)*z.x4)<=0
 linear_combination (1:ℚ)*h
theorem ufe(z:iW)(h:0<=z.sl):agp z:=by
 change (-1)*z.sl<=0
 linear_combination (1:ℚ)*h
theorem ukz(z:iW)(h:4*z.sr<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+8*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):dOw z:=by
 rw[max_eq_right e] at h
 change z.sr+((-4)*z.x10+(8*z.x14+(2*z.x15+(8*z.x17+((-20)*z.x18+(24*z.x19))))))<=0
 linear_combination (1/4:ℚ)*h
theorem urz(z:iW)(h:4*z.sr<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+8*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):jX0 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19)))<=0
 linear_combination (1/4:ℚ)*h
theorem uer(z:iW)(h:2*z.sr<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):gAT z:=by
 rw[max_eq_right e] at h
 change 2*z.sr+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19))))))<=0
 linear_combination (1:ℚ)*h
theorem um6(z:iW)(h:2*z.sr<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):c1S z:=by
 change 2*z.sr+((-5)*z.x15+((-8)*z.x18+(18*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem ues(z:iW)(h:2*z.sr<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))(e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):gAU z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2*z.sr+((-5)*z.x15+((-4)*z.x18+(14*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem lh8(z:iW)(h:4*z.aln<=3*(4*((z.x18-z.x19)/2)+(z.x15-2*z.x19))):gAV z:=by
 change 4*z.aln+((-3)*z.x15+((-6)*z.x18+(12*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem TM(z:iW)(h:z.x8<=z.x1):ai3 z:=by
 change (-1)*z.x1+(z.x8)<=0
 linear_combination (1:ℚ)*h
theorem EH(z:iW)(h:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):aRL z:=by
 change (-1)*z.x10+(2*z.x14+(2*z.x15+(2*z.x17+((-2)*z.x18))))<=0
 linear_combination (1/2:ℚ)*h
theorem u6I(z:iW)(h:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):ePD z:=by
 change z.x10+((-2)*z.x14+((-2)*z.x15+((-2)*z.x17+(2*z.x18))))<0
 linear_combination (1/2:ℚ)*h
theorem OS(z:iW)(h:z.x11=2*z.x15+2*z.x16+z.x17-z.x18+2*z.x14):abJ z:=by
 change (-1)*z.x11+(2*z.x14+(2*z.x15+(2*z.x16+(z.x17+((-1)*z.x18)))))<=0
 linear_combination (-1:ℚ)*h
theorem VB(z:iW)(h:z.x11=2*z.x15+2*z.x16+z.x17-z.x18+2*z.x14):Uu z:=by
 change z.x11+((-2)*z.x14+((-2)*z.x15+((-2)*z.x16+((-1)*z.x17+(z.x18)))))<=0
 linear_combination (1:ℚ)*h
theorem UK(z:iW)(h:0<=z.x12):ab8 z:=by
 change (-1)*z.x12<=0
 linear_combination (1:ℚ)*h
theorem ujf(z:iW)(h:z.x13=z.x15+2*z.x16):abx z:=by
 change (-1)*z.x13+(z.x15+(2*z.x16))<=0
 linear_combination (-1:ℚ)*h
theorem uhS(z:iW)(h:z.x13=z.x15+2*z.x16):arh z:=by
 change z.x13+((-1)*z.x15+((-2)*z.x16))<=0
 linear_combination (1:ℚ)*h
theorem QG(z:iW)(h:4*z.xr<=8*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):aam z:=by
 change (-1)*z.x15+((-4)*z.x18+(6*z.x19+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem Ql(z:iW)(h:z.x19<=z.x18):HX z:=by
 change (-1)*z.x18+(z.x19)<=0
 linear_combination (1:ℚ)*h
theorem uuE(z:iW)(h:z.x20=z.x8-z.x27):a3c z:=by
 change (-1)*z.x20+((-1)*z.x27+(z.x8))<=0
 linear_combination (-1:ℚ)*h
theorem ug5(z:iW)(h:z.x20=z.x8-z.x27):amp z:=by
 change z.x20+(z.x27+((-1)*z.x8))<=0
 linear_combination (1:ℚ)*h
theorem Np(z:iW)(h:z.x27<=z.x8):Th z:=by
 change z.x27+((-1)*z.x8)<=0
 linear_combination (1:ℚ)*h
theorem Ss(z:iW)(h:0<=z.x4):ac1 z:=by
 change (-1)*z.x4<=0
 linear_combination (1:ℚ)*h
theorem O2(z:iW)(h:0<=z.x5):OC z:=by
 change (-1)*z.x5<=0
 linear_combination (1:ℚ)*h
theorem Ot(z:iW)(h:0<=z.x6):aad z:=by
 change (-1)*z.x6<=0
 linear_combination (1:ℚ)*h
theorem uhm(z:iW)(hn:0<=z.x4)(h:z.dt=0/\0<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back-1200000*max 0 (z.x4-851)+8000*(z.x4+z.x5+z.x6)\/283000000<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back-1200000*max 0 (z.x4-851)+8000*(z.x4+z.x5+z.x6))):bvc z:=by
 have nn81:=le_max_left (0:ℚ) (z.x4-851)
 unfold ucl.aft at h
 rcases h with ⟨d,h,b|b|b⟩
 ·left;exact⟨(by change ((-1389968112)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),⟨(by change (16500+((-1)*z.x4+((-1)*z.x5+(-1)*z.x6)))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),(by change ((-43778437420)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))])⟩⟩
 ·right;left;refine⟨⟨⟨(by change ((-34725502800)+(2009*z.back+(110000*z.x1+(142500*z.x4+(139500*z.x5+(-135475)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),(by change ((-1389968112)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))])⟩,⟨(by change ((-174995249680)+(11709*z.back+(555120*z.x1+(620980*z.x4+(632908*z.x5+(-690400)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))]),(by change ((-43778437420)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))])⟩⟩,?_⟩
  change ((-349368674640)+((28412*z.back)+((1105510*z.x1)+((816364*z.x4)+((1029459*z.x5)+((-1397187)*z.x6))))))<0
  have p80:=show (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)<=ucl.aft z.x1 z.x4 z.x5 z.x6 z.back from le_max_of_le_right (le_max_right _ _)
  unfold ucl.aft at p80
  linarith only[nn81,b,p80]
 ·right;right;refine⟨⟨⟨(by change ((-1389968112)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),(by change ((-1388836112)+(80*z.back+(4400*z.x1+(5700*z.x4+(5580*z.x5+(-5419)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))])⟩,⟨(by change ((-43778437420)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))]),(by change ((-43743062420)+(2916*z.back+(138780*z.x1+(155245*z.x4+(158227*z.x5+(-172600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))])⟩⟩,?_⟩
  change ((-349322674640)+((28322*z.back)+((1105510*z.x1)+((816364*z.x4)+((1029459*z.x5)+((-1397187)*z.x6))))))<0
  have p80:=show (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)<=ucl.aft z.x1 z.x4 z.x5 z.x6 z.back from le_max_of_le_right (le_max_right _ _)
  unfold ucl.aft at p80
  linarith only[nn81,b,p80]
theorem uml(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):atC z:=by
 rcases h with v1|v1
 ·exact(Or.inl (J1 z v1.1))
 ·rcases v1 with v2|v2
  ·exact(UO (S6 z v2.1))
  ·exact(Or.inl (J2 z v2.2))
theorem a8c(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):a3g z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(y1 z v1.2.2.2.1)⟩,⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),⟨(w4 z v4.2.2),(p3 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(p4 z v5.2.1),(y6 z v5.1)⟩)
     ·exact(_l2 (y4 z v5))
theorem blB(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aXN z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨⟨(z8 z v2.1),(p7 z v2.2.2)⟩,⟨(J3 z v2.2.1),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(H8 z v3.1),⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨⟨(H9 z v4.1),(p9 z v4.2.2)⟩,⟨(J4 z v4.2.1),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨(w8 z v5.1),⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨⟨(L0 z v6.1),(j2 z v6.2.2)⟩,⟨(J5 z v6.2.1),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(UO ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l3 (p1 z v8))
theorem bbX(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):beT z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(_l5 (z3 z v1))
  ·rcases v2 with v3|v3
   ·exact(_l5 (z3 z v1))
   ·exact(_l5 (z3 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
   ·rcases v3 with v4|v4
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(_l6 (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(_l6 (z4 z v3))
     ·exact(_l6 (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l2 ⟨(w0 z v6.2),(y0 z v3.1)⟩)
       ·rcases v7 with v8|v8
        ·exact(_l2 ⟨(w0 z v6.2),(y0 z v3.1)⟩)
        ·exact(_l2 ⟨(w0 z v6.2),(y0 z v3.1)⟩)
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l3 ⟨(j6 z v7.1),⟨(p5 z v7.2),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l3 ⟨(j6 z v7.1),⟨(p5 z v7.2),(y0 z v3.1)⟩⟩)
         ·exact(_l3 ⟨(j6 z v7.1),⟨(p5 z v7.2),(y0 z v3.1)⟩⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
theorem u0O(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):asC z:=by
 have h:=band.cdS rfl
 rcases h with v1|v1
 ·exact(UO (S7 z v1))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (D6 z v2))
  ·rcases v2 with v3|v3
   ·exact(_r2 (Or.inr (D0 z v3)))
   ·exact(_l2 ⟨(K3 z v3.2),(D7 z v3.1)⟩)
theorem lQ5(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):kcd z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(y1 z v1.2.2.2.1)⟩,⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(y7 z v3.2),(w3 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),(p3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 (y6 z v5.1))
     ·exact(_l2 (y4 z v5))
theorem hKE(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):kce z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨(p7 z v2.2.2),⟨(J3 z v2.2.1),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(p8 z v3.2.2),(y5 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨(p9 z v4.2.2),⟨(J4 z v4.2.1),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨(j1 z v5.2.2),(z9 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨(j2 z v6.2.2),⟨(J5 z v6.2.1),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨(j5 z v7.2.2.2),⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),(y8 z v8.2.1)⟩)
         ·exact(UO ⟨(y8 z v8.2.1),(p0 z v9)⟩)
        ·exact(_l3 (p1 z v8))
theorem aJA(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aFq z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact(_r4 (_r2 ⟨⟨(z1 z v1.2.1),(y3 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y9 z v1.2.2.2.2)⟩⟩))
 ·rcases v1 with v2|v2
  ·exact(_l5 ⟨(H7 z v2.2.1),⟨(y5 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(L1 z v3.2),(z9 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(L2 z v4.2.2),(L3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(Or.inl ⟨(j4 z v5.2.2),(L4 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(UO ⟨(j4 z v6.2.2),(y6 z v6.1)⟩)
      ·exact(_l2 (w7 z v6))
theorem uwt(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aC5 z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact(Or.inl (D8 z v1))
 ·rcases v1 with v2|v2
  ·exact(UO (J6 z v2))
  ·rcases v2.2 with v3|v3
   ·exact(_r2 (Or.inr ⟨(K0 z v3),(L5 z v2.1)⟩))
   ·exact(_l2 ⟨(D1 z v3),(L5 z v2.1)⟩)
theorem u4R(z:iW)(h:(z.x15-2*z.x19)<2048\/2048<(z.x15-2*z.x19)\/((z.x18-z.x19)/2)<0\/0<((z.x18-z.x19)/2)\/z.joint<=1800\/z.cr<=0):b5G z:=by
 rcases h with v1|v1
 ·exact(_r4 (Or.inr (by change (-2048)+(z.x15+((-2)*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact(_l4 (by change 2048+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·rcases v2 with v3|v3
   ·exact(_l3 (by change z.x18+((-1)*z.x19)<0;linear_combination (2:ℚ)*v3))
   ·rcases v3 with v4|v4
    ·exact(_l2 (by change (-1)*z.x18+(z.x19)<0;linear_combination (2:ℚ)*v4))
    ·rcases v4 with v5|v5
     ·exact(Or.inl (by change (-1800)+(z.joint)<=0;linear_combination (1:ℚ)*v5))
     ·exact(UO (y1 z v5))
theorem u4S(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aTs z:=by
 have h:=band.bNb rfl
 rcases h with v1|v1
 ·exact(_l2 (K4 z v1))
 ·rcases v1 with v2|v2
  ·exact(_r2 (Or.inr (K5 z v2)))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(y2 z v3.1),⟨(z0 z v3.1),(y0 z v3.2)⟩⟩)
   ·exact(Or.inl (K6 z v3))
theorem aK2(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aRM z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y5 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(j9 z v2.2.1),(z0 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l3 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l2 ⟨(H0 z v4.2.1),(j8 z v4.1)⟩)
    ·exact(_r4 (w7 z v4))
theorem hKF(z:iW):gCJ z:=Or.inl (show bKf z from le_refl 0)
theorem utf(z:iW)(hn:0<=z.x4)(h:z.dt=0/\0<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back-1200000*max 0 (z.x4-851)+8000*(z.x4+z.x5+z.x6)\/283000000<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back-1200000*max 0 (z.x4-851)+8000*(z.x4+z.x5+z.x6))):c2B z:=by
 have nn81:=le_max_left (0:ℚ) (z.x4-851)
 unfold ucl.aft at h
 rcases h with ⟨d,h,b|b|b⟩
 ·left;exact⟨⟨(by change ((-1389968112)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),(by change (16500+((-1)*z.x4+((-1)*z.x5+(-1)*z.x6)))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))])⟩,⟨(by change z.dt<=0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),(by change ((-43778437420)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))])⟩⟩
 ·right;left;refine⟨⟨⟨(by change ((-34725502800)+(2009*z.back+(110000*z.x1+(142500*z.x4+(139500*z.x5+(-135475)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),(by change ((-1389968112)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))])⟩,⟨(by change z.dt<=0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),⟨(by change ((-174995249680)+(11709*z.back+(555120*z.x1+(620980*z.x4+(632908*z.x5+(-690400)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))]),(by change ((-43778437420)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))])⟩⟩⟩,?_⟩
  change ((-349368674640)+((28412*z.back)+((1105510*z.x1)+((816364*z.x4)+((1029459*z.x5)+((-1397187)*z.x6))))))<0
  have p80:=show (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)<=ucl.aft z.x1 z.x4 z.x5 z.x6 z.back from le_max_of_le_right (le_max_right _ _)
  unfold ucl.aft at p80
  linarith only[nn81,b,p80]
 ·right;right;refine⟨⟨⟨(by change ((-1389968112)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),(by change ((-1388836112)+(80*z.back+(4400*z.x1+(5700*z.x4+(5580*z.x5+(-5419)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))])⟩,⟨(by change z.dt<=0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),⟨(by change ((-43778437420)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))]),(by change ((-43743062420)+(2916*z.back+(138780*z.x1+(155245*z.x4+(158227*z.x5+(-172600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))])⟩⟩⟩,?_⟩
  change ((-349322674640)+((28322*z.back)+((1105510*z.x1)+((816364*z.x4)+((1029459*z.x5)+((-1397187)*z.x6))))))<0
  have p80:=show (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)<=ucl.aft z.x1 z.x4 z.x5 z.x6 z.back from le_max_of_le_right (le_max_right _ _)
  unfold ucl.aft at p80
  linarith only[nn81,b,p80]
theorem uwu(z:iW)(h:2*(z.x17+z.x14)<=2*z.x16+z.x1-4\/4*(z.x17+z.x14)<=4*z.x16+2*(z.x9+z.x1-z.x13)-z.x12-7):bKg z:=by
 rcases h with v1|v1
 ·exact(Or.inl (by change 4+((-1)*z.x1+(2*z.x14+((-2)*z.x16+(2*z.x17))))<=0;linear_combination (1:ℚ)*v1))
 ·exact(Or.inr (by change 7+((-2)*z.x1+(z.x12+(2*z.x13+(4*z.x14+((-4)*z.x16+(4*z.x17+((-2)*z.x9)))))))<=0;linear_combination (1:ℚ)*v1))
theorem uwv(z:iW)(h:z.x11+4<=z.x1+z.x13\/z.x11+2<=2*z.x12+2*z.x13):aL6 z:=by
 rcases h with v1|v1
 ·exact(Or.inl (by change 4+((-1)*z.x1+(z.x11+((-1)*z.x13)))<=0;linear_combination (1:ℚ)*v1))
 ·exact(Or.inr (by change 2+(z.x11+((-2)*z.x12+((-2)*z.x13)))<=0;linear_combination (1:ℚ)*v1))
theorem lQ6(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):kcf z:=by
 rcases h with v1|v1
 ·exact(Or.inl (L6 z v1.1))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (L7 z v2.2))
  ·exact(_r2 (L8 z v2.1))
theorem bb0(z:iW)(band:LN 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bjf z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact(Or.inr ⟨(z1 z v1.2.1),(y1 z v1.2.2.2.1)⟩)
 ·exact(Or.inl (y6 z v1))
theorem lQ7(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eQS z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨(z1 z v1.2.1),⟨(z7 z v1.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),(y0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),⟨(w4 z v4.2.2),(p3 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(p4 z v5.2.1),(y6 z v5.1)⟩)
     ·exact(_l2 (y4 z v5))
theorem lQ8(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gCK z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(_l5 (z3 z v1))
  ·rcases v2 with v3|v3
   ·exact(_l5 (z3 z v1))
   ·exact(_l5 (z3 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
   ·rcases v3 with v4|v4
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(_l6 (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(_l6 (z4 z v3))
     ·exact(_l6 (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l2 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·exact(_l2 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
        ·exact(_l2 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l3 ⟨(j6 z v7.1),⟨(p5 z v7.2),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l3 ⟨(j6 z v7.1),⟨(p5 z v7.2),(y0 z v3.1)⟩⟩)
         ·exact(_l3 ⟨(j6 z v7.1),⟨(p5 z v7.2),(y0 z v3.1)⟩⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
theorem u4T(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):bvd z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(L6 z v1.1),(J7 z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact(Or.inl ⟨(L7 z v2.2),(J8 z v2.1)⟩)
  ·exact(_r2 (L8 z v2.1))
theorem aUj(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):a0p z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(K7 z v1.1),⟨(S1 z v1.2),(D9 z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(S2 z v2.1),(G0 z v2.2)⟩)
  ·exact(_r2 ⟨(K8 z v2.2),(D2 z v2.1)⟩)
theorem fxg(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eQT z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),(p3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 (y6 z v5.1))
     ·exact(_l2 (y4 z v5))
theorem hKG(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gCL z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨⟨(z8 z v2.1),(p7 z v2.2.2)⟩,⟨(J3 z v2.2.1),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(p8 z v3.2.2),(y5 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨(p9 z v4.2.2),⟨(J4 z v4.2.1),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨(w8 z v5.1),⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨(j2 z v6.2.2),⟨(J5 z v6.2.1),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(UO ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l3 (p1 z v8))
theorem lQ9(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gCM z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(_l5 (z3 z v1))
  ·rcases v2 with v3|v3
   ·exact(_l5 (z3 z v1))
   ·exact(_l5 (z3 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
   ·rcases v3 with v4|v4
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(_l6 (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(_l6 (z4 z v3))
     ·exact(_l6 (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l2 ⟨(w0 z v6.2),(y0 z v3.1)⟩)
       ·rcases v7 with v8|v8
        ·exact(_l2 ⟨(w0 z v6.2),(y0 z v3.1)⟩)
        ·exact(_l2 ⟨(w0 z v6.2),(y0 z v3.1)⟩)
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l3 ⟨(j6 z v7.1),(y0 z v3.1)⟩)
        ·rcases v8 with v9|v9
         ·exact(_l3 ⟨(j6 z v7.1),(y0 z v3.1)⟩)
         ·exact(_l3 ⟨(j6 z v7.1),(y0 z v3.1)⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
theorem uyj(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):dPn z:=by
 rcases h with v1|v1
 ·exact(Or.inl (J7 z v1.2))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (J8 z v2.1))
  ·exact(_r2 (L8 z v2.1))
theorem dse(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cCx z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact(_r4 (_r2 ⟨(z1 z v1.2.1),⟨(y3 z v1.1),(y1 z v1.2.2.2.1)⟩⟩))
 ·rcases v1 with v2|v2
  ·exact(_l5 ⟨(H7 z v2.2.1),⟨(y5 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(L1 z v3.2),(z9 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(L2 z v4.2.2),(L3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(Or.inl ⟨(j4 z v5.2.2),(L4 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(UO ⟨(j4 z v6.2.2),(y6 z v6.1)⟩)
      ·exact(_l2 (w7 z v6))
theorem hVx(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eQU z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact(_r2 (Or.inr (G8 z v1)))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (J6 z v2))
  ·rcases v2.2 with v3|v3
   ·exact(UO ⟨(G1 z v2.1),(G9 z v3)⟩)
   ·exact(_l2 (G1 z v2.1))
theorem uww(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):bS6 z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(S1 z v1.2),(D9 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact(Or.inl ⟨(S2 z v2.1),(G0 z v2.2)⟩)
  ·exact(_r2 (D2 z v2.1))
theorem fxh(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):c2C z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(L6 z v1.1),(J7 z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact(Or.inl ⟨(L7 z v2.2),(J8 z v2.1)⟩)
  ·exact(_r2 (L8 z v2.1))
theorem hVy(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dPo z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y5 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(j9 z v2.2.1),(z0 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l3 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l2 ⟨(H0 z v4.2.1),(j8 z v4.1)⟩)
    ·exact(_r4 (w7 z v4))
theorem cM6(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):b5H z:=by
 rcases h with v1|v1
 ·exact(Or.inl (S1 z v1.2))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (S2 z v2.1))
  ·exact(_r2 (D2 z v2.1))
theorem cpT(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):c2D z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨(z1 z v1.2.1),⟨(y5 z v1.1),(y1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(j9 z v2.2.1),⟨(z0 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l3 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l2 ⟨(H0 z v4.2.1),(j8 z v4.1)⟩)
    ·exact(_r4 (w7 z v4))
theorem hVz(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dPp z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),(p3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(p4 z v5.2.1),(y6 z v5.1)⟩)
     ·exact(_l2 (y4 z v5))
theorem frr(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcq z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(_l5 (z3 z v1))
  ·rcases v2 with v3|v3
   ·exact(_l5 (z3 z v1))
   ·exact(_l5 (z3 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
   ·rcases v3 with v4|v4
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(_l6 (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(_l6 (z4 z v3))
     ·exact(_l6 (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l2 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·exact(_l2 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
        ·exact(_l2 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l3 ⟨(p5 z v7.2),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l3 ⟨(p5 z v7.2),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l3 ⟨(p5 z v7.2),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
theorem uqG(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):amD z:=by
 rcases h with v1|v1
 ·exact(Or.inl (J1 z v1.1))
 ·rcases v1 with v2|v2
  ·exact(UO (S6 z v2.1))
  ·exact(Or.inl (J2 z v2.2))
theorem hVo(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDB z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),(y1 z v2.2.2.2)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(p4 z v5.2.1),⟨(G2 z v5.2.2.2),(y6 z v5.1)⟩⟩)
     ·exact(_l2 (y4 z v5))
theorem fx4(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dIh z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨(z8 z v2.1),(w3 z v2.1)⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl (H8 z v3.1))
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr (H9 z v4.1)))
    ·rcases v4 with v5|v5
     ·exact(_l7 (w8 z v5.1))
     ·rcases v5 with v6|v6
      ·exact(_l5 (L0 z v6.1))
      ·rcases v6 with v7|v7
       ·exact(_l8 (y2 z v7.1))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 (z2 z v9))
         ·exact(UO (p0 z v9))
        ·exact(_l3 (p1 z v8))
theorem bES(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bAV z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨(p7 z v2.2.2),⟨(J3 z v2.2.1),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(p8 z v3.2.2),(y5 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨(p9 z v4.2.2),⟨(J4 z v4.2.1),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨(j1 z v5.2.2),(z9 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨(j2 z v6.2.2),⟨(J5 z v6.2.1),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),(y8 z v8.2.1)⟩)
         ·exact(UO ⟨(y8 z v8.2.1),(p0 z v9)⟩)
        ·exact(_l3 (p1 z v8))
theorem uyi(z:iW)(band:LN 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aTc z:=by
 have h:=band.ctW rfl
 rcases h with v1|v1
 ·exact(Or.inl (by change 34368+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·exact(_r2 (H4 z v1.1))
  ·exact(UO ⟨(H4 z v1.1),(G3 z v2)⟩)
theorem u18(z:iW)(h:z.dt=0/\0<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back-1200000*max 0 (z.x4-851)+8000*(z.x4+z.x5+z.x6)\/283000000<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back-1200000*max 0 (z.x4-851)+8000*(z.x4+z.x5+z.x6))):gcr z:=by
 have nn81:=le_max_left (0:ℚ) (z.x4-851)
 unfold ucl.aft at h
 rcases h with ⟨d,h,b|b|b⟩
 ·left;exact⟨(by change ((-1389968112)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),(by change ((-43778437420)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))])⟩
 ·right;left;exact⟨(by change ((-1389968112)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),(by change ((-43778437420)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))])⟩
 ·right;right;exact⟨(by change ((-1389968112)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only[nn81,d,h,b,le_max_left (0:ℚ) (max (max (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6))]),(by change ((-43778437420)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only[nn81,d,h,b,le_trans (le_max_left (-2735471360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_trans (le_max_left _ (-2113646640+5510*z.x1+8322*z.back-608636*z.x4-365541*z.x5-42437*z.x6)) (le_max_right (0:ℚ) _))])⟩
theorem cpV(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bQ3 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact(_r4 (_r2 ⟨⟨(z1 z v1.2.1),(y3 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩))
 ·rcases v1 with v2|v2
  ·exact(_l5 ⟨⟨(H7 z v2.2.1),(y5 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(L1 z v3.2),(z9 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(L2 z v4.2.2),(L3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(Or.inl ⟨(j4 z v5.2.2),(L4 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(UO ⟨(j4 z v6.2.2),(y6 z v6.1)⟩)
      ·exact(_l2 (w7 z v6))
theorem bER(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):bH8 z:=by
 rcases h with v1|v1
 ·exact(Or.inl (S1 z v1.2))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (S2 z v2.1))
  ·exact(_r2 (K1 z v2.1))
theorem cpW(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cV6 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y5 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(j9 z v2.2.1),(z0 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l3 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l2 ⟨(H0 z v4.2.1),⟨(S3 z v4.2.2),(j8 z v4.1)⟩⟩)
    ·exact(_r4 (w7 z v4))
theorem uws(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):aNB z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(J7 z v1.2),(J1 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(J8 z v2.1),(S6 z v2.1)⟩)
  ·exact(_r2 ⟨(J2 z v2.2),(L8 z v2.1)⟩)
theorem usA(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):ahF z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(S1 z v1.2),(D9 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact(Or.inl ⟨(S2 z v2.1),(G0 z v2.2)⟩)
  ·exact(_r2 (K1 z v2.1))
theorem ejy(z:iW)(band:LN 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cV7 z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact(Or.inr ⟨(z1 z v1.2.1),(z0 z v1.1)⟩)
 ·exact(Or.inl (y6 z v1))
theorem u2A(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):aeR z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(L6 z v1.1),⟨(J7 z v1.2),(J1 z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(L7 z v2.2),⟨(J8 z v2.1),(S6 z v2.1)⟩⟩)
  ·exact(_r2 ⟨(J2 z v2.2),⟨(L8 z v2.1),(G4 z v2.1)⟩⟩)
theorem cpC(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):cx9 z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(L6 z v1.1),(J7 z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact(Or.inl ⟨(L7 z v2.2),(J8 z v2.1)⟩)
  ·exact(_r2 ⟨(L8 z v2.1),(G4 z v2.1)⟩)
theorem a4O(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aU1 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),⟨(w4 z v4.2.2),(p3 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(p4 z v5.2.1),⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩⟩)
     ·exact(_l2 (y4 z v5))
theorem bxP(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):btT z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨⟨(z8 z v2.1),(H1 z v2.2.1)⟩,⟨(p7 z v2.2.2),⟨(J3 z v2.2.1),(w3 z v2.1)⟩⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨⟨(H8 z v3.1),(H2 z v3.2.1)⟩,⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨⟨(H9 z v4.1),(H5 z v4.2.1)⟩,⟨(p9 z v4.2.2),⟨(J4 z v4.2.1),(j0 z v4.1)⟩⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨⟨(w8 z v5.1),(H6 z v5.2.1)⟩,⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨⟨(L0 z v6.1),(j2 z v6.2.2)⟩,⟨(J5 z v6.2.1),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨(j5 z v7.2.2.2),⟨(y2 z v7.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(UO ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l3 (p1 z v8))
theorem lP3(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeJ z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(_l5 (z3 z v1))
  ·rcases v2 with v3|v3
   ·exact(_l5 (z3 z v1))
   ·exact(_l5 (z3 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
   ·rcases v3 with v4|v4
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(_l6 (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(_l6 (z4 z v3))
     ·exact(_l6 (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l2 ⟨(w0 z v6.2),(y0 z v3.1)⟩)
       ·rcases v7 with v8|v8
        ·exact(_l2 ⟨(w0 z v6.2),(y0 z v3.1)⟩)
        ·exact(_l2 ⟨(w0 z v6.2),(y0 z v3.1)⟩)
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l3 ⟨(p5 z v7.2),(y0 z v3.1)⟩)
        ·rcases v8 with v9|v9
         ·exact(_l3 ⟨(p5 z v7.2),(y0 z v3.1)⟩)
         ·exact(_l3 ⟨(p5 z v7.2),(y0 z v3.1)⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l4 ⟨(z5 z v7.2),(y0 z v3.1)⟩)
        ·rcases v8 with v9|v9
         ·exact(_l4 ⟨(z5 z v7.2),(y0 z v3.1)⟩)
         ·exact(_l4 ⟨(z5 z v7.2),(y0 z v3.1)⟩)
theorem lP4(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcs z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(y1 z v1.2.2.2.1)⟩,⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(y7 z v3.2),(w3 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),(p3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 (y6 z v5.1))
     ·exact(_l2 (y4 z v5))
theorem lP5(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDC z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨⟨(H1 z v2.2.1),(p7 z v2.2.2)⟩,⟨(J3 z v2.2.1),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(H2 z v3.2.1),⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨(p9 z v4.2.2),⟨(J4 z v4.2.1),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨(j1 z v5.2.2),(z9 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨⟨(S8 z v6.2.1),(j2 z v6.2.2)⟩,⟨(J5 z v6.2.1),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨(j5 z v7.2.2.2),⟨(S9 z v7.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),(y8 z v8.2.1)⟩)
         ·exact(UO ⟨(y8 z v8.2.1),(p0 z v9)⟩)
        ·exact(_l3 (p1 z v8))
theorem lP6(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gct z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨(y7 z v2.2.1),⟨(y3 z v2.1),(y1 z v2.2.2.2)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(y7 z v3.2),(w3 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 (j7 z v5.2.2.1))
     ·exact(_l2 (y4 z v5))
theorem ejg(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDD z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),⟨(w4 z v4.2.2),(p3 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(p4 z v5.2.1),(y6 z v5.1)⟩)
     ·exact(_l2 (y4 z v5))
theorem hVp(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dIi z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨⟨(z8 z v2.1),(H1 z v2.2.1)⟩,⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨⟨(H8 z v3.1),(H2 z v3.2.1)⟩,⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨⟨(H9 z v4.1),(H5 z v4.2.1)⟩,⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨⟨(w8 z v5.1),(H6 z v5.2.1)⟩,⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨⟨(L0 z v6.1),(S8 z v6.2.1)⟩,⟨(j2 z v6.2.2),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(S9 z v7.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(UO ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l3 (p1 z v8))
theorem hVq(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDE z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),⟨(w4 z v4.2.2),(p3 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(p4 z v5.2.1),⟨(G2 z v5.2.2.2),(y6 z v5.1)⟩⟩)
     ·exact(_l2 (y4 z v5))
theorem lP7(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcu z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨⟨(z8 z v2.1),(H1 z v2.2.1)⟩,⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨⟨(H8 z v3.1),(H2 z v3.2.1)⟩,⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨⟨(H9 z v4.1),(H5 z v4.2.1)⟩,⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨⟨(w8 z v5.1),(H6 z v5.2.1)⟩,⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨⟨(L0 z v6.1),(S8 z v6.2.1)⟩,⟨(j2 z v6.2.2),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(S9 z v7.2.1),⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(UO ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l3 (p1 z v8))
theorem dsZ(z:iW)(h:(z.x15-2*z.x19)<512\/512<(z.x15-2*z.x19)\/z.joint<=64):cfm z:=by
 rcases h with v1|v1
 ·exact(UO (by change (-512)+(z.x15+((-2)*z.x19))<0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (by change 512+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact(_r2 (H7 z v2))
theorem bWz(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):b2K z:=by
 have h:=band.cdS rfl
 rcases h with v1|v1
 ·exact(UO (S7 z v1))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (D6 z v2))
  ·rcases v2 with v3|v3
   ·exact(_r2 (Or.inr (D0 z v3)))
   ·exact(_l2 (D7 z v3.1))
theorem lP8(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcv z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l2 ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r4 (Or.inr ⟨(z2 z v4.2.1),(p3 z v4.1)⟩))
    ·rcases v4 with v5|v5
     ·exact(_l3 (y6 z v5.1))
     ·exact(_l4 (y4 z v5))
theorem lP9(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcw z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l5 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_r8 (Or.inr ⟨⟨(z8 z v2.1),(H1 z v2.2.1)⟩,⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(H2 z v3.2.1),⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(UO ⟨(H5 z v4.2.1),⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨⟨(w8 z v5.1),(H6 z v5.2.1)⟩,⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l2 ⟨(S8 z v6.2.1),⟨(j2 z v6.2.2),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(Or.inl ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(S9 z v7.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l6 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(_l7 ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l8 (p1 z v8))
theorem hKu(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dIj z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(_r4 (_r2 (Or.inr (z3 z v1))))
  ·rcases v2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (z3 z v1))))
   ·exact(_r4 (_r2 (Or.inr (z3 z v1))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(Or.inl (y6 z v2))
   ·rcases v3 with v4|v4
    ·exact(Or.inl (y6 z v2))
    ·exact(Or.inl (y6 z v2))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(_l6 (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(_l6 (z4 z v3))
     ·exact(_l6 (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(UO ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(UO ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
      ·exact(UO ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(_l2 ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l2 ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
       ·exact(_l2 ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l3 ⟨(p6 z v6.1),(y0 z v3.1)⟩)
       ·rcases v7 with v8|v8
        ·exact(_l3 ⟨(p6 z v6.1),(y0 z v3.1)⟩)
        ·exact(_l3 ⟨(p6 z v6.1),(y0 z v3.1)⟩)
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l4 ⟨(z6 z v7.1),(y0 z v3.1)⟩)
        ·rcases v8 with v9|v9
         ·exact(_l4 ⟨(z6 z v7.1),(y0 z v3.1)⟩)
         ·exact(_l4 ⟨(z6 z v7.1),(y0 z v3.1)⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l5 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l5 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l5 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
theorem cpM(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):b2L z:=by
 have h:=band.cdS rfl
 rcases h with v1|v1
 ·exact(_r2 (Or.inr (S7 z v1)))
 ·rcases v1 with v2|v2
  ·exact(_l2 (D6 z v2))
  ·rcases v2 with v3|v3
   ·exact(Or.inl (D0 z v3))
   ·exact(UO ⟨(K3 z v3.2),(D7 z v3.1)⟩)
theorem hKv(z:iW)(h:(z.x15-2*z.x19)<=4608\/12032<=(z.x15-2*z.x19)\/1000*z.joint<=899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash\/(4096<=z.cash/\10752<=(z.x15-2*z.x19))\/(4096<=z.cash/\10240<=(z.x15-2*z.x19)/\4*((z.x18-z.x19)/2)+8192<=(z.x15-2*z.x19))):dIk z:=by
 rcases h with v1|v1
 ·exact(Or.inl (S7 z v1))
 ·rcases v1 with v2|v2
  ·exact(UO (D6 z v2))
  ·rcases v2 with v3|v3
   ·exact(_l2 (K9 z v3))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(D3 z v4.1),(X0 z v4.2)⟩)
    ·exact(_r4 ⟨(D3 z v4.1),⟨(by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v4.2.2),(D7 z v4.2.1)⟩⟩)
theorem lQa(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcx z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l2 ⟨(y7 z v3.2),(w3 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_r4 (Or.inr ⟨(z2 z v4.2.1),(p3 z v4.1)⟩))
    ·rcases v4 with v5|v5
     ·exact(_l3 (y6 z v5.1))
     ·exact(_l4 (y4 z v5))
theorem lQb(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcy z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l5 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_r8 (Or.inr ⟨(p7 z v2.2.2),⟨(J3 z v2.2.1),(w3 z v2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(p8 z v3.2.2),(y5 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(UO ⟨(p9 z v4.2.2),⟨(J4 z v4.2.1),(j0 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(j1 z v5.2.2),(z9 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l2 ⟨(j2 z v6.2.2),⟨(J5 z v6.2.1),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(Or.inl ⟨(j5 z v7.2.2.2),⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l6 ⟨(z2 z v9),(y8 z v8.2.1)⟩)
         ·exact(_l7 ⟨(y8 z v8.2.1),(p0 z v9)⟩)
        ·exact(_l8 (p1 z v8))
theorem lQc(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcz z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨(z1 z v1.2.1),⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l2 ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r4 (Or.inr ⟨(z2 z v4.2.1),(p3 z v4.1)⟩))
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(p4 z v5.2.1),(y6 z v5.1)⟩)
     ·exact(_l4 (y4 z v5))
theorem lPu(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcA z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l5 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_r8 (Or.inr ⟨⟨(z8 z v2.1),(H1 z v2.2.1)⟩,⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨⟨(H8 z v3.1),(H2 z v3.2.1)⟩,⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(UO ⟨⟨(H9 z v4.1),(H5 z v4.2.1)⟩,⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨⟨(w8 z v5.1),(H6 z v5.2.1)⟩,⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l2 ⟨⟨(L0 z v6.1),(S8 z v6.2.1)⟩,⟨(j2 z v6.2.2),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(Or.inl ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(S9 z v7.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l6 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(_l7 ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l8 (p1 z v8))
theorem lPv(z:iW):gcB z:=(UO (show bKf z from le_refl 0))
theorem lPw(z:iW)(h:(z.x15-2*z.x19)<=4608\/12032<=(z.x15-2*z.x19)\/1000*z.joint<=899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash\/(4096<=z.cash/\10752<=(z.x15-2*z.x19))\/(4096<=z.cash/\10240<=(z.x15-2*z.x19)/\4*((z.x18-z.x19)/2)+8192<=(z.x15-2*z.x19))):gcC z:=by
 rcases h with v1|v1
 ·exact(Or.inl (S7 z v1))
 ·rcases v1 with v2|v2
  ·exact(UO (D6 z v2))
  ·rcases v2 with v3|v3
   ·exact(_l2 (K9 z v3))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(D3 z v4.1),(X0 z v4.2)⟩)
    ·exact(_r4 ⟨(D3 z v4.1),(D7 z v4.2.1)⟩)
theorem lPx(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcD z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨(z1 z v1.2.1),⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l2 ⟨(y7 z v3.2),(w3 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_r4 (Or.inr ⟨(z2 z v4.2.1),(p3 z v4.1)⟩))
    ·rcases v4 with v5|v5
     ·exact(_l3 (y6 z v5.1))
     ·exact(_l4 (y4 z v5))
theorem lPy(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcE z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l5 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_r8 (Or.inr ⟨(H1 z v2.2.1),⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(H2 z v3.2.1),⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(UO ⟨(H5 z v4.2.1),⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(H6 z v5.2.1),⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l2 ⟨(j2 z v6.2.2),(j3 z v6.1)⟩)
      ·rcases v6 with v7|v7
       ·exact(Or.inl ⟨(j5 z v7.2.2.2),⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l6 ⟨(z2 z v9),(y8 z v8.2.1)⟩)
         ·exact(_l7 ⟨(y8 z v8.2.1),(p0 z v9)⟩)
        ·exact(_l8 (p1 z v8))
theorem fxe(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcF z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),(p3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 (y6 z v5.1))
     ·exact(_l2 (y4 z v5))
theorem lPz(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDF z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨⟨(z8 z v2.1),(H1 z v2.2.1)⟩,⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(H2 z v3.2.1),⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨(H5 z v4.2.1),⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨⟨(w8 z v5.1),(H6 z v5.2.1)⟩,⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨(S8 z v6.2.1),⟨(j2 z v6.2.2),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(S9 z v7.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(UO ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l3 (p1 z v8))
theorem hVk(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcG z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨⟨(z8 z v2.1),(H1 z v2.2.1)⟩,⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨⟨(H8 z v3.1),(H2 z v3.2.1)⟩,⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨⟨(H9 z v4.1),(H5 z v4.2.1)⟩,⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨⟨(w8 z v5.1),(H6 z v5.2.1)⟩,⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨(L0 z v6.1),⟨(j2 z v6.2.2),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(UO ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l3 (p1 z v8))
theorem lPA(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeK z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(y7 z v3.2),(w3 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 ⟨(p4 z v5.2.1),(j7 z v5.2.2.1)⟩)
     ·exact(_l2 (y4 z v5))
theorem hVl(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcH z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨(H1 z v2.2.1),⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(H2 z v3.2.1),⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨(H5 z v4.2.1),⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨(H6 z v5.2.1),⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨(j2 z v6.2.2),(j3 z v6.1)⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨(j5 z v7.2.2.2),(z0 z v7.1)⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),(y8 z v8.2.1)⟩)
         ·exact(UO ⟨(y8 z v8.2.1),(p0 z v9)⟩)
        ·exact(_l3 (p1 z v8))
theorem aSq(z:iW)(band:LN 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aLJ z:=by
 have h:=band.ctW rfl
 rcases h with v1|v1
 ·exact(Or.inl (by change 34368+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·exact(_r2 ⟨(H4 z v1.1),(Q0 z v2)⟩)
  ·exact(UO ⟨(H4 z v1.1),(G3 z v2)⟩)
theorem hKw(z:iW):jeL z:=(UO (show bKf z from le_refl 0))
theorem lPB(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):jeM z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(K7 z v1.1),(S1 z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact(UO (S2 z v2.1))
  ·exact(_r2 (K8 z v2.2))
theorem hKx(z:iW)(band:LN 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcI z:=by
 have h:=band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(Or.inl (D4 z v1))
  ·exact(Or.inl (D4 z v1))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r2 (H4 z v1.1))
   ·exact(_r2 (H4 z v1.1))
  ·rcases h.2 with v3|v3
   ·exact(UO ⟨(H4 z v1.1),(G3 z v2)⟩)
   ·exact(UO ⟨(H4 z v1.1),(G3 z v2)⟩)
theorem fx5(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):cV8 z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(L6 z v1.1),(J1 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(L7 z v2.2),(S6 z v2.1)⟩)
  ·exact(_r2 (J2 z v2.2))
theorem bWA(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cfn z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact(_r4 (_r2 ⟨⟨(z1 z v1.2.1),(y3 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩))
 ·rcases v1 with v2|v2
  ·exact(_l5 ⟨⟨(H7 z v2.2.1),(y5 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(L1 z v3.2),(z9 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(L2 z v4.2.2),(L3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(Or.inl ⟨(j4 z v5.2.2),(L4 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(UO ⟨(j4 z v6.2.2),(y6 z v6.1)⟩)
      ·exact(_l2 (w7 z v6))
theorem hVr(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):gcJ z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(S1 z v1.2),(D9 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact(Or.inl ⟨(S2 z v2.1),(G0 z v2.2)⟩)
  ·exact(_r2 (K1 z v2.1))
theorem hVs(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcK z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact(_r4 (_r2 ⟨⟨(z1 z v1.2.1),(y3 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩))
 ·rcases v1 with v2|v2
  ·exact(_l5 ⟨⟨(H7 z v2.2.1),(y5 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(w8 z v3.1),(L1 z v3.2)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(by change (-2560)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),⟨(L2 z v4.2.2),(L3 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(Or.inl ⟨(j4 z v5.2.2),(L4 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(UO ⟨(j4 z v6.2.2),(y6 z v6.1)⟩)
      ·exact(_l2 (w7 z v6))
theorem lQn(z:iW):jeN z:=(_r2 (show bKf z from le_refl 0))
theorem aYP(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aXi z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact(_r4 (_r2 ⟨⟨(z1 z v1.2.1),(y3 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩))
 ·rcases v1 with v2|v2
  ·exact(_l5 ⟨⟨(H7 z v2.2.1),(y5 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(w8 z v3.1),(L1 z v3.2)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(L2 z v4.2.2),(L3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(Or.inl ⟨(by change (-3584)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(j4 z v5.2.2),(L4 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(UO ⟨(S7 z v6.2.1),⟨(j4 z v6.2.2),(y6 z v6.1)⟩⟩)
      ·exact(_l2 (w7 z v6))
theorem fx6(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dIl z:=by
 have h:=band.p32 rfl
 rcases h with v1|v1
 ·exact(Or.inl (X1 z v1.2.1))
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr (X2 z v2.2.1)))
  ·rcases v2 with v3|v3
   ·exact(_l2 ⟨(Q1 z v3.2.2.1),⟨(X3 z v3.2.1),(X4 z v3.2.2.2)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_l4 ⟨(K0 z v4.2.1),(X5 z v4.2.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 (X6 z v5.1))
     ·exact(UO (X7 z v5))
theorem brg(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bH9 z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact(_r2 (Or.inr (G8 z v1)))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (J6 z v2))
  ·rcases v2.2 with v3|v3
   ·exact(UO ⟨(G1 z v2.1),(G9 z v3)⟩)
   ·exact(_l2 ⟨(Q1 z v3),(G1 z v2.1)⟩)
theorem cpn(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):btU z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact(Or.inl (D8 z v1))
 ·rcases v1 with v2|v2
  ·exact(UO (J6 z v2))
  ·rcases v2.2 with v3|v3
   ·exact(_l2 ⟨(K0 z v3),(L5 z v2.1)⟩)
   ·exact(_r2 (Or.inr ⟨(D1 z v3),(L5 z v2.1)⟩))
theorem cNq(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bQ4 z:=by
 have h:=band.bNb rfl
 rcases h with v1|v1
 ·exact(_l2 (K4 z v1))
 ·rcases v1 with v2|v2
  ·exact(_r2 (Or.inr (K5 z v2)))
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(y2 z v3.1),(y0 z v3.2)⟩)
   ·exact(UO (K6 z v3))
theorem fxf(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cV9 z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact(_r2 (Or.inr (G8 z v1)))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (J6 z v2))
  ·rcases v2.2 with v3|v3
   ·exact(_l2 ⟨(G1 z v2.1),(G9 z v3)⟩)
   ·exact(UO ⟨(Q1 z v3),(G1 z v2.1)⟩)
theorem lQo(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcL z:=by
 have h:=band.p32 rfl
 rcases h with v1|v1
 ·exact(Or.inl (X1 z v1.2.1))
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr (X2 z v2.2.1)))
  ·rcases v2 with v3|v3
   ·exact(_l2 ⟨(X3 z v3.2.1),(X4 z v3.2.2.2)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l4 ⟨(K0 z v4.2.1),(X5 z v4.2.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 (X6 z v5.1))
     ·exact(UO (X7 z v5))
theorem cpX(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bQ5 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y5 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(j9 z v2.2.1),(z0 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l3 ⟨(j6 z v3.1),⟨(h0 z v3.2),(z6 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_l2 ⟨(H0 z v4.2.1),⟨(S3 z v4.2.2),(j8 z v4.1)⟩⟩)
    ·exact(_r4 (w7 z v4))
theorem cpo(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cya z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y5 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(j9 z v2.2.1),(z0 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l3 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l2 ⟨(H0 z v4.2.1),⟨(S3 z v4.2.2),(j8 z v4.1)⟩⟩)
    ·exact(_r4 (w7 z v4))
theorem lQp(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeO z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y1 z v1.2.2.2.1)⟩,⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(j9 z v2.2.1),(z0 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l3 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l2 ⟨(H0 z v4.2.1),⟨(S3 z v4.2.2),(j8 z v4.1)⟩⟩)
    ·exact(_r4 (w7 z v4))
theorem lQq(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeP z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨(z1 z v1.2.1),⟨(y5 z v1.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(j9 z v2.2.1),(z0 z v2.1)⟩)
  ·rcases v2 with v3|v3
   ·exact(_l3 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l2 ⟨(H0 z v4.2.1),(j8 z v4.1)⟩)
    ·exact(_r4 (w7 z v4))
theorem brh(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bnF z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y5 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(j9 z v2.2.1),(z0 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l3 ⟨(j6 z v3.1),⟨(h0 z v3.2),(z6 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_l2 ⟨⟨(H0 z v4.2.1),(by change (-4096)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩,⟨(S3 z v4.2.2),(j8 z v4.1)⟩⟩)
    ·exact(_r4 (w7 z v4))
theorem hKy(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):gcM z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(L6 z v1.1),⟨(J7 z v1.2),(J1 z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(L7 z v2.2),(J8 z v2.1)⟩)
  ·exact(_r2 ⟨(J2 z v2.2),⟨(L8 z v2.1),(G4 z v2.1)⟩⟩)
theorem aMM(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aNC z:=by
 have h:=band.price64 rfl
 rcases h with v1|v1
 ·exact(UO (by change (-2304)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (J6 z v2))
  ·rcases v2.2.1 with v3|v3
   ·exact(_r2 (Or.inr ⟨(by change (-9344)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3),(X8 z v2.2.2.2)⟩))
   ·exact(_l2 ⟨(X8 z v2.2.2.2),(by change 25*z.joint+((-13)*z.x15+(26*z.x19))<=0;linear_combination (1:ℚ)*v3)⟩)
theorem hVt(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dIm z:=by
 have h:=band.fJn rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(UO (Q2 z v2))
  ·rcases v2 with v3|v3
   ·exact(Or.inl (Q3 z v3))
   ·rcases v3 with v4|v4
    ·exact(_l4 (Q4 z v4))
    ·rcases v4 with v5|v5
     ·rcases v5.1 with v6|v6
      ·exact(_l2 ⟨(G5 z v5.2),(Q5 z v6)⟩)
      ·exact(_l3 ⟨(G5 z v5.2),(Q6 z v6)⟩)
     ·exact(_r4 (Or.inr (Q7 z v5)))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(UO (Q2 z v3))
   ·rcases v3 with v4|v4
    ·exact(Or.inl (Q3 z v4))
    ·rcases v4 with v5|v5
     ·exact(_l4 (Q4 z v5))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact(_l2 ⟨(G5 z v6.2),(Q5 z v7)⟩)
       ·exact(_l3 ⟨(G5 z v6.2),(Q6 z v7)⟩)
      ·exact(_r4 (Or.inr (Q7 z v6)))
  ·rcases h.2 with v3|v3
   ·exact(UO (Q2 z v3))
   ·rcases v3 with v4|v4
    ·exact(Or.inl (Q3 z v4))
    ·rcases v4 with v5|v5
     ·exact(_l4 (Q4 z v5))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact(_l2 ⟨(G5 z v6.2),(Q5 z v7)⟩)
       ·exact(_l3 ⟨(G5 z v6.2),(Q6 z v7)⟩)
      ·exact(_r4 (Or.inr (Q7 z v6)))
theorem ejz(z:iW)(h:a5L ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):cyb z:=by
 rcases h.1 with v1|v1
 ·exact(Or.inl (by change (-7000)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact(UO (by change 13568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2 with v3|v3
   ·exact(_l2 (by change (-20480)+(11*z.joint+((-3)*z.x15+(6*z.x19)))<=0;linear_combination (1:ℚ)*v3))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v4.2),(by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l4 ⟨(by change (-8448)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2.2.1),(by change (-8960)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.2.1)⟩,⟨(by change 1024+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v6.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l6 ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v7.2.2.1),⟨(by change 1024+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v7.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·exact(_l7 ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1),(by change 9472+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.2.1)⟩⟩)
        ·exact(_r8 ⟨(by change (-53247)+(13*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1),(by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.2.1)⟩⟩)
theorem lQr(z:iW)(h:a5L ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):eDG z:=by
 rcases h.1 with v1|v1
 ·exact(Or.inl (by change (-7000)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact(UO (by change 13568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2 with v3|v3
   ·exact(_l2 (by change (-20480)+(11*z.joint+((-3)*z.x15+(6*z.x19)))<=0;linear_combination (1:ℚ)*v3))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v4.2),(by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l4 ⟨(by change (-8448)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2.2.1),(by change (-8960)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.2.1)⟩,⟨(by change 1024+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v6.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l6 ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v7.2.2.1),⟨(by change 1024+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v7.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·exact(_l7 ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1)⟩)
        ·exact(_r8 ⟨(by change (-53247)+(13*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1),(by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.2.1)⟩⟩)
theorem lQs(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeQ z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨⟨(z8 z v2.1),(H1 z v2.2.1)⟩,⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(H2 z v3.2.1),⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨(H5 z v4.2.1),⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨⟨(w8 z v5.1),(H6 z v5.2.1)⟩,⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨(j2 z v6.2.2),(j3 z v6.1)⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(UO ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l3 (p1 z v8))
theorem lQt(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeR z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(_l5 (z3 z v1))
  ·rcases v2 with v3|v3
   ·exact(_l5 (z3 z v1))
   ·exact(_l5 (z3 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
   ·rcases v3 with v4|v4
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(_l6 (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(_l6 (z4 z v3))
     ·exact(_l6 (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
      ·exact(Or.inl ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
       ·exact(UO ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l2 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·exact(_l2 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
        ·exact(_l2 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l3 ⟨(z6 z v7.1),(y0 z v3.1)⟩)
        ·rcases v8 with v9|v9
         ·exact(_l3 ⟨(z6 z v7.1),(y0 z v3.1)⟩)
         ·exact(_l3 ⟨(z6 z v7.1),(y0 z v3.1)⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l4 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
theorem hVu(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcN z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l4 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_r4 (Or.inr ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),(y1 z v2.2.2.2)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(Or.inl ⟨(z2 z v4.2.1),(p3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(_l3 (y6 z v5.1))
     ·exact(_l2 (y4 z v5))
theorem lQu(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeS z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨⟨(z8 z v2.1),(p7 z v2.2.2)⟩,⟨(J3 z v2.2.1),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(p8 z v3.2.2),(y5 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨(p9 z v4.2.2),⟨(J4 z v4.2.1),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨(w8 z v5.1),⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨(j2 z v6.2.2),⟨(J5 z v6.2.1),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨(y2 z v7.1),⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(UO ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l3 (p1 z v8))
theorem lQv(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeT z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(_l5 (z3 z v1))
  ·rcases v2 with v3|v3
   ·exact(_l5 (z3 z v1))
   ·exact(_l5 (z3 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
   ·rcases v3 with v4|v4
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(_l6 (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(_l6 (z4 z v3))
     ·exact(_l6 (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(Or.inl ⟨(w8 z v4.1),(z9 z v4.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(Or.inl ⟨(w8 z v4.1),(z9 z v4.1)⟩)
      ·exact(Or.inl ⟨(w8 z v4.1),(z9 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(UO ⟨(y2 z v5.1),(z0 z v5.1)⟩)
      ·rcases v6 with v7|v7
       ·exact(UO ⟨(y2 z v5.1),(z0 z v5.1)⟩)
       ·exact(UO ⟨(y2 z v5.1),(z0 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l2 (w0 z v6.2))
       ·rcases v7 with v8|v8
        ·exact(_l2 (w0 z v6.2))
        ·exact(_l2 (w0 z v6.2))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l3 ⟨(j6 z v7.1),(p5 z v7.2)⟩)
        ·rcases v8 with v9|v9
         ·exact(_l3 ⟨(j6 z v7.1),(p5 z v7.2)⟩)
         ·exact(_l3 ⟨(j6 z v7.1),(p5 z v7.2)⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l4 ⟨(z5 z v7.2),(w1 z v7.1)⟩)
        ·rcases v8 with v9|v9
         ·exact(_l4 ⟨(z5 z v7.2),(w1 z v7.1)⟩)
         ·exact(_l4 ⟨(z5 z v7.2),(w1 z v7.1)⟩)
theorem lQw(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeU z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_l4 (w9 z v1))
 ·rcases v1 with v2|v2
  ·exact(_l6 ⟨(H1 z v2.2.1),⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(Or.inl ⟨(H2 z v3.2.1),⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_r8 (Or.inr ⟨(H5 z v4.2.1),⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact(_l7 ⟨(H6 z v5.2.1),⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l5 ⟨(j2 z v6.2.2),(j3 z v6.1)⟩)
      ·rcases v6 with v7|v7
       ·exact(_l8 ⟨(j5 z v7.2.2.2),⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(_l2 ⟨(z2 z v9),(y8 z v8.2.1)⟩)
         ·exact(UO ⟨(y8 z v8.2.1),(p0 z v9)⟩)
        ·exact(_l3 (p1 z v8))
theorem aYQ(z:iW)(band:LN 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aTd z:=by
 have h:=band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(Or.inl (Q8 z v2))
  ·exact(Or.inr (Q9 z v2))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(Or.inl (Q8 z v3))
   ·exact(Or.inr (Q9 z v3))
  ·rcases h.2 with v3|v3
   ·exact(Or.inl (Q8 z v3))
   ·exact(Or.inr (Q9 z v3))
theorem lQx(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDH z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨⟨(p4 z v5.2.1),(G2 z v5.2.2.2)⟩,⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩⟩)
     ·exact(Or.inl (y4 z v5))
theorem aWq(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aLK z:=by
 have h:=band.middle128 rfl
 rcases h with v1|v1
 ·exact(Or.inl (p4 z v1))
 ·rcases v1 with v2|v2
  ·exact(UO (by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·exact(_r2 ⟨(by change 2000+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v2.2),(y4 z v2.1)⟩)
theorem a78(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aGn z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(_r2 (z2 z v2))
  ·rcases v2 with v3|v3
   ·exact(UO (S4 z v3))
   ·exact(Or.inl (S5 z v3))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r2 (z2 z v3))
   ·rcases v3 with v4|v4
    ·exact(UO (S4 z v4))
    ·exact(Or.inl (S5 z v4))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(_r2 (z2 z v4))
    ·rcases v4 with v5|v5
     ·exact(UO (S4 z v5))
     ·exact(Or.inl (S5 z v5))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(_r2 (z2 z v5))
     ·rcases v5 with v6|v6
      ·exact(UO (S4 z v6))
      ·exact(Or.inl (S5 z v6))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(_r2 (z2 z v6))
      ·rcases v6 with v7|v7
       ·exact(UO (S4 z v7))
       ·exact(Or.inl (S5 z v7))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_r2 (z2 z v7))
       ·rcases v7 with v8|v8
        ·exact(UO (S4 z v8))
        ·exact(Or.inl (S5 z v8))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_r2 (z2 z v8))
        ·rcases v8 with v9|v9
         ·exact(UO (S4 z v9))
         ·exact(Or.inl (S5 z v9))
       ·rcases h.2 with v8|v8
        ·exact(_r2 (z2 z v8))
        ·rcases v8 with v9|v9
         ·exact(UO (S4 z v9))
         ·exact(Or.inl (S5 z v9))
theorem b97(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):biC z:=by
 have h:=band.wedge73 rfl
 rcases h with v1|v1
 ·exact(Or.inl (p4 z v1))
 ·rcases v1 with v2|v2
  ·exact(UO (by change (-28735)+(512*z.joint+((-176)*z.x15+(352*z.x19)))<=0;linear_combination (1:ℚ)*v2))
  ·exact(_r2 (by change 8448+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
theorem hKz(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeV z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨(z1 z v1.2.1),(z7 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨(y7 z v2.2.1),(y3 z v2.1)⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO (j7 z v5.2.2.1))
     ·exact(Or.inl (y4 z v5))
theorem lQy(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcO z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨(z1 z v1.2.1),⟨(z7 z v1.1),(y1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨(y7 z v2.2.1),⟨(y3 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),⟨(w4 z v4.2.2),(p3 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(UO (y6 z v5.1))
     ·exact(Or.inl (y4 z v5))
theorem hKA(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeW z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨(z1 z v1.2.1),⟨(z7 z v1.1),(y1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨(y7 z v2.2.1),⟨(y3 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(p4 z v5.2.1),(y6 z v5.1)⟩)
     ·exact(Or.inl (y4 z v5))
theorem blA(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):bnG z:=by
 rcases h with v1|v1
 ·exact(Or.inl (L6 z v1.1))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (L7 z v2.2))
  ·exact(Or.inr (G4 z v2.1))
theorem lQz(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcP z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact(_l3 ⟨⟨(z1 z v1.2.1),(y3 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l2 ⟨⟨(H7 z v2.2.1),(y5 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(L1 z v3.2),(z9 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l5 ⟨(L2 z v4.2.2),(L3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(Or.inl ⟨(j4 z v5.2.2),(L4 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l4 ⟨(j4 z v6.2.2),(y6 z v6.1)⟩)
      ·exact(_r4 (_r2 (w7 z v6)))
theorem aYN(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aCP z:=by
 have h:5120<(z.x15-2*z.x19)\/((z.x18-z.x19)/2)=0\/1024*z.joint<=30783+139*(z.x15-2*z.x19):=by
  rcases lt_or_ge 5120 (z.x15-2*z.x19) with h|h
  ·exact .inl h
  ·exact .inr (band.pole256x73 rfl h)
 rcases h with v1|v1
 ·exact(UO (by change 5120+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2))
  ·exact(_r2 (by change (-30783)+(1024*z.joint+((-139)*z.x15+(278*z.x19)))<=0;linear_combination (1:ℚ)*v2))
theorem bxK(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):bd5 z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(S1 z v1.2),(D9 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact(Or.inl ⟨(S2 z v2.1),(G0 z v2.2)⟩)
  ·exact(_r2 ⟨(D2 z v2.1),(K1 z v2.1)⟩)
theorem eeP(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bAW z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact(Or.inl (D8 z v1))
 ·rcases v1 with v2|v2
  ·exact(_r2 (Or.inr (J6 z v2)))
  ·rcases v2.2 with v3|v3
   ·exact(_l2 (L5 z v2.1))
   ·exact(UO ⟨(D1 z v3),(L5 z v2.1)⟩)
theorem u7N(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aU2 z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact(Or.inl (D8 z v1))
 ·rcases v1 with v2|v2
  ·exact(_r2 (Or.inr (J6 z v2)))
  ·rcases v2.2 with v3|v3
   ·exact(_l2 ⟨(K0 z v3),(L5 z v2.1)⟩)
   ·exact(UO ⟨(D1 z v3),(L5 z v2.1)⟩)
theorem lQA(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeX z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y5 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(z0 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (z6 z v3.1))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(S3 z v4.2.2),(j8 z v4.1)⟩)
    ·exact(_l2 (w7 z v4))
theorem aK3(z:iW)(band:LN 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aJ2 z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact(Or.inr ⟨(z1 z v1.2.1),⟨(z0 z v1.1),(y1 z v1.2.2.2.1)⟩⟩)
 ·exact(Or.inl (y6 z v1))
theorem lQB(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dIn z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),⟨(w4 z v4.2.2),(p3 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(UO (y6 z v5.1))
     ·exact(Or.inl (y4 z v5))
theorem frs(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDI z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact(Or.inl (D8 z v1))
 ·rcases v1 with v2|v2
  ·exact(_r2 (Or.inr (J6 z v2)))
  ·rcases v2.2 with v3|v3
   ·exact(UO (L5 z v2.1))
   ·exact(UO (L5 z v2.1))
theorem lQC(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):gcQ z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(L6 z v1.1),⟨(J7 z v1.2),(J1 z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(L7 z v2.2),(J8 z v2.1)⟩)
  ·exact(_r2 ⟨(J2 z v2.2),(L8 z v2.1)⟩)
theorem lQD(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeY z:=by
 have h:=band.band66 rfl
 rcases h with v1|v1
 ·exact(UO (by change (-5504)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (by change 7424+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact(_r2 (by change 5568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1))
theorem cag(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):btV z:=by
 have h:=band.medium68 rfl
 rcases h with v1|v1
 ·exact(Or.inl (by change (-2432)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact(UO (by change 7040+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact(_r2 ⟨(D8 z v2.2.1),(by change 4*z.joint+((-3)*z.x15+(6*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2)⟩)
theorem lQE(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jeZ z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩)
     ·exact(Or.inl (y4 z v5))
theorem uvs(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):a5X z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(J7 z v1.2),(J1 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(J8 z v2.1),(S6 z v2.1)⟩)
  ·exact(_r2 ⟨(J2 z v2.2),⟨(L8 z v2.1),(G4 z v2.1)⟩⟩)
theorem lQF(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dIo z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨(z1 z v1.2.1),⟨(z7 z v1.1),(y1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨(y7 z v2.2.1),⟨(y3 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(p4 z v5.2.1),⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQG(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):je0 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(D5 z v1.1),(z1 z v1.2.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr (y7 z v3.2)))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩)
     ·exact(Or.inl (y4 z v5))
theorem hVv(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcR z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨(D5 z v1.1),⟨(z1 z v1.2.1),(y1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨(p2 z v2.1),⟨(y7 z v2.2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr (y7 z v3.2)))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQH(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcS z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(D5 z v1.1),(z1 z v1.2.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(p3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(p4 z v5.2.1),⟨(G2 z v5.2.2.2),(y6 z v5.1)⟩⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQI(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDJ z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_r8 (Or.inr (w9 z v1)))
 ·rcases v1 with v2|v2
  ·exact(_l5 ⟨⟨(z8 z v2.1),(H1 z v2.2.1)⟩,⟨(p7 z v2.2.2),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨⟨(H8 z v3.1),(H2 z v3.2.1)⟩,⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_l7 ⟨⟨(H9 z v4.1),(H5 z v4.2.1)⟩,⟨(p9 z v4.2.2),(j0 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l6 ⟨⟨(w8 z v5.1),(H6 z v5.2.1)⟩,⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l8 ⟨⟨(L0 z v6.1),(S8 z v6.2.1)⟩,⟨(j2 z v6.2.2),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l3 ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(S9 z v7.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(UO ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(Or.inl ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l2 (p1 z v8))
theorem cac(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bQ6 z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(Or.inl (z3 z v1))
  ·rcases v2 with v3|v3
   ·exact(Or.inl (z3 z v1))
   ·exact(Or.inl (z3 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
   ·rcases v3 with v4|v4
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(UO (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(UO (z4 z v3))
     ·exact(UO (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(_l2 ⟨⟨(w8 z v4.1),(G6 z v4.2)⟩,⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l2 ⟨⟨(w8 z v4.1),(G6 z v4.2)⟩,⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
      ·exact(_l2 ⟨⟨(w8 z v4.1),(G6 z v4.2)⟩,⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(_l3 ⟨⟨(y2 z v5.1),(G7 z v5.2)⟩,⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l3 ⟨⟨(y2 z v5.1),(G7 z v5.2)⟩,⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
       ·exact(_l3 ⟨⟨(y2 z v5.1),(G7 z v5.2)⟩,⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l4 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·exact(_l4 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
        ·exact(_l4 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l5 ⟨(p5 z v7.2),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l5 ⟨(p5 z v7.2),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l5 ⟨(p5 z v7.2),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l6 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l6 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l6 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
theorem lQJ(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcT z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(D5 z v1.1),(z1 z v1.2.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(p3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(p4 z v5.2.1),(y6 z v5.1)⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQK(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcU z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_r8 (Or.inr (w9 z v1)))
 ·rcases v1 with v2|v2
  ·exact(_l5 ⟨⟨(z8 z v2.1),(p7 z v2.2.2)⟩,⟨(J3 z v2.2.1),(w3 z v2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(H8 z v3.1),⟨(p8 z v3.2.2),(y5 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact(_l7 ⟨⟨(H9 z v4.1),(p9 z v4.2.2)⟩,⟨(J4 z v4.2.1),(j0 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact(_l6 ⟨(w8 z v5.1),⟨(j1 z v5.2.2),(z9 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l8 ⟨⟨(L0 z v6.1),(j2 z v6.2.2)⟩,⟨(J5 z v6.2.1),(j3 z v6.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l3 ⟨⟨(j5 z v7.2.2.2),(y2 z v7.1)⟩,⟨(H3 z v7.2.2.1),(z0 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(UO ⟨(z2 z v9),⟨(y8 z v8.2.1),(w6 z v8.1)⟩⟩)
         ·exact(Or.inl ⟨(y8 z v8.2.1),⟨(p0 z v9),(w6 z v8.1)⟩⟩)
        ·exact(_l2 (p1 z v8))
theorem lQL(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcV z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(Or.inl (z3 z v1))
  ·rcases v2 with v3|v3
   ·exact(Or.inl (z3 z v1))
   ·exact(Or.inl (z3 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
   ·rcases v3 with v4|v4
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(UO (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(UO (z4 z v3))
     ·exact(UO (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(_l2 ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l2 ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
      ·exact(_l2 ⟨(w8 z v4.1),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(_l3 ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l3 ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
       ·exact(_l3 ⟨(y2 z v5.1),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l4 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·exact(_l4 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
        ·exact(_l4 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l5 ⟨(j6 z v7.1),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l5 ⟨(j6 z v7.1),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l5 ⟨(j6 z v7.1),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l6 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l6 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l6 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
theorem lQM(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcW z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(p4 z v5.2.1),(y6 z v5.1)⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQN(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cWa z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact(_l3 ⟨(z1 z v1.2.1),⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l2 ⟨⟨(H7 z v2.2.1),(y5 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(L1 z v3.2),(z9 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l5 ⟨(L2 z v4.2.2),(L3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(Or.inl ⟨(j4 z v5.2.2),(L4 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l4 ⟨(j4 z v6.2.2),(y6 z v6.1)⟩)
      ·exact(_r4 (_r2 (w7 z v6)))
theorem u0M(z:iW)(h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):a9K z:=by
 rcases h with v1|v1
 ·exact(Or.inl (D9 z v1.1))
 ·rcases v1 with v2|v2
  ·exact(Or.inl (G0 z v2.2))
  ·exact(_r2 (K1 z v2.1))
theorem lQO(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):b2M z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y5 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(j9 z v2.2.1),(z0 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(H0 z v4.2.1),⟨(S3 z v4.2.2),(j8 z v4.1)⟩⟩)
    ·exact(_l2 (w7 z v4))
theorem lQP(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):je1 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨(z1 z v1.2.1),⟨(y5 z v1.1),(y1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(j9 z v2.2.1),⟨(z0 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(H0 z v4.2.1),(j8 z v4.1)⟩)
    ·exact(_l2 (w7 z v4))
theorem aK4(z:iW)(band:LN 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aRn z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact(Or.inr ⟨(z1 z v1.2.1),⟨(z0 z v1.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·exact(Or.inl (y6 z v1))
theorem hKB(z:iW)(band:LN 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDK z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact(Or.inr ⟨(z1 z v1.2.1),⟨(y1 z v1.2.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·exact(Or.inl (y6 z v1))
theorem hKC(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cyc z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(p4 z v5.2.1),⟨(G2 z v5.2.2.2),(j7 z v5.2.2.1)⟩⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQQ(z:iW)(h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):gcX z:=by
 rcases h with v1|v1
 ·exact(Or.inl ⟨(L6 z v1.1),(J1 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨(L7 z v2.2),(S6 z v2.1)⟩)
  ·exact(_r2 ⟨(J2 z v2.2),(G4 z v2.1)⟩)
theorem lQR(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcY z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(p3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨⟨(p4 z v5.2.1),(G2 z v5.2.2.2)⟩,⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩⟩)
     ·exact(Or.inl (y4 z v5))
theorem hVw(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDL z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(Or.inl (z3 z v1))
  ·rcases v2 with v3|v3
   ·exact(Or.inl (z3 z v1))
   ·exact(Or.inl (z3 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
   ·rcases v3 with v4|v4
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
    ·exact(_r4 (_r2 (Or.inr (y6 z v2))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact(UO (z4 z v3))
    ·rcases v4 with v5|v5
     ·exact(UO (z4 z v3))
     ·exact(UO (z4 z v3))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact(_l2 ⟨(G6 z v4.2),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact(_l2 ⟨(G6 z v4.2),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
      ·exact(_l2 ⟨(G6 z v4.2),⟨(z9 z v4.1),(y0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact(_l3 ⟨(G7 z v5.2),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·exact(_l3 ⟨(G7 z v5.2),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
       ·exact(_l3 ⟨(G7 z v5.2),⟨(z0 z v5.1),(y0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact(_l4 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·exact(_l4 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
        ·exact(_l4 ⟨(w0 z v6.2),⟨(p6 z v6.1),(y0 z v3.1)⟩⟩)
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact(_l5 ⟨(p5 z v7.2),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l5 ⟨(p5 z v7.2),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l5 ⟨(p5 z v7.2),⟨(z6 z v7.1),(y0 z v3.1)⟩⟩)
       ·rcases h.2 with v8|v8
        ·exact(_l6 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
        ·rcases v8 with v9|v9
         ·exact(_l6 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
         ·exact(_l6 ⟨(z5 z v7.2),⟨(w1 z v7.1),(y0 z v3.1)⟩⟩)
theorem lQS(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dIp z:=by
 have h:=band.cdS rfl
 rcases h with v1|v1
 ·exact(_r2 (Or.inr (S7 z v1)))
 ·rcases v1 with v2|v2
  ·exact(_l2 (D6 z v2))
  ·rcases v2 with v3|v3
   ·exact(Or.inl (D0 z v3))
   ·exact(UO (D7 z v3.1))
theorem lQT(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):je2 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(p2 z v2.1),(y7 z v2.2.1)⟩,⟨(y3 z v2.1),⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(z8 z v3.1),⟨(y7 z v3.2),(w3 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(p3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(p4 z v5.2.1),(y6 z v5.1)⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQU(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gcZ z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact(_r8 (Or.inr (w9 z v1)))
 ·rcases v1 with v2|v2
  ·exact(_l5 ⟨(z8 z v2.1),(w3 z v2.1)⟩)
  ·rcases v2 with v3|v3
   ·exact(_l4 ⟨(H8 z v3.1),(y5 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l7 (H9 z v4.1))
    ·rcases v4 with v5|v5
     ·exact(_l6 ⟨(w8 z v5.1),(z9 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l8 (L0 z v6.1))
      ·rcases v6 with v7|v7
       ·exact(_l3 ⟨(y2 z v7.1),(z0 z v7.1)⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact(UO (z2 z v9))
         ·exact(Or.inl (p0 z v9))
        ·exact(_l2 (p1 z v8))
theorem lQd(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):je3 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO (j7 z v5.2.2.1))
     ·exact(Or.inl (y4 z v5))
theorem lQe(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):je4 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO (y6 z v5.1))
     ·exact(Or.inl (y4 z v5))
theorem lQf(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):je5 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(p4 z v5.2.1),⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQg(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):eDM z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨(z1 z v1.2.1),⟨(z7 z v1.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨(y7 z v2.2.1),(y3 z v2.1)⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO (j7 z v5.2.2.1))
     ·exact(Or.inl (y4 z v5))
theorem lQh(z:iW)(band:LN 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):je6 z:=by
 have h:=band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact(Or.inl (D4 z v1))
  ·exact(Or.inl (D4 z v1))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact(_r2 ⟨(H4 z v1.1),(Q0 z v2)⟩)
   ·exact(_r2 ⟨(H4 z v1.1),(Q0 z v2)⟩)
  ·rcases h.2 with v3|v3
   ·exact(UO ⟨(H4 z v1.1),(G3 z v2)⟩)
   ·exact(UO ⟨(H4 z v1.1),(G3 z v2)⟩)
theorem frt(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):a5Y z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact(_l3 ⟨⟨(z1 z v1.2.1),(y3 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l2 ⟨⟨(H7 z v2.2.1),(y5 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(L1 z v3.2),(z9 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l5 ⟨(L2 z v4.2.2),(L3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(Or.inl ⟨(j4 z v5.2.2),(L4 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l4 ⟨(j4 z v6.2.2),(y6 z v6.1)⟩)
      ·exact(_r4 (_r2 (w7 z v6)))
theorem fru(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bIa z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y1 z v1.2.2.2.1)⟩,⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(j9 z v2.2.1),(z0 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(H0 z v4.2.1),⟨(S3 z v4.2.2),(j8 z v4.1)⟩⟩)
    ·exact(_l2 (w7 z v4))
theorem hKD(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gc0 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact(Or.inl ⟨⟨(z1 z v1.2.1),(y1 z v1.2.2.2.1)⟩,⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(UO ⟨⟨(j9 z v2.2.1),(z0 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 ⟨(h0 z v3.2),(z6 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(H0 z v4.2.1),(j8 z v4.1)⟩)
    ·exact(_l2 (w7 z v4))
theorem lQi(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dIq z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQj(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):je7 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),⟨(y0 z v1.2.2.1),(y9 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨⟨(y7 z v2.2.1),(y3 z v2.1)⟩,⟨(y1 z v2.2.2.2),(y0 z v2.2.2.1)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 (w4 z v4.2.2))
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQk(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gc1 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨(z1 z v1.2.1),⟨(z7 z v1.1),(y1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨(y7 z v2.2.1),⟨(y3 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO ⟨(j7 z v5.2.2.1),(y6 z v5.1)⟩)
     ·exact(Or.inl (y4 z v5))
theorem lQl(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):je8 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact(_l2 ⟨⟨(z1 z v1.2.1),(z7 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l4 ⟨(y7 z v2.2.1),⟨(y3 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(_r4 (Or.inr ⟨(y7 z v3.2),(w3 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact(_l3 ⟨(z2 z v4.2.1),(w4 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact(UO (y6 z v5.1))
     ·exact(Or.inl (y4 z v5))
theorem lQm(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):gc2 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact(_l3 ⟨⟨(z1 z v1.2.1),(y3 z v1.1)⟩,⟨(y1 z v1.2.2.2.1),(y9 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact(_l2 ⟨(H7 z v2.2.1),⟨(y5 z v2.1),(y1 z v2.2.2.2)⟩⟩)
  ·rcases v2 with v3|v3
   ·exact(UO ⟨(L1 z v3.2),(z9 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact(_l5 ⟨(L2 z v4.2.2),(L3 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact(Or.inl ⟨(j4 z v5.2.2),(L4 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact(_l4 ⟨(j4 z v6.2.2),(y6 z v6.1)⟩)
      ·exact(_r4 (_r2 (w7 z v6)))
theorem aQU(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aS6 z:=by
 rcases band.stair32x77 rfl with h|⟨h,_⟩
 ·exact Or.inl (by change ((-7040)+(z.x15+(-2)*z.x19))<=0;linear_combination h)
 ·exact Or.inr ((by change ((-36793)+(256*z.joint+((-129)*z.x15+258*z.x19)))<=0;linear_combination h))
theorem NT(z:iW)(h:1000000*z.x1+2282276*z.x4+1140995*z.x5-1098913*z.x6-99221*z.x27<287865304889):QC z:=by
 change ((-287865304889)+(1000000*z.x1+((-99221)*z.x27+(2282276*z.x4+(1140995*z.x5+(-1098913)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem ad7(z:iW)(h:1000000*z.x1+2355321*z.x4+1177491*z.x5-1093916*z.x6-82106*z.x27<294074000000):ad2 z:=by
 change ((-294074000000)+(1000000*z.x1+((-82106)*z.x27+(2355321*z.x4+(1177491*z.x5+(-1093916)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem auK(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):auo z:=by
 rcases(band.quad76 rfl).2.1 with h|⟨d,h|⟨e,h|h⟩⟩|⟨d,h|h⟩
 ·exact(.inl (by change ((-6291456)+(3840*z.joint+((-813)*z.x15+1626*z.x19)))<=0;linear_combination (1:ℚ)*h))
 ·exact(.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.x15+(-2)*z.x19))<=0;linear_combination (1:ℚ)*h)⟩))
 ·exact(.inr (.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d.symm),(by change (8192+((-1)*z.x15+2*z.x19))<=0;linear_combination (1:ℚ)*e),(by change ((-4194304)+(3072*z.joint+((-786)*z.x15+1572*z.x19)))<=0;linear_combination (1:ℚ)*h)⟩)))
 ·exact(.inr (.inr (.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d.symm),(by change (29184+((-1)*z.x15+2*z.x19))<=0;linear_combination (1:ℚ)*h)⟩))))
 ·exact(.inr (.inr (.inr (.inr (.inl ⟨(by change (8192+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d),(by change ((-4194304)+(2816*z.joint+((-790)*z.x15+1580*z.x19)))<=0;linear_combination (1:ℚ)*h)⟩)))))
 · have h:=h.1
   exact(.inr (.inr (.inr (.inr (.inr ⟨(by change (8192+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d),(by change (17408+((-1)*z.x15+2*z.x19))<=0;linear_combination (1:ℚ)*h)⟩)))))
set_option maxHeartbeats 2000000 in
theorem bcL(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):a84 z:=by
 rcases(band.quad76 rfl).2.1 with h|⟨d,h|⟨e,h|h⟩⟩|⟨d,h|h⟩
 ·exact(.inl (by change ((-6291456)+(3840*z.joint+((-813)*z.x15+1626*z.x19)))<=0;linear_combination (1:ℚ)*h))
 ·exact(.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.x15+(-2)*z.x19))<=0;linear_combination (1:ℚ)*h)⟩))
 ·exact(.inr (.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d.symm),(by change (8192+((-1)*z.x15+2*z.x19))<=0;linear_combination (1:ℚ)*e),(by change ((-4194304)+(3072*z.joint+((-786)*z.x15+1572*z.x19)))<=0;linear_combination (1:ℚ)*h)⟩)))
 ·exact(.inr (.inr (.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d.symm),(by change (29184+((-1)*z.x15+2*z.x19))<=0;linear_combination (1:ℚ)*h)⟩))))
 ·exact(.inr (.inr (.inr (.inr (.inl ⟨(by change (8192+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d),(by change ((-4194304)+(2816*z.joint+((-790)*z.x15+1580*z.x19)))<=0;linear_combination (1:ℚ)*h)⟩)))))
 · right;right;right;right;right
   rcases h with ⟨h,hx|hx⟩
   ·left;refine⟨?_,?_,?_⟩
    ·change (8192+((-1)*z.x15+2*z.x18))<=0;linarith only[d]
    ·change (17408+((-1)*z.x15+2*z.x19))<=0;linarith only[h]
    ·change (22016+((-1)*z.x15+2*z.x19))<=0;linarith only[hx]
   ·right;refine⟨?_,?_,?_⟩
    ·change (8192+((-1)*z.x15+2*z.x18))<=0;linarith only[d]
    ·change (17408+((-1)*z.x15+2*z.x19))<=0;linarith only[h]
    ·change (16384+((-1)*z.x15+2*z.x18))<=0;linarith only[hx]
theorem aJK(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aIP z:=by
 rcases(band.stair64x76 rfl).1 with h|h
 ·exact(.inl (by change ((-2304)+(z.x15+(-2)*z.x19))<=0;linear_combination (1:ℚ)*h))
 ·exact(.inr (by change ((-18237)+(512*z.joint+((-257)*z.x15+514*z.x19)))<=0;linear_combination (1:ℚ)*h))
theorem aF7(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aE9 z:=by
 rcases(band.quad76 rfl).2.2 with h|h|⟨d,h|⟨g,h⟩⟩|⟨d,h|h⟩|⟨d,h|h|⟨e,h|h|h⟩⟩
 ·exact(.inl (by change ((-4194304)+(5888*z.joint+((-1838)*z.x15+3676*z.x19)))<=0;linear_combination (1:ℚ)*h))
 ·exact(.inr (.inl (by change ((-2048)+(z.x15+(-2)*z.x19))<=0;linear_combination (1:ℚ)*h)))
 ·exact(.inr (.inr (.inl ⟨(by change ((-2048)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*d),(by change (2048+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d.symm),(by change (6400+((-1)*z.x15+2*z.x19))<=0;linear_combination (1:ℚ)*h)⟩)))
 ·exact(.inr (.inr (.inr (.inl ⟨(by change ((-2048)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*d),(by change (2048+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d.symm),(by change (6144+((-1)*z.x15+2*z.x19))<=0;linear_combination (1:ℚ)*g.symm),(by change ((-6144)+(z.x15+(-2)*z.x19))<=0;linear_combination (1:ℚ)*g),(by change ((-2790)+z.joint)<=0;linear_combination (1:ℚ)*h)⟩))))
 ·exact(.inr (.inr (.inr (.inr (.inl ⟨(by change (4096+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*d),(by change ((-5376)+(z.x15+(-2)*z.x19))<=0;linear_combination (1:ℚ)*h)⟩)))))
 ·exact(.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change (4096+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*d),(by change (5632+((-1)*z.x15+2*z.x19))<=0;linear_combination (1:ℚ)*h)⟩))))))
 ·exact(.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change (4352+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*d),(by change ((-6291456)+(3840*z.joint+((-813)*z.x15+1626*z.x19)))<=0;linear_combination (1:ℚ)*h)⟩)))))))
 ·exact(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by change (16384+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*h)))))))))
 ·exact(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change ((-8192)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*e),(by change (8192+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*e.symm),(by change ((-9216)+(z.x15+(-2)*z.x19))<=0;linear_combination (1:ℚ)*h)⟩)))))))))
 ·exact(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change ((-8192)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*e),(by change (8192+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*e.symm),(by change (15872+((-1)*z.x15+2*z.x19))<=0;linear_combination (1:ℚ)*h)⟩))))))))))
 ·exact(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨(by change ((-8192)+(z.x15+(-2)*z.x18))<=0;linear_combination (1:ℚ)*e),(by change (8192+((-1)*z.x15+2*z.x18))<=0;linear_combination (1:ℚ)*e.symm),(by change ((-4088320)+(2816*z.joint+((-790)*z.x15+1580*z.x19)))<=0;linear_combination (1:ℚ)*h)⟩))))))))))
theorem bhY(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bdH z:=by
 rcases lt_trichotomy (z.x15-2*z.x19) 512 with h|h|h
 ·left;change ((-512)+(z.x15+(-2)*z.x19))<0;linear_combination h
 ·right;right;change ((-64)+z.joint)<=0;linear_combination (band.envelope128 rfl).1 h
 ·right;left;change (512+((-1)*z.x15+2*z.x19))<0;linear_combination h
theorem aDJ(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aFa z:=by
 rcases band.stair32x77 rfl with h|⟨_,h|h⟩
 ·left;change ((-12288)+(z.x15+(-2)*z.x19))<=0;linarith only[h]
 ·left;change ((-12288)+(z.x15+(-2)*z.x19))<=0;linear_combination h
 ·right;change ((-33826)+(256*z.joint+((-129)*z.x15+258*z.x19)))<=0;linear_combination h
theorem eoA(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dEb z:=by
 rcases band.twin32 rfl with h|h|h|h
 ·left;change ((-18688)+(z.x15+(-2)*z.x19))<=0;linear_combination h
 ·right;left;change (23936+((-1)*z.x15+2*z.x19))<=0;linear_combination h
 ·right;right;left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))<=0;linear_combination h
 ·right;right;right;change ((-8388608)+(1152*z.joint+((-164)*z.x15+328*z.x19)))<=0;linear_combination h
theorem jWG(z:iW)(h:1640000<150*z.db+209*z.dt+90*z.x4+183*z.ix):aZx z:=by
 change 1640000+((-150)*z.db+((-209)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem jd7(z:iW)(h:1640000<150*z.db+187*z.dt+90*z.x4+183*z.ix):ety z:=by
 change 1640000+((-150)*z.db+((-187)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem cs8(z:iW)(h:10000000000*z.x1+22495389151*z.x4+11246434167*z.x5-10897119515*z.x6-1038770340*z.x27<2864771466851823):iJD z:=by
 change ((-2864771466851823)+((10000000000*z.x1)+(((-1038770340)*z.x27)+((22495389151*z.x4)+((11246434167*z.x5)+((-10897119515)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem cbF(z:iW)(h:10000000000*z.x1+21717438114*z.x4+10857219896*z.x5-10632218325*z.x6-1183803623*z.x27<2827672250839610):iJE z:=by
 change ((-2827672250839610)+((10000000000*z.x1)+(((-1183803623)*z.x27)+((21717438114*z.x4)+((10857219896*z.x5)+((-10632218325)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem dw2(z:iW)(h:10000000000*z.x1+21599000954*z.x4+10797971822*z.x5-10706072649*z.x6-1208963402*z.x27<2821928137547275):iJF z:=by
 change ((-2821928137547275)+((10000000000*z.x1)+(((-1208963402)*z.x27)+((21599000954*z.x4)+((10797971822*z.x5)+((-10706072649)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem irj(z:iW)(h:10000000000*z.x1+22717846530*z.x4+11357723139*z.x5-10918747538*z.x6-997281687*z.x27<2876833306775149):iJG z:=by
 change ((-2876833306775149)+((10000000000*z.x1)+(((-997281687)*z.x27)+((22717846530*z.x4)+((11357723139*z.x5)+((-10918747538)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem irk(z:iW)(h:10000000000*z.x1+23306997069*z.x4+11652427132*z.x5-11164245188*z.x6-910702535*z.x27<2905247204545030):iJH z:=by
 change ((-2905247204545030)+((10000000000*z.x1)+(((-910702535)*z.x27)+((23306997069*z.x4)+((11652427132*z.x5)+((-11164245188)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem a8P(z:iW)(h:10000000000*z.x1+22944587252*z.x4+11471152239*z.x5-11814834638*z.x6-955120296*z.x27<2889909166264155):iJI z:=by
 change ((-2889909166264155)+((10000000000*z.x1)+(((-955120296)*z.x27)+((22944587252*z.x4)+((11471152239*z.x5)+((-11814834638)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem fIU(z:iW)(h:10000000000*z.x1+22875290228*z.x4+11436508793*z.x5-10887592326*z.x6-948449367*z.x27<2892422686318839):iJJ z:=by
 change ((-2892422686318839)+((10000000000*z.x1)+(((-948449367)*z.x27)+((22875290228*z.x4)+((11436508793*z.x5)+((-10887592326)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem cbG(z:iW)(h:10000000000*z.x1+22942470997*z.x4+11470099399*z.x5-10952439546*z.x6-955141136*z.x27<2889901176972169):iJK z:=by
 change ((-2889901176972169)+((10000000000*z.x1)+(((-955141136)*z.x27)+((22942470997*z.x4)+((11470099399*z.x5)+((-10952439546)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem fIV(z:iW)(h:10000000000*z.x1+22930607267*z.x4+11464163865*z.x5-10950274254*z.x6-957321446*z.x27<2889203149960363):iJL z:=by
 change ((-2889203149960363)+((10000000000*z.x1)+(((-957321446)*z.x27)+((22930607267*z.x4)+((11464163865*z.x5)+((-10950274254)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem irl(z:iW)(h:10000000000*z.x1+22924173411*z.x4+11460943321*z.x5-11639164033*z.x6-958561619*z.x27<2888807475053811):iJM z:=by
 change ((-2888807475053811)+((10000000000*z.x1)+(((-958561619)*z.x27)+((22924173411*z.x4)+((11460943321*z.x5)+((-11639164033)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem eoj(z:iW)(h:10000000000*z.x1+23380852263*z.x4+11689368399*z.x5-11610818743*z.x6-900927837*z.x27<2908862078434779):iJN z:=by
 change ((-2908862078434779)+((10000000000*z.x1)+(((-900927837)*z.x27)+((23380852263*z.x4)+((11689368399*z.x5)+((-11610818743)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem bFU(z:iW)(h:10000000000*z.x1+22953260936*z.x4+11475496631*z.x5-11045649783*z.x6-953248277*z.x27<2890509400896012):iJO z:=by
 change ((-2890509400896012)+((10000000000*z.x1)+(((-953248277)*z.x27)+((22953260936*z.x4)+((11475496631*z.x5)+((-11045649783)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem cs9(z:iW)(h:10000000000*z.x1+22956995178*z.x4+11477362217*z.x5-11101025204*z.x6-952761753*z.x27<2890666644221810):iJP z:=by
 change ((-2890666644221810)+((10000000000*z.x1)+(((-952761753)*z.x27)+((22956995178*z.x4)+((11477362217*z.x5)+((-11101025204)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem imm(z:iW):-79384042050+653902*z.aln+241706*z.x1+21258*z.back+20311*z.x4-454018*z.x5-367248*z.x6-270827*z.db-1129035*z.dt-262966*z.du-783720*z.ix+612511*z.j<=ucl.aNx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j z.aln:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;linarith only[le_max_left (0:ℚ) (z.x5-z.j),le_max_left (0:ℚ) z.x6,le_max_left (0:ℚ) z.aln]
theorem cPx(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.aNx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j z.aln-8100000*z.l+12000000*z.g<=0):iJm z:=by
 change ((-426026070050)+((41258*z.back)+((20000*z.lI)+(((-8270827)*z.db)+(((-10809035)*z.dt)+(((-1382966)*z.du)+((12000000*z.g)+(((-9183720)*z.ix)+(((-4907239)*z.j)+(((-8100000)*z.l)+((653902*z.aln)+((1341706*z.x1)+((3883561*z.x4)+((958982*z.x5)+((-1703998)*z.x6)))))))))))))))<=0
 linarith only[h,imm z]
theorem imn(z:iW):-84646032471+721765*z.aln+255684*z.x1+23263*z.back+13481*z.x4-515447*z.x5-391907*z.x6-278740*z.db-1209053*z.dt-278948*z.du-867479*z.ix+680137*z.j<=ucl.aNx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j z.aln:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;linarith only[le_max_left (0:ℚ) (z.x5-z.j),le_max_left (0:ℚ) z.x6,le_max_left (0:ℚ) z.aln]
theorem bOg(z:iW)(h:-346642028000+1100000*z.x1+20000*(z.back+z.lI)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.aNx z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j z.aln-8100000*z.l+12000000*z.g<=0):iJn z:=by
 change ((-431288060471)+((43263*z.back)+((20000*z.lI)+(((-8278740)*z.db)+(((-10889053)*z.dt)+(((-1398948)*z.du)+((12000000*z.g)+(((-9267479)*z.ix)+(((-4839613)*z.j)+(((-8100000)*z.l)+((721765*z.aln)+((1355684*z.x1)+((3876731*z.x4)+((897553*z.x5)+((-1728657)*z.x6)))))))))))))))<=0
 linarith only[h,imn z]
theorem bcx(z:iW)(h:0<=1126429950107264-3503538800*z.x1-99921360*(z.back+14*z.aln)-1729438377*z.x4-2868127840*z.x5+4375527543*z.x6-9020027000*z.db-3590877760*z.dt+3603460160*z.du-7993708800*z.ix-17109353017*z.j-12200000000*z.l+20840000000*z.g):iJj z:=by
 change ((-1126429950107264)+((99921360*z.back)+((9020027000*z.db)+((3590877760*z.dt)+(((-3603460160)*z.du)+(((-20840000000)*z.g)+((7993708800*z.ix)+((17109353017*z.j)+((12200000000*z.l)+((1398899040*z.aln)+((3503538800*z.x1)+((1729438377*z.x4)+((2868127840*z.x5)+((-4375527543)*z.x6))))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem bd4(z:iW)(h:1640000<144*z.db+187*z.dt+90*z.x4+183*z.ix):iQK z:=by
 change (1640000+(((-144)*z.db)+(((-187)*z.dt)+(((-183)*z.ix)+((-90)*z.x4)))))<0
 linarith only[h]
theorem cdQ(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):fRL z:=by
 rcases band.cdQ rfl with h|h|h|h
 ·left;change ((-21119)+((1*z.x15)+((-2)*z.x19)))<=0;linarith only[h]
 ·right;left;change (31744+(((-1)*z.x15)+(2*z.x19)))<=0;linarith only[h]
 ·right;right;left;change (8192+(((-1)*z.x15)+(2*z.x18)))<=0;linarith only[h]
 ·right;right;right;change ((-262144)+((64*z.joint)+(((-17)*z.x15)+(34*z.x19))))<=0;linarith only[h]
theorem dDg(z:iW)(band:LN 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cQ3 z:=by
 rcases band.joint16 rfl with h|⟨a,b|b⟩
 ·left;change (31000+(((-1)*z.x15)+(2*z.x19)))<=0;linarith only[h]
 ·right;left;constructor
  ·change ((-2097152)+((320*z.joint)+(((-133)*z.x15)+(266*z.x19))))<=0;linarith only[a]
  ·change ((-12032)+((1*z.x15)+((-2)*z.x19)))<=0;linarith only[b]
 ·right;right;constructor
  ·change ((-2097152)+((320*z.joint)+(((-133)*z.x15)+(266*z.x19))))<=0;linarith only[a]
  ·change ((-2097152)+((576*z.joint)+(((-265)*z.x15)+(530*z.x19))))<=0;linarith only[b]
theorem aPf(z:iW)(h:1640000<147*z.db+187*z.dt+90*z.x4+183*z.ix):bzt z:=by
 change 1640000+((-147)*z.db+((-187)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem i1g(z:iW)(hd:0<=z.db)(h:1640000<147*z.db+187*z.dt+90*z.x4+183*z.ix):ety z:=by
 apply jd7 z
 linarith only[hd,h]
theorem ana(z:iW)(hd:0<=z.db)(ht:0<=z.dt)(h:1640000<147*z.db+187*z.dt+90*z.x4+183*z.ix):aZx z:=by
 apply jWG z
 linarith only[hd,ht,h]
theorem ahl(z:iW)(hd:0<=z.db)(ht:0<=z.dt)(h:1640000<147*z.db+187*z.dt+90*z.x4+183*z.ix):gAQ z:=by
 apply ugD z
 linarith only[hd,ht,h]
theorem aZP(z:iW)(hd:0<=z.db)(ht:0<=z.dt)(h:1640000<147*z.db+187*z.dt+90*z.x4+183*z.ix):b3k z:=by
 change 1640000+((-150)*z.db+((-228)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linarith only[hd,ht,h]
theorem a2x(z:iW)(band:LN 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aZY z:=by
 rcases band.half1024x77 rfl with h|⟨h,c⟩
 ·left;change 6144+((-1)*z.x15+2*z.x19)<=0;linarith only[h]
 ·right;constructor
  ·change (-267)+z.joint<=0;linarith only[h]
  ·exact c
theorem byS(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bt6 z:=by
 rcases band.mid128x77 rfl with h|h|h
 ·left;change -6144+(z.x15+(-2)*z.x19)<=0;linarith only[h]
 ·right;left;change 8192+((-1)*z.x15+2*z.x19)<=0;linarith only[h]
 ·right;right;change 2480+(2*z.joint+((-1)*z.x15+2*z.x19))<=0;linarith only[h]
theorem aIz(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):aND z:=by
 rcases band.aSX rfl with h|h|h|h
 ·left;change -16384+(z.x15+(-2)*z.x19)<=0;linarith only[h]
 ·right;left;change 28672+((-1)*z.x15+2*z.x19)<=0;linarith only[h]
 ·right;right;left;change -262144+(64*z.joint+((-17)*z.x15+34*z.x19))<=0;linarith only[h]
 ·right;right;right;change 8192+((-1)*z.x15+2*z.x18)<=0;linarith only[h]
set_option maxHeartbeats 3800000 in
theorem bsr(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bnL z:=by
 rcases band.contour32x77 rfl with h|h|h|h|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,i,k⟩|⟨h,i,k⟩
 ·left;change ((-16384)+(z.x15+(-2)*z.x19))<=0;linarith only[h]
 ·right;left;change (28672+((-1)*z.x15+2*z.x19))<=0;linarith only[h]
 ·right;right;left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))<=0;linarith only[h]
 ·right;right;right;left;change ((-6971392)+(1152*z.joint+((-173)*z.x15+346*z.x19)))<=0;linarith only[h]
 ·right;right;right;right;left;refine⟨?_,?_⟩
  ·change (23296+((-1)*z.x15+2*z.x19))<=0;linarith only[h]
  ·change ((-49151)+(7*z.joint+((-1)*z.x15+2*z.x19)))<=0;linarith only[k]
 ·right;right;right;right;right;left;refine⟨?_,?_,?_⟩
  ·change ((-16384)+(z.x15+(-2)*z.x18))<=0;linarith only[h]
  ·change (16384+((-1)*z.x15+2*z.x18))<=0;linarith only[h]
  ·change (15360+(z.joint+((-1)*z.x15+2*z.x19)))<=0;linarith only[k]
 ·right;right;right;right;right;right;left;refine⟨?_,?_,?_⟩
  ·change ((-24576)+(z.x15+(-2)*z.x18))<=0;linarith only[h]
  ·change (24576+((-1)*z.x15+2*z.x18))<=0;linarith only[h]
  ·change ((-73727)+(9*z.joint+((-1)*z.x15+2*z.x19)))<=0;linarith only[k]
 ·right;right;right;right;right;right;right;left;refine⟨?_,?_,?_,?_⟩
  ·change ((-8192)+(z.x15+(-2)*z.x18))<=0;linarith only[h]
  ·change (8192+((-1)*z.x15+2*z.x18))<=0;linarith only[h]
  ·change ((-23167)+(z.x15+(-2)*z.x19))<=0;linarith only[i]
  ·change ((-10091520)+(1408*z.joint+((-183)*z.x15+366*z.x19)))<=0;linarith only[k]
 ·right;right;right;right;right;right;right;right;refine⟨?_,?_,?_,?_⟩
  ·change ((-8192)+(z.x15+(-2)*z.x18))<=0;linarith only[h]
  ·change (8192+((-1)*z.x15+2*z.x18))<=0;linarith only[h]
  ·change (23168+((-1)*z.x15+2*z.x19))<=0;linarith only[i]
  ·change ((-8130560)+(1152*z.joint+((-164)*z.x15+328*z.x19)))<=0;linarith only[k]
set_option maxHeartbeats 2000000 in
def fSd:R:=q (a (k (-6144)) (a (m 1 (v 23)) (m (-2) (v 27))))
def iJs(z:iW):Prop:=iV (coords z) fSd
def fSe:R:=q (a (k 7680) (a (m (-1) (v 23)) (m 2 (v 27))))
def iJt(z:iW):Prop:=iV (coords z) fSe
def fSf:R:=q (a (k (-4096)) (a (m 1 (v 23)) (m (-2) (v 26))))
def iJu(z:iW):Prop:=iV (coords z) fSf
def fSg:R:=q (a (k 5120) (a (m (-1) (v 23)) (m 2 (v 26))))
def iJv(z:iW):Prop:=iV (coords z) fSg
def fSh:R:=q (a (k (-1899)) (m 1 (v 11)))
def iJw(z:iW):Prop:=iV (coords z) fSh
def fSm:R:=q (a (k 30720) (a (m (-1) (v 23)) (m 2 (v 27))))
def iJB(z:iW):Prop:=iV (coords z) fSm
def fSk:R:=q (a (k (-8192)) (a (m 1 (v 23)) (m (-2) (v 26))))
def iJz(z:iW):Prop:=iV (coords z) fSk
def fSl:R:=q (a (k 8192) (a (m (-1) (v 23)) (m 2 (v 26))))
def iJA(z:iW):Prop:=iV (coords z) fSl
def fSi:R:=q (a (k (-24576)) (a (m 1 (v 23)) (m (-2) (v 26))))
def iJx(z:iW):Prop:=iV (coords z) fSi
def fSj:R:=q (a (k 24576) (a (m (-1) (v 23)) (m 2 (v 26))))
def iJy(z:iW):Prop:=iV (coords z) fSj
def erG:R:=q (a (k (-57343)) (a (m 7 (v 11)) (a (m (-1) (v 23)) (m 2 (v 27)))))
def fRN(z:iW):Prop:=iV (coords z) erG
def iJU:R:=q (a (k 32768) (a (m (-1) (v 23)) (m 2 (v 26))))
def iJC(z:iW):Prop:=iV (coords z) iJU
def fRM(z:iW):Prop:=iJs z\/iJt z\/iJu z\/iJv z\/iJw z
theorem cTC(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):fRM z:=by
 rcases band.cTC rfl with h|h|h|h|h
 ·left;change ((-6144)+((1*z.x15)+((-2)*z.x19)))<=0;linarith only[h]
 ·right;left;change (7680+(((-1)*z.x15)+(2*z.x19)))<=0;linarith only[h]
 ·right;right;left;change ((-4096)+((1*z.x15)+((-2)*z.x18)))<=0;linarith only[h]
 ·right;right;right;left;change (5120+(((-1)*z.x15)+(2*z.x18)))<=0;linarith only[h]
 ·right;right;right;right;change ((-1899)+(1*z.joint))<=0;linarith only[h]
def fRO(z:iW):Prop:=fWT z\/iJB z\/iJC z\/cW8 z\/(iJz z/\iJA z/\fRN z)\/(iJx z/\iJy z/\fRN z)\/(cW9 z/\cXa z/\cXb z)
set_option maxHeartbeats 2500000 in
theorem i45(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr)(d:ℚ)
 (cap:((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\24576<(z.x15-2*z.x19)))->15744<(z.x15-2*z.x19)->((z.x15-2*z.x19)<28672\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\(z.x15-2*z.x19)<30720))->(704*z.joint<=2097152+203*(z.x15-2*z.x19)\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\64*z.joint<=262144+17*(z.x15-2*z.x19)))\/7168<=d)
 (LS:z.JB<=16*((z.x18-z.x19)/2)+2*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))
 (gs:4*z.sr<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (ms:2*z.mix<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d)+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (neg:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):fRO z:=by
 rcases le_or_gt (z.x15-2*z.x19) 24576 with h|lo
 ·left;change ((-24576)+(z.x15+(-2)*z.x19))<=0;linarith only[h]
 right
 rcases le_or_gt 30720 (z.x15-2*z.x19) with h|hi
 ·left;change (30720+((-1)*z.x15+2*z.x19))<=0;linarith only[h]
 right
 have C1 (he:(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384):cW8 z\/(cW9 z/\cXa z/\cXb z):=by
  rcases cap (.inr ⟨he,lo⟩) (by linarith only[lo]) (.inr ⟨he,hi⟩) with h|h
  ·left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))<=0;rcases h with h|⟨_,h⟩<;>linarith only[h,hi]
  rw [max_eq_left neg.le] at gs ms
  right
  refine⟨?_,?_,?_⟩
  ·change (14336+(z.JB+((-2)*z.x15+((-4)*z.x18+8*z.x19))))<=0;linarith only[LS,h]
  ·change (35840+(2*z.mix+((-5)*z.x15+((-4)*z.x18+14*z.x19))))<=0;linarith only[ms,h]
  ·change (150528+(4*z.sr+((-21)*z.x15+((-42)*z.x18+84*z.x19))))<=0;linarith only[gs,h]
 rcases band.cTR rfl with h|h|h|h|⟨e,h⟩|⟨e,h⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
 ·linarith only[h,lo]
 ·linarith only[h,hi]
 ·left;change (32768+(((-1)*z.x15)+(2*z.x18)))<=0;linarith only[h]
 ·right;left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))<=0;linarith only[h]
 ·right;right;left;refine⟨?_,?_,?_⟩
  ·change ((-8192)+((1*z.x15)+((-2)*z.x18)))<=0;linarith only[e,h]
  ·change (8192+(((-1)*z.x15)+(2*z.x18)))<=0;linarith only[e,h]
  ·change ((-57343)+((7*z.joint)+(((-1)*z.x15)+(2*z.x19))))<=0;linarith only[e,h]
 ·right;right;right;left;refine⟨?_,?_,?_⟩
  ·change ((-24576)+((1*z.x15)+((-2)*z.x18)))<=0;linarith only[e,h]
  ·change (24576+(((-1)*z.x15)+(2*z.x18)))<=0;linarith only[e,h]
  ·change ((-57343)+((7*z.joint)+(((-1)*z.x15)+(2*z.x19))))<=0;linarith only[e,h]
 ·rcases C1 e with a|a
  ·exact .inr (.inl a)
  ·exact .inr (.inr (.inr (.inr a)))
 ·rcases C1 e with a|a
  ·exact .inr (.inl a)
  ·exact .inr (.inr (.inr (.inr a)))
 ·rcases C1 e with a|a
  ·exact .inr (.inl a)
  ·exact .inr (.inr (.inr (.inr a)))
theorem i44(z:iW)(d:ℚ)
 (cap:((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\24576<(z.x15-2*z.x19)))->15744<(z.x15-2*z.x19)->((z.x15-2*z.x19)<28672\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\(z.x15-2*z.x19)<30720))->(704*z.joint<=2097152+203*(z.x15-2*z.x19)\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\64*z.joint<=262144+17*(z.x15-2*z.x19)))\/7168<=d)
 (LS:z.JB<=16*((z.x18-z.x19)/2)+2*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))
 (gs:4*z.sr<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (ms:2*z.mix<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d)+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (neg:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):gfo z:=by
 rcases le_or_gt (z.x15-2*z.x19) 16384 with h|lo
 ·left;change ((-16384)+(z.x15+(-2)*z.x19))<=0;linarith only[h]
 right
 rcases le_or_gt 28672 (z.x15-2*z.x19) with h|hi
 ·left;change (28672+((-1)*z.x15+2*z.x19))<=0;linarith only[h]
 right
 rcases lt_trichotomy (z.x15-2*z.x19) (4*((z.x18-z.x19)/2)+8192) with h|he|h
 ·right;left;change ((-8192)+(z.x15+(-2)*z.x18))<0;linarith only[h]
 ·rcases cap (.inl he) (by linarith only[lo]) (.inl hi) with (h|⟨jR,_⟩)|h
  ·left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))<=0;linarith only[h,hi]
  ·linarith only[he,jR]
  rw [max_eq_left neg.le] at gs ms
  right;right;right
  refine⟨?_,?_,?_⟩
  ·change (14336+(z.JB+((-2)*z.x15+((-4)*z.x18+8*z.x19))))<=0;linarith only[LS,h]
  ·change (35840+(2*z.mix+((-5)*z.x15+((-4)*z.x18+14*z.x19))))<=0;linarith only[ms,h]
  ·change (150528+(4*z.sr+((-21)*z.x15+((-42)*z.x18+84*z.x19))))<=0;linarith only[gs,h]
 ·right;right;left;change (8192+((-1)*z.x15+2*z.x18))<0;linarith only[h]
theorem fF7(z:iW)(d:ℚ)
 (cap:((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\24576<(z.x15-2*z.x19)))->15744<(z.x15-2*z.x19)->((z.x15-2*z.x19)<28672\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\(z.x15-2*z.x19)<30720))->(704*z.joint<=2097152+203*(z.x15-2*z.x19)\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\64*z.joint<=262144+17*(z.x15-2*z.x19)))\/7168<=d)
 (LS:z.JB<=16*((z.x18-z.x19)/2)+2*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))
 (gs:4*z.sr<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (ms:2*z.mix<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d)+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (neg:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):euK z:=by
 rcases le_or_gt (z.x15-2*z.x19) 15744 with h|lo
 ·left;change ((-15744)+(z.x15+(-2)*z.x19))<=0;linarith only[h]
 right
 rcases le_or_gt 28672 (z.x15-2*z.x19) with h|hi
 ·left;change (28672+((-1)*z.x15+2*z.x19))<=0;linarith only[h]
 right
 rcases lt_trichotomy (z.x15-2*z.x19) (4*((z.x18-z.x19)/2)+8192) with h|he|h
 ·right;left;change ((-8192)+(z.x15+(-2)*z.x18))<0;linarith only[h]
 ·rcases cap (.inl he) lo (.inl hi) with (h|⟨jR,_⟩)|h
  ·left;change ((-2097152)+(704*z.joint+((-203)*z.x15+406*z.x19)))<=0;linarith only[h]
  ·linarith only[he,jR]
  rw [max_eq_left neg.le] at gs ms
  right;right;right
  refine⟨?_,?_,?_⟩
  ·change (14336+(z.JB+((-2)*z.x15+((-4)*z.x18+8*z.x19))))<=0;linarith only[LS,h]
  ·change (35840+(2*z.mix+((-5)*z.x15+((-4)*z.x18+14*z.x19))))<=0;linarith only[ms,h]
  ·change (150528+(4*z.sr+((-21)*z.x15+((-42)*z.x18+84*z.x19))))<=0;linarith only[gs,h]
 ·right;right;left;change (8192+((-1)*z.x15+2*z.x18))<0;linarith only[h]
theorem ijA(z:iW)(d:ℚ)
 (cap:((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\24576<(z.x15-2*z.x19)))->15744<(z.x15-2*z.x19)->((z.x15-2*z.x19)<28672\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\(z.x15-2*z.x19)<30720))->(704*z.joint<=2097152+203*(z.x15-2*z.x19)\/((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384/\64*z.joint<=262144+17*(z.x15-2*z.x19)))\/7168<=d)
 (LS:z.JB<=16*((z.x18-z.x19)/2)+2*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))
 (gs:4*z.sr<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (ms:2*z.mix<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d)+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (neg:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):fWU z:=by
 rcases le_or_gt (z.x15-2*z.x19) 24576 with h|lo
 ·left;change ((-24576)+(z.x15+(-2)*z.x19))<=0;linarith only[h]
 right
 rcases le_or_gt 28672 (z.x15-2*z.x19) with h|hi
 ·left;change (28672+((-1)*z.x15+2*z.x19))<=0;linarith only[h]
 right
 rcases lt_trichotomy (z.x15-2*z.x19) (4*((z.x18-z.x19)/2)+16384) with h|he|h
 ·right;left;change ((-16384)+(z.x15+(-2)*z.x18))<0;linarith only[h]
 ·rcases cap (.inr ⟨he,lo⟩) (by linarith only[lo]) (.inl hi) with h|h
  ·left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))<=0;rcases h with h|⟨_,h⟩<;>linarith only[h,hi]
  rw [max_eq_left neg.le] at gs ms
  right;right;right
  refine⟨?_,?_,?_⟩
  ·change (14336+(z.JB+((-2)*z.x15+((-4)*z.x18+8*z.x19))))<=0;linarith only[LS,h]
  ·change (35840+(2*z.mix+((-5)*z.x15+((-4)*z.x18+14*z.x19))))<=0;linarith only[ms,h]
  ·change (150528+(4*z.sr+((-21)*z.x15+((-42)*z.x18+84*z.x19))))<=0;linarith only[gs,h]
 ·right;right;left;change (16384+((-1)*z.x15+2*z.x18))<0;linarith only[h]
set_option maxHeartbeats 2000000 in
theorem iOF(z:iW)
 (cap:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0->(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192->16384<(z.x15-2*z.x19)->(z.x15-2*z.x19)<28672->64*z.joint<=262144+17*(z.x15-2*z.x19)\/2*z.sr+20480<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))
 (neg:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):fUX z:=by
 rcases le_or_gt (z.x15-2*z.x19) 16384 with h|lo
 ·left;change ((-16384)+(z.x15+(-2)*z.x19))<=0;linarith only[h]
 right
 rcases le_or_gt 28672 (z.x15-2*z.x19) with h|hi
 ·left;change (28672+((-1)*z.x15+2*z.x19))<=0;linarith only[h]
 right
 rcases lt_trichotomy (z.x15-2*z.x19) (4*((z.x18-z.x19)/2)+8192) with h|he|h
 ·right;left;change ((-8192)+(z.x15+(-2)*z.x18))<0;linarith only[h]
 ·rcases cap neg he lo hi with h|h
  ·left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))<=0;linarith only[h]
  right;right;right
  change (20480+(2*z.sr+((-5)*z.x15+((-4)*z.x18+14*z.x19))))<=0;linarith only[h]
 ·right;right;left;change (8192+((-1)*z.x15+2*z.x18))<0;linarith only[h]
theorem eoZ(z:iW)(h:0<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back):dAR z:=by
 change ((-350561233040)+(24642*z.back+(1111110*z.x1+(1177690*z.x4+(1216099*z.x5+(-1379501)*z.x6)))))<0
 have k: -3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6<=ucl.aft z.x1 z.x4 z.x5 z.x6 z.back :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
 linarith only[h,k]
theorem duY(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cSy z:=by
 rcases(band.grid79 (by decide) (by decide) 4).1 with h|h
 ·left;change (-512)+(z.x18+(-1)*z.x19)<=0;norm_num at h;linarith only[h]
 right;change (640)+((-1)*z.x18+z.x19)<=0;norm_num at h;linarith only[h]
theorem fEj(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):euA z:=by
 rcases(band.grid79 (by decide) (by decide) 6).1 with h|h
 ·left;change (-768)+(z.x18+(-1)*z.x19)<=0;norm_num at h;linarith only[h]
 right;change (896)+((-1)*z.x18+z.x19)<=0;norm_num at h;linarith only[h]
theorem ihI(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):fWM z:=by
 rcases(band.grid79 (by decide) (by decide) 11).2 with h|h
 ·left;change (-2816)+(z.cr)<=0;norm_num at h;linarith only[h]
 right;change (3072)+((-1)*z.cr)<=0;norm_num at h;linarith only[h]
theorem fEk(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):euB z:=by
 rcases(band.grid79 (by decide) (by decide) 10).1 with h|h
 ·left;change (-2560)+(z.x18+(-1)*z.x19)<=0;norm_num at h;linarith only[h]
 right;change (2816)+((-1)*z.x18+z.x19)<=0;norm_num at h;linarith only[h]
theorem crk(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cc4 z:=by
 rcases(band.grid79 (by decide) (by decide) 1).2 with h|h
 ·left;change (-512)+(z.cr)<=0;norm_num at h;linarith only[h]
 right;change (1024)+((-1)*z.cr)<=0;norm_num at h;linarith only[h]
theorem bFf(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bzv z:=by
 rcases(band.grid79 (by decide) (by decide) 2).2 with h|h
 ·left;change (-1024)+(z.cr)<=0;norm_num at h;linarith only[h]
 right;change (1536)+((-1)*z.cr)<=0;norm_num at h;linarith only[h]
theorem fEl(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):euC z:=by
 rcases(band.grid79 (by decide) (by decide) 4).2 with h|h
 ·left;change (-2048)+(z.cr)<=0;norm_num at h;linarith only[h]
 right;change (2560)+((-1)*z.cr)<=0;norm_num at h;linarith only[h]
theorem fEm(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):euD z:=by
 rcases(band.grid79 (by decide) (by decide) 1).1 with h|h
 ·left;change (-512)+(z.x18+(-1)*z.x19)<=0;norm_num at h;linarith only[h]
 right;change (1024)+((-1)*z.x18+z.x19)<=0;norm_num at h;linarith only[h]
theorem ihJ(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):fWN z:=by
 rcases(band.grid79 (by decide) (by decide) 2).1 with h|h
 ·left;change (-1024)+(z.x18+(-1)*z.x19)<=0;norm_num at h;linarith only[h]
 right;change (1536)+((-1)*z.x18+z.x19)<=0;norm_num at h;linarith only[h]
theorem fEn(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):euE z:=by
 rcases(band.grid79 (by decide) (by decide) 4).1 with h|h
 ·left;change (-2048)+(z.x18+(-1)*z.x19)<=0;norm_num at h;linarith only[h]
 right;change (2560)+((-1)*z.x18+z.x19)<=0;norm_num at h;linarith only[h]
theorem emQ(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dAS z:=by
 rcases(band.grid79 (by decide) (by decide) 1).2 with h|h
 ·left;change (-1024)+(z.cr)<=0;norm_num at h;linarith only[h]
 right;change (2048)+((-1)*z.cr)<=0;norm_num at h;linarith only[h]
theorem ihK(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):fWO z:=by
 rcases(band.grid79 (by decide) (by decide) 1).1 with h|h
 ·left;change (-1024)+(z.x18+(-1)*z.x19)<=0;norm_num at h;linarith only[h]
 right;change (2048)+((-1)*z.x18+z.x19)<=0;norm_num at h;linarith only[h]
theorem ihL(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):fWP z:=by
 rcases(band.grid79 (by decide) (by decide) 3).1 with h|h
 ·left;change (-3072)+(z.x18+(-1)*z.x19)<=0;norm_num at h;linarith only[h]
 right;change (4096)+((-1)*z.x18+z.x19)<=0;norm_num at h;linarith only[h]
theorem cOH(z:iW)(band:LN 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cSz z:=by
 rcases(band.grid79 (by decide) (by decide) 0).1 with h|h
 ·left;change z.x18+(-1)*z.x19<=0;norm_num at h;linarith only[h]
 right;change (2048)+((-1)*z.x18+z.x19)<=0;norm_num at h;linarith only[h]
theorem iu7(z:iW)(hb:0<=z.back)(hn:0<=z.x4)(hm:0<=z.x5)(hv:0<=z.x6)(h:0<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back-1200000*max 0 (z.x4-851)+8000*(z.x4+z.x5+z.x6)\/283000000<347492028000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.aft z.x1 z.x4 z.x5 z.x6 z.back-1200000*max 0 (z.x4-851)+8000*(z.x4+z.x5+z.x6))):fWu z:=by
 change ((-350324233040)+(24642*z.back+(1111110*z.x1+(1163326*z.x4+(1201735*z.x5+(-1393865)*z.x6)))))<0
 have k: -3069205040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6<=ucl.aft z.x1 z.x4 z.x5 z.x6 z.back :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
 have nn81:=le_max_left (0:ℚ) (z.x4-851)
 obtain⟨e,b|b|b⟩:=h<;>linarith only[nn81,e,b,k,hb,hn,hm,hv]
theorem eok(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dAT z:=by
 rcases(band.uv79x128 rfl 6 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact⟨by change z.x18+((-1)*z.x19)<=0;norm_num at h;linarith only[h],by change (-3072)+(z.x15+((-2)*z.x19))<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (3584)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-105)*z.x15+((210)*z.x19)))<=0;norm_num at h;linarith only[h]
theorem eol(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dAU z:=by
 rcases(band.uv79x128 rfl 7 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact⟨by change z.x18+((-1)*z.x19)<=0;norm_num at h;linarith only[h],by change (-3584)+(z.x15+((-2)*z.x19))<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (4096)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-112)*z.x15+((224)*z.x19)))<=0;norm_num at h;linarith only[h]
theorem cbH(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):b0E z:=by
 rcases(band.uv79x128 rfl 8 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact⟨by change z.x18+((-1)*z.x19)<=0;norm_num at h;linarith only[h],by change (-4096)+(z.x15+((-2)*z.x19))<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (4608)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-119)*z.x15+((238)*z.x19)))<=0;norm_num at h;linarith only[h]
theorem byB(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bsU z:=by
 rcases(band.uv79x128 rfl 10 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact⟨by change z.x18+((-1)*z.x19)<=0;norm_num at h;linarith only[h],by change (-5120)+(z.x15+((-2)*z.x19))<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (5632)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-133)*z.x15+((266)*z.x19)))<=0;norm_num at h;linarith only[h]
theorem bFV(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bzw z:=by
 rcases(band.uv79x128 rfl 11 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact⟨by change z.x18+((-1)*z.x19)<=0;norm_num at h;linarith only[h],by change (-5632)+(z.x15+((-2)*z.x19))<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (6144)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-140)*z.x15+((280)*z.x19)))<=0;norm_num at h;linarith only[h]
theorem bsc(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bmL z:=by
 rcases(band.uv79x256 rfl 7 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact⟨by change z.x18+((-1)*z.x19)<=0;norm_num at h;linarith only[h],by change (-7168)+(z.x15+((-2)*z.x19))<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (8192)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;change (-30783)+((1023)*z.joint+((-168)*z.x15+((336)*z.x19)))<=0;norm_num at h;linarith only[h]
theorem bOh(z:iW)(band:LN 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cc5 z:=by
 rcases(band.uv79x512 rfl 2 (by decide)) with ⟨h,g⟩|h|h
 ·left;exact⟨by change z.x18+((-1)*z.x19)<=0;norm_num at h;linarith only[h],by change (-4096)+(z.x15+((-2)*z.x19))<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (6144)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;change (-31807)+((2047)*z.joint+((-125)*z.x15+((250)*z.x19)))<=0;norm_num at h;linarith only[h]
theorem fIs(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):euF z:=by
 rcases(band.uv79x128 rfl 5 (by decide)).2 with ⟨h,g⟩|h|⟨h,g,w⟩
 ·left;exact⟨by change (-2560)+(z.x15+((-2)*z.x19))<=0;norm_num at h;linarith only[h],by change (-1024)+(z.x18+((-1)*z.x19))<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (3072)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;exact⟨by change (1280)+((-1)*z.x18+(z.x19))<=0;norm_num at h;linarith only[h],by change (2816)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at g;linarith only[g],by change (-2816)+(z.x15+((-2)*z.x19))<=0;norm_num at w;linarith only[w]⟩
theorem cPq(z:iW)(band:LN 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cSA z:=by
 rcases(band.uv79x256 rfl 1 (by decide)).2 with ⟨h,g⟩|h|⟨h,g,w⟩
 ·left;exact⟨by change (-1024)+(z.x15+((-2)*z.x19))<=0;norm_num at h;linarith only[h],by change z.x18+((-1)*z.x19)<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (2048)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;exact⟨by change (512)+((-1)*z.x18+(z.x19))<=0;norm_num at h;linarith only[h],by change (1536)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at g;linarith only[g],by change (-1536)+(z.x15+((-2)*z.x19))<=0;norm_num at w;linarith only[w]⟩
theorem ep7(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dAV z:=by
 rcases band.zero128x79 rfl with h|h|h|⟨h,g,w,t⟩|⟨h,g,w,t⟩|⟨h,g,w,t⟩
 ·left;change (-2816)+(z.x15+((-2)*z.x19))<=0;linarith only[h]
 ·right;left;change (4352)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;left;change (256)+((-1)*z.x18+(z.x19))<=0;linarith only[h]
 ·right;right;right;left;exact⟨by change (-570)+(z.joint)<=0;linarith only[h],by change (-3072)+(z.x15+((-2)*z.x19))<=0;linarith only[g],by change (3072)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[w],by change z.x18+((-1)*z.x19)<=0;linarith only[t]⟩
 ·right;right;right;right;left;exact⟨by change (-596)+(z.joint)<=0;linarith only[h],by change (-3584)+(z.x15+((-2)*z.x19))<=0;linarith only[g],by change (3584)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[w],by change z.x18+((-1)*z.x19)<=0;linarith only[t]⟩
 ·right;right;right;right;right;exact⟨by change (-1084)+(z.joint)<=0;linarith only[h],by change (-4096)+(z.x15+((-2)*z.x19))<=0;linarith only[g],by change (4096)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[w],by change z.x18+((-1)*z.x19)<=0;linarith only[t]⟩
theorem cO5(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cu8 z:=by
 rcases band.cube6144x79 rfl with h|h|h|h
 ·left;change (-5888)+(z.x15+((-2)*z.x19))<=0;linarith only[h]
 ·right;left;change (6400)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;left;change (256)+((-1)*z.x18+(z.x19))<=0;linarith only[h]
 ·right;right;right;change (-1298)+(z.joint)<=0;linarith only[h]
theorem dvU(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cSC z:=by
 rcases(band.uv79x128 rfl 12 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact⟨by change z.x18+((-1)*z.x19)<=0;linarith only[h],by change (-6144)+(z.x15+((-2)*z.x19))<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (6656)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-147)*z.x15+((294)*z.x19)))<=0;norm_num at h;linarith only[h]
theorem bYs(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bPg z:=by
 rcases(band.uv79x128 rfl 13 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact⟨by change z.x18+((-1)*z.x19)<=0;linarith only[h],by change (-6656)+(z.x15+((-2)*z.x19))<=0;norm_num at g;linarith only[g]⟩
 ·right;left;change (7168)+((-1)*z.x15+((2)*z.x19))<=0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-154)*z.x15+((308)*z.x19)))<=0;norm_num at h;linarith only[h]
theorem epL(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dAX z:=by
 rcases band.rect64x79 rfl with h|h|h|h|⟨h,g⟩
 ·left;change (-2047)+(z.x15+((-2)*z.x18))<=0;linarith only[h]
 ·right;left;change (2049)+((-1)*z.x15+((2)*z.x18))<=0;linarith only[h]
 ·right;right;left;change (12544)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;right;left;change (-83967)+((38)*z.joint+((-3)*z.x15+((6)*z.x19)))<=0;linarith only[h]
 ·right;right;right;right;exact⟨by change (8448)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h],by change (-92159)+((38)*z.joint+((-3)*z.x15+((6)*z.x19)))<=0;linarith only[g]⟩
theorem iqm(z:iW)
 (cap:2*z.sr+2560<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):fWQ z:=by
 change (2560+(2*z.sr+((-5)*z.x15+((-4)*z.x18+14*z.x19))))<=0
 linarith only[cap]
theorem ixe(z:iW)
 (cap:2*z.sr+1280<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):fW0 z:=by
 change (1280+(2*z.sr+((-5)*z.x15+((-4)*z.x18+14*z.x19))))<=0
 linarith only[cap]
theorem ixf(z:iW)
 (cap:2*z.sr+2560<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):fW1 z:=by
 change (2560+(2*z.sr+((-5)*z.x15+((-8)*z.x18+18*z.x19))))<=0
 linarith only[cap]
theorem fEo(z:iW)(band:LN 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):euI z:=by
 rcases(band.topGrid79 rfl 0).1 with h|h
 ·left;change z.x18+(-1)*z.x19<=0;norm_num at h;linarith only[h]
 right;change (4096)+((-1)*z.x18+z.x19)<=0;norm_num at h;linarith only[h]
theorem fEp(z:iW)(band:LN 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):euJ z:=by
 rcases(band.topGrid79 rfl 0).2.2 with h|h
 ·left;change z.cr<=0;norm_num at h;linarith only[h]
 right;change (4096)+((-1)*z.cr)<=0;norm_num at h;linarith only[h]
theorem ihM(z:iW)(band:LN 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):fWS z:=by
 rcases(band.topGrid79 rfl 3).2.1 with h|h
 ·left;change (-12288)+(z.x15+(-2)*z.x19)<=0;norm_num at h;linarith only[h]
 right;change (16384)+((-1)*z.x15+2*z.x19)<=0;norm_num at h;linarith only[h]
theorem fGG(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):euH z:=by
 rcases band.pair128x79 rfl with h|h|h|h
 ·left;change z.x15+((-2)*z.x18)<=0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x18+((512)))<=0;linarith only[h]
 ·right;right;left;change (-1)*z.x15+((2)*z.x19+((8448)))<=0;linarith only[h]
 ·right;right;right;change (152)*z.joint+((-15)*z.x15+((30)*z.x19+((-86271))))<=0;linarith only[h]
theorem enK(z:iW)(band:LN 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):dAW z:=by
 rcases band.pair32x79 rfl with h|h|h|h
 ·left;change z.x15+((-2)*z.x18+((-960)))<=0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x18+((1088)))<=0;linarith only[h]
 ·right;right;left;change (-1)*z.x15+((2)*z.x19+((19520)))<=0;linarith only[h]
 ·right;right;right;change (68)*z.joint+((-15)*z.x15+((30)*z.x19+((-148479))))<=0;linarith only[h]
theorem iCN(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):fWY z:=by
 rcases band.wide64x79 rfl with h|h|h|h|h|⟨e,f,g,h⟩
 ·left;change (-8192)+(z.x15+((-2)*z.x18))<=0;linarith only[h]
 ·right;left;change (16128)+((-1)*z.x15+((2)*z.x18))<=0;linarith only[h]
 ·right;right;left;change (-10752)+(z.x15+((-2)*z.x19))<=0;linarith only[h]
 ·right;right;right;left;change (18688)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;right;right;left;change (3)*z.joint+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;right;right;right;exact⟨by change (-12288)+(z.x15+((-2)*z.x18))<=0;linarith only[e],by change (12288)+((-1)*z.x15+((2)*z.x18))<=0;linarith only[f],by change (-15872)+(z.x15+((-2)*z.x19))<=0;linarith only[g],by change (-86015)+((19)*z.joint+((-1)*z.x15+((2)*z.x19)))<=0;linarith only[h]⟩
theorem isg(z:iW)
 (cap:bZ4 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14) z.sr z.mix)
 (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):fWV z:=by
 unfold bZ4 at cap
 rw[max_eq_left e.le] at cap
 rcases cap with ⟨a,b⟩|⟨a,b⟩
 ·left
  change (4)*z.sr+((-84)*z.x18+((84)*z.x19))<=0/\(2)*z.mix+((-14)*z.x18+((14)*z.x19))<=0
  constructor
  ·linarith only[a]
  ·linarith only[b]
 right
 change (4)*z.sr+((-42)*z.x18+((84)*z.x19+((-21)*z.x15+((5376)))))<=0/\(2)*z.mix+((-4)*z.x18+((14)*z.x19+((-5)*z.x15+((1280)))))<=0
 norm_num at a b
 constructor
 ·linarith only[a]
 ·linarith only[b]
theorem ish(z:iW)
 (cap:bZ4 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14) z.sr z.mix)
 (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):fWW z:=by
 unfold bZ4 at cap
 rw[max_eq_left e.le] at cap
 rcases cap with ⟨a,b⟩|⟨a,b⟩
 ·left
  change (4)*z.sr+((-84)*z.x18+((84)*z.x19))<=0/\(2)*z.mix+((-14)*z.x18+((14)*z.x19))<=0
  constructor
  ·linarith only[a]
  ·linarith only[b]
 right
 change (4)*z.sr+((-42)*z.x18+((84)*z.x19+((-21)*z.x15+((10752)))))<=0/\(2)*z.mix+((-4)*z.x18+((14)*z.x19+((-5)*z.x15+((2560)))))<=0
 norm_num at a b
 constructor
 ·linarith only[a]
 ·linarith only[b]
theorem fNS(z:iW)(cuts:a5L ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):euL z:=by
 rcases cuts.2.2.2.1 with h|h|h|h|h|⟨h,g⟩
 ·left;change (-4095)+(z.x15+((-2)*z.x18))<=0;linarith only[h]
 ·right;left;change (4097)+((-1)*z.x15+((2)*z.x18))<=0;linarith only[h]
 ·right;right;left;change (9216)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;right;left;change (2048)+((-1)*z.cash)<=0;linarith only[h]
 ·right;right;right;right;left;change (-1000)+((100)*z.joint+((-37)*z.x15+((74)*z.x19)))<=0;linarith only[h]
 ·right;right;right;right;right;exact⟨by change (1024)+((-1)*z.cash)<=0;linarith only[h],by change (-81919)+((37)*z.joint+((-3)*z.x15+((6)*z.x19)))<=0;linarith only[g]⟩
theorem fRq(z:iW)(cuts:a5L ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):euM z:=by
 rcases cuts.2.2.1.2 with h|h|h|h|h
 ·left;change (-8191)+(z.x15+((-2)*z.x18))<=0;linarith only[h]
 ·right;left;change (8193)+((-1)*z.x15+((2)*z.x18))<=0;linarith only[h]
 ·right;right;left;change (19712)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;right;left;change (4096)+((-1)*z.cash)<=0;linarith only[h]
 ·right;right;right;right;change (-1023)+((256)*z.joint+((-84)*z.x15+((168)*z.x19)))<=0;linarith only[h]
theorem bN9(z:iW)(band:LN 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):bGM z:=by
 rcases band.quadGap128x79 rfl with h|h|h
 ·left;change (-1)*z.x15+((2)*z.x18+((2048)))<=0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x19+((8448)))<=0;linarith only[h]
 ·right;right;change (59)*z.joint+((-3)*z.x15+((6)*z.x19+((-74751))))<=0;linarith only[h]
theorem fT4(z:iW)(cuts:a5L ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):euN z:=by
 rcases cuts.2.2.2.2.1 with h|h|h|h
 ·left;change (-16383)+(z.x15+((-2)*z.x18))<=0;linarith only[h]
 ·right;left;change (18688)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;left;change (4096)+((-1)*z.cash)<=0;linarith only[h]
 ·right;right;right;change (3)*z.joint+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
theorem iyL(z:iW)
 (kO:cb6 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.sr z.mix):fWX z:=by
 unfold cb6 at kO
 rcases kO with a|a|a|⟨a,b,c,d⟩|⟨a,b,c,d⟩
 ·left;change (-1)*z.x15+((2)*z.x18+((4608)))<=0;linarith only[a]
 ·right;left;change (-1)*z.x15+((2)*z.x19+((8448)))<=0;linarith only[a]
 ·right;right;left;change (76)*z.joint+((-6)*z.x15+((12)*z.x19+((-108543))))<=0;linarith only[a]
 ·right;right;right;left
  change z.x15+((-2)*z.x18+((-2048)))<=0/\(-1)*z.x15+((2)*z.x18+((2048)))<=0/\(4)*z.sr+((-21)*z.x15+((-42)*z.x18+((84)*z.x19+((43008)))))<=0/\(2)*z.mix+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((10240)))))<=0
  refine⟨?_,?_,?_,?_⟩
  ·linarith only[a]
  ·linarith only[b]
  ·linarith only[c]
  ·linarith only[d]
 ·right;right;right;right
  change z.x15+((-2)*z.x18+((-4096)))<=0/\(-1)*z.x15+((2)*z.x18+((4096)))<=0/\(4)*z.sr+((-21)*z.x15+((-42)*z.x18+((84)*z.x19+((21504)))))<=0/\(2)*z.mix+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((5120)))))<=0
  refine⟨?_,?_,?_,?_⟩
  ·linarith only[a]
  ·linarith only[b]
  ·linarith only[c]
  ·linarith only[d]
theorem crO(z:iW)(band:LN 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):cc7 z:=by
 rcases band.half1024x77 rfl with h|⟨h,c⟩
 ·left;change 6144+((-1)*z.x15+2*z.x19)<=0;linarith only[h]
 ·right;constructor
  ·change (-128)+z.joint<=0;linarith only[h]
  ·exact c
theorem ixg(z:iW)
 (cap:cbk ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.sr):fW2 z:=by
 obtain⟨d,dn,pay,cuts⟩:=cap
 change (2)*z.sr+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((640)))))<=0;linarith only[dn,pay]
theorem ixh(z:iW)
 (cap:cbk ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.sr):fW3 z:=by
 obtain⟨d,dn,pay,cuts⟩:=cap
 rcases cuts.2.2.2.1 with h|h|h|h|h|⟨h,g⟩
 ·left;change z.x15+((-2)*z.x18+((-4095)))<=0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x18+((4097)))<=0;linarith only[h]
 ·right;right;left;change (-1)*z.x15+((2)*z.x19+((9216)))<=0;linarith only[h]
 ·right;right;right;left;change (2)*z.sr+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((10240)))))<=0;linarith only[h,pay]
 ·right;right;right;right;left;change (100)*z.joint+((-37)*z.x15+((74)*z.x19+((-1000))))<=0;linarith only[h]
 ·right;right;right;right;right;exact⟨by change (2)*z.sr+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((5120)))))<=0;linarith only[h,pay],by change (37)*z.joint+((-3)*z.x15+((6)*z.x19+((-81919))))<=0;linarith only[g]⟩
theorem ixi(z:iW)
 (cap:cbk ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.sr):fW4 z:=by
 obtain⟨d,dn,pay,cuts⟩:=cap
 rcases cuts.2.2.1.2 with h|h|h|h|h
 ·left;change z.x15+((-2)*z.x18+((-8191)))<=0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x18+((8193)))<=0;linarith only[h]
 ·right;right;left;change (-1)*z.x15+((2)*z.x19+((19712)))<=0;linarith only[h]
 ·right;right;right;left;change (2)*z.sr+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((20480)))))<=0;linarith only[h,pay]
 ·right;right;right;right;change (256)*z.joint+((-84)*z.x15+((168)*z.x19+((-1023))))<=0;linarith only[h]
theorem iGK(z:iW)(band:LN 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):fW5 z:=by
 rcases band.mid64x79 rfl with h|h|h|⟨h,g⟩
 ·left;change z.x15+((-2)*z.x18+((-4096)))<=0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x19+((8192)))<=0;linarith only[h]
 ·right;right;left;change (10)*z.joint+((-4)*z.x15+((8)*z.x19+((-1500))))<=0;linarith only[h]
 ·right;right;right;exact⟨by change (-1)*z.x15+((2)*z.x18+((6144)))<=0;linarith only[h],by change (44)*z.joint+((-3)*z.x15+((6)*z.x19+((-100351))))<=0;linarith only[g]⟩
theorem eou(z:iW)(cuts:a5L ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):dAY z:=by
 rcases cuts.2.2.2.2.2.1 with h|h|h|h
 ·left;change (4096)+((-1)*z.x15+((2)*z.x18))<=0;linarith only[h]
 ·right;left;change (12800)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;left;change (-6144)+(z.x15+((-2)*z.x19))<=0;linarith only[h]
 ·right;right;right;change (-7000)+((5)*z.joint+((-1)*z.x15+((2)*z.x19)))<=0;linarith only[h]
theorem izl(z:iW)(cuts:a5L ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):fWZ z:=by
 rcases cuts.2.2.1.2 with h|h|h|h|h
 ·left;change (-8191)+(z.x15+((-2)*z.x18))<=0;linarith only[h]
 ·right;left;change (8193)+((-1)*z.x15+((2)*z.x18))<=0;linarith only[h]
 ·right;right;left;change (19712)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;right;left;change (4608)+((-1)*z.cash)<=0;linarith only[h]
 ·right;right;right;right;change (-1023)+((256)*z.joint+((-84)*z.x15+((168)*z.x19)))<=0;linarith only[h]
theorem fQK(z:iW)(cuts:a5L ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):euO z:=by
 rcases cuts.2.2.2.2.2.2.1 with h|h|h|h
 ·left;change (-4096)+(z.x15+((-2)*z.x18))<=0;linarith only[h]
 ·right;left;change (8192)+((-1)*z.x15+((2)*z.x18))<=0;linarith only[h]
 ·right;right;left;change (10753)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;right;change (100)*z.joint+((-39)*z.x15+((78)*z.x19))<=0;linarith only[h]
theorem fGN(z:iW)(cuts:a5L ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):euP z:=by
 rcases cuts.2.2.2.2.2.2.2 with h|h|h|h|h|h
 ·left;change (-4095)+(z.x15+((-2)*z.x18))<=0;linarith only[h]
 ·right;left;change (4097)+((-1)*z.x15+((2)*z.x18))<=0;linarith only[h]
 ·right;right;left;change (16640)+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
 ·right;right;right;left;change (-9215)+(z.x15+((-2)*z.x19))<=0;linarith only[h]
 ·right;right;right;right;left;change (2048)+((-1)*z.cash)<=0;linarith only[h]
 ·right;right;right;right;right;change (3)*z.joint+((-1)*z.x15+((2)*z.x19))<=0;linarith only[h]
theorem ixj(z:iW)
 (cap:cbk ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.sr):fW6 z:=by
 obtain⟨d,⟨dn,shift⟩,pay,cuts⟩:=cap
 rcases shift with h|h|h|h|h|h
 ·left;change z.x15+((-2)*z.x18+((-4095)))<=0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x18+((4097)))<=0;linarith only[h]
 ·right;right;left;change z.x15+((-2)*z.x19+((-4096)))<=0;linarith only[h]
 ·right;right;right;left;change (-1)*z.x15+((2)*z.x19+((9216)))<=0;linarith only[h]
 ·right;right;right;right;left;change (2)*z.sr+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((20480)))))<=0;linarith only[h,pay]
 ·right;right;right;right;right;change (25)*z.joint+((-12)*z.x15+((24)*z.x19+((0))))<=0;linarith only[h]
section
open ubQ jZ.jY
private theorem J0{k r e w a H G c b v i p T u j:ℤ}
 (h:uba k r e w a H G c b v i p T u 0 0 0)
 (hw:w<=r+i)(hj:0<=j)(sep:k-r+w<=0\/2048<=2*(k-r+w)):
 0<=5*i-4*(k-r+w)+5*r-2*(a-a%2)+10*c+10*j+p+6*T-u:=by
 have K2:=h.bGs
 have so:=h.so
 have bi:=h.b0
 have hi:=h.q.hi
 have hv:=h.q.hv
 have he:=h.q.he
 have hr:=h.q.hr
 have hc:=h.q.hc
 have hp:=h.pay.pos
 have ht:=h.pay.OY.1
 have hu:=h.aCM.2.2.2.1
 have X9:=h.pay.floor
 have ash:a-a%2<=a:=by omega
 rcases sep with left|right
 ·omega
 have t:3*w<=2*(k-r+w)+2*r+3*i:=by omega
 omega
private theorem J9:aeO 2048 ⟨5,5,0,-4,9,0,-4,-2,10,10,1,10,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev _ z gap
  have eq:2048<=H:=by simpa [ubJ] using lev
  change k-r+w=0\/H<=2*(k-r+w)\/2*(k-r+w)<=-H at gap
  have aux:=J0 (j:=0) h z.hw (by omega) (by omega)
  simp only[jA.MS,jA.val,mul_zero,zero_mul]
  linarith only[aux]
 ·intro k r e w a H G c b v i p T u h lev dvd _ _ hw
  have eq:2048<=H:=by simpa [ubJ] using lev
  obtain⟨q,hq⟩:=dvd
  have sep:k-r+w<=0\/2048<=2*(k-r+w):=by
   rcases le_or_gt q 0 with nq|pq
   ·have:=mul_nonpos_of_nonneg_of_nonpos (show 0<=H by omega) nq
    omega
   have:=mul_le_mul_of_nonneg_left (show 1<=q by omega) (show 0<=H by omega)
   omega
  have aux:=J0 h hw h.q.he.1 sep
  simp only[jA.MS,jA.val,mul_zero,zero_mul]
  linarith only[aux]
 ·intro k r e w a H G c b v i p T u h lev dvd high
  have eq:2048<=H:=by simpa [ubJ] using lev
  have so:=h.so
  have bi:=h.b0
  have hi:=h.q.hi
  have hv:=h.q.hv
  have he:=h.q.he
  have hr:=h.q.hr
  have hc:=h.q.hc
  have ha:=h.q.ha
  have hp:=h.pay.pos
  have ht:=h.pay.OY.1
  have hu0:=h.aCM.2.1
  have hu:=h.aCM.2.2.2.1
  have X9:=h.pay.floor
  have ash:a-a%2<=a:=by omega
  have src:=high.src
  have g:=high.hi
  have hw:=high.hw
  have eqw:=high.eq
  have hw2:=high.w2
  have hw5:=high.w5
  have aux:0<=5*i-4*(k-r+w)+5*r-2*(a-a%2)+10*c+10*e+p+6*T-u:=by
   by_cases low:k-r+w<=G
   ·omega
   by_cases HZ:2*G<=k-r+w
   ·omega
   by_contra jR
   have gh:G=H:=by
    obtain⟨n,hn⟩:=h.hg
    have ph:0<=H:=by omega
    by_cases small:n<=1
    ·have:=mul_le_mul_of_nonneg_left small ph
     omega
    have bnd:=mul_le_mul_of_nonneg_left (show 2<=n by omega) ph
    have t:=mul_le_mul_of_nonneg_left (show (G/H)%2<=1 by omega) ph
    have cap:=h.hc
    omega
   have mid:2*(k-r+w)=3*G:=by
    obtain⟨m,hm⟩:=dvd
    rcases lt_trichotomy m 3 with l|z|r0
    ·have:=mul_le_mul_of_nonneg_left (show m<=2 by omega) (show 0<=H by omega)
     omega
    ·rw[z] at hm
     omega
    have:=mul_le_mul_of_nonneg_left (show 4<=m by omega) (show 0<=H by omega)
    omega
   by_cases z:T=0
   ·obtain⟨pay,avK,last⟩:=h.pay.litH (by omega) hw eqw z
    by_cases x:2*r-w+e-a<0
    ·by_cases y:3*e+v-2*i<=1
     ·have K2:=avK x y
      omega
     have ee:e=1:=by omega
     have ii:i=0:=by omega
     have K2:=last ee ii (by omega) (by omega)
     omega
    have mx:uct.byV a w r e i v<=2*r-w+4+e-a:=
     max_le (by omega) (by omega)
    have oo:0<=(if a≠1 then (10:ℤ) else 0):=by split<;>omega
    omega
   have K2:=h.pay.fixed67 (by omega)
   omega
  simp only[jA.MS,jA.val,mul_zero,zero_mul]
  linarith only[aux]
theorem fIk(z:iW)(pay:∀ (d:jA),oU .even 2048 d->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):euQ z:=by
 have h:=pay ⟨5,5,0,-4,9,0,-4,-2,10,10,1,10,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,J9⟩⟩
 dsimp only[euQ,iV,coords,cTp,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
end
section
open ubQ jZ.jY
private theorem L9{k r e w a b v i p:ℤ}
 (hi:0<=i)(hb:0<=b)(hbi:b<=i)(hv:0<=v)(he:0<=e)(he1:e<=1)
 (src:i+v<=e)(ha:0<=a)(hp:0<=p)
 (eq:w=2*32+a-r)(h2:w<=2*r+i-4*v)(h5:5*w<=4*32+4*r-2*e+5*i+2)
 (ht:k-r+w=48)(lit:uct.SH k r w a e i v p) :
 0<=130*i-17*b+30*k+50*r+30*e-50*w+3*p:=by
 obtain⟨pay,avK,last⟩:=lit
 have C3:¬(2*r-w+e-a<0/\3*e+v-2*i<=1) \/
   5*(8*k-4*w+a+e)+35*e-25-21*i<=p:=by
  by_cases t:2*r-w+e-a<0/\3*e+v-2*i<=1
  ·exact Or.inr (avK t.1 t.2)
  exact Or.inl t
 have C2:¬(e=1/\i=0/\1<a/\2*r-w<a)\/80*k+5*w+40*a<=4*p+90*r+152:=by
  by_cases t:e=1/\i=0/\1<a/\2*r-w<a
  ·exact Or.inr (last t.1 t.2.1 t.2.2.1 t.2.2.2)
  exact Or.inl t
 clear avK last
 unfold uct.byV at pay
 by_cases e0:e=0
 ·have q:i=0:=by omega
  have h:v=0:=by omega
  have t:2*r-w+e-a>=0\/5*(8*k-4*w+a+e)+35*e-25-21*i<=p:=by omega
  clear C3 C2
  split at pay<;>omega
 have en:e=1:=by omega
 by_cases i0:i=0
 ·clear C3
  split at pay<;>by_cases k27:k=27<;>omega
 have h:v=0:=by omega
 clear C2
 split at pay<;>omega
private theorem S0:aeO 32 ⟨130,113,0,30,50,-80,-50,0,20,110,3,16,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev _ z gap
  have eq:H=32:=by simpa [ubJ] using lev
  change k-r+w=0\/H<=2*(k-r+w)\/2*(k-r+w)<=-H at gap
  have h1:=h.bi
  have h2:=h.b0
  have h3:=h.q.hv
  have h4:=h.q.he
  have h5:=h.q.hc
  have h6:=h.q.hr
  have h7:=h.so
  have h8:=h.pay.pos
  have h9:=h.pay.OY.1
  have rR:=z.hw
  have lW:=z.gap
  have qG:=z.src
  have DW:=z.hv
  have aux:0<=130*i-17*b+30*k+50*r-80*e-50*w+20*c+3*p+16*T:=by
   by_cases hx:e=1
   ·have:=lW hx
    omega
   omega
  simp only[jA.MS,jA.val,mul_zero,zero_mul]
  linarith only[aux]
 ·intro k r e w a H G c b v i p T u h lev dvd _ src hw
  have eq:H=32:=by simpa [ubJ] using lev
  obtain⟨q,hq⟩:=dvd
  rw[eq] at hq
  have h1:=h.bi
  have h2:=h.b0
  have h3:=h.q.hv
  have h4:=h.q.he
  have h5:=h.q.hc
  have h6:=h.q.hr
  have h7:=h.so
  have h8:=h.pay.pos
  have h9:=h.pay.OY.1
  have aux:0<=130*i-17*b+30*k+50*r+30*e-50*w+20*c+3*p+16*T:=by
   by_cases q0:q=0
   ·omega
   rcases lt_or_gt_of_ne q0 with hq0|hq0<;>omega
  simp only[jA.MS,jA.val,mul_zero,zero_mul]
  linarith only[aux]
 ·intro k r e w a H G c b v i p T u h lev dvd high
  have eq:H=32:=by simpa [ubJ] using lev
  subst eq
  have h1:=h.bi
  have h2:=h.b0
  have h3:=h.q.hv
  have h4:=h.q.he
  have h5:=h.q.hc
  have h6:=h.q.hr
  have h7:=h.so
  have h8:=h.pay.pos
  have h9:=h.pay.OY.1
  have ha:=h.q.ha
  have src:=high.src
  have g:=high.hi
  have hw:=high.hw
  have eqw:=high.eq
  have hw2:=high.w2
  have hw5:=high.w5
  have aux:0<=130*i-17*b+30*k+50*r+30*e-50*w+20*c+3*p+16*T:=by
   obtain⟨d,hd⟩:=h.hg
   by_cases single:G=32
   ·subst single
    obtain⟨m,hm⟩:=dvd
    by_cases mid:m=3
    ·have ms:k-r+w=48:=by omega
     by_cases z:T=0
     ·have sh:=h.pay.litH (by omega) hw eqw z
      have jS:=L9 (by omega) h2 h1 h3.1 h4.1 h4.2 src ha h8 eqw hw2 hw5 ms sh
      omega
     have q:=h.pay.fixed67 (by omega)
     have u0:=h.aCM.2.1
     omega
    have ms:m<=1\/m=2\/4<=m:=by omega
    rcases ms with _|_|_
    ·omega
    ·by_cases ii:i=0
     ·omega
     by_cases bb:b=0<;>omega
    ·omega
   have hc:=h.hc
   have cash:64<=c/\G<=c+32:=by
    by_cases two:d=2
    ·have C4:G=64:=by omega
     rw[C4] at hc
     norm_num at hc
     omega
    have em:(G/32)%2<=1:=by omega
    omega
   clear hc
   clear dvd
   have C5:64<=G:=by omega
   by_cases KI:G=96
   ·have r64:64<=r:=by omega
    by_cases m:r=64
    ·by_cases m0:i=0<;>omega
    omega
   have C0:G=64\/128<=G:=by omega
   rcases C0 with g64|g128<;>omega
  simp only[jA.MS,jA.val,mul_zero,zero_mul]
  linarith only[aux]
theorem fIl(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):euR z:=by
 have h:=pay ⟨130,113,0,30,50,-80,-50,0,20,110,3,16,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,S0⟩⟩
 dsimp only[euR,iV,coords,cTq,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
end
end ProximityPrize.SubmissionBinaryLower.oG.Frame
