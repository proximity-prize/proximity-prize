import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
theorem g5CubicOk (z:wb9) (a:620832000<2388*(z.x4+z.x5)+2796*z.x27\/1000000*z.x1+2221727*z.x4+1110712*z.x5-1106960*z.x6-110208*z.x27<282986201377):G5Cubic z:=by
 rcases a with (w0|w1)
 ·refine (Or.inl ?_)
  ·change (51736000+((-233)*z.x27+((-199)*z.x4+(-199)*z.x5)))<0;linear_combination w0 / 12
 ·refine (Or.inr ?_)
  ·change ((-282986201377)+(1000000*z.x1+((-110208)*z.x27+(2221727*z.x4+(1110712*z.x5+(-1106960)*z.x6)))))<0;linear_combination w1
theorem g5EvenOk (z:wb9) (a:567090294<2372*(z.x4+z.x5)+2770*z.x27\/1000000*z.x1+2110680*z.x4+1055170*z.x5-1040835*z.x6-129311*z.x27<278738505305):G5Even z:=by
 rcases a with (w0|w1)
 ·refine (Or.inl ?_)
  ·change (283545147+((-1385)*z.x27+((-1186)*z.x4+(-1186)*z.x5)))<0;linear_combination w0 / 2
 ·refine (Or.inr ?_)
  ·change ((-278738505305)+(1000000*z.x1+((-129311)*z.x27+(2110680*z.x4+(1055170*z.x5+(-1040835)*z.x6)))))<0;linear_combination w1
theorem g3variation (z:wb9)
 (bad:6*z.x6+max (max 0 (max z.x6 z.x23)) (z.x6+z.x23-(z.x15-2*z.x19))<=
  2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+
  4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)) :
holds (coords z) xmd/\holds (coords z) xaJ/\holds (coords z) qcr:=by
 have a:=(add_le_add_right (le_max_right (max 0 (max z.x6 z.x23)) (z.x6+z.x23-(z.x15-2*z.x19))) (6*z.x6)).trans bad
 have b:=(add_le_add_right ((le_max_right z.x6 z.x23).trans ((le_max_right (0:ℚ) _).trans (le_max_left _ (z.x6+z.x23-(z.x15-2*z.x19))))) (6*z.x6)).trans bad
 have c:=(add_le_add_right ((le_max_left z.x6 z.x23).trans ((le_max_right (0:ℚ) _).trans (le_max_left _ (z.x6+z.x23-(z.x15-2*z.x19))))) (6*z.x6)).trans bad
 refine ⟨?_,?_,?_⟩
 ·change ((5242880)+((-4)*z.x10+((-2)*z.x14+((-10)*z.x15+((-8)*z.x17+(z.x18+((11)*z.x19+((2)*z.x23+((-20)*z.x4+((-20)*z.x5+(14)*z.x6))))))))))<=0
  linear_combination 2*a
 ·change ((5242880)+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+((7)*z.x19+((2)*z.x23+((-20)*z.x4+((-20)*z.x5+(12)*z.x6))))))))))<=0
  linear_combination 2*b
 ·change ((5242880)+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+((7)*z.x19+((-20)*z.x4+((-20)*z.x5+(14)*z.x6)))))))))<=0
  linear_combination 2*c
private theorem _a0 (z:wb9) (h:((z.x18-z.x19)/2)=0):we9 z:=by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*h
private theorem _a1 (z:wb9) (h:z.cr<=0):wh4 z:=h
private theorem _a2 (z:wb9) (h:4096<=(z.x15-2*z.x19)):wkX z:=by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem _a3 (z:wb9) (h:z.joint<=278):wnB z:=by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem _a4 (z:wb9) (h:(z.x15-2*z.x19)=2048):wnd z:=by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem _a5 (z:wb9) (h:z.joint<=1):woD z:=by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem _a6 (z:wb9) (h:(z.x15-2*z.x19)<=3840):F70 z:=by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem _a7 (z:wb9) (h:(z.x15-2*z.x19)=1536):wtz z:=by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem _a8 (z:wb9) (h:(z.x15-2*z.x19)=768):wr5 z:=by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem _a9 (z:wb9) (h:(z.x15-2*z.x19)=1536):F81 z:=by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zcA (z:wb9) (h:(z.x15-2*z.x19)=2048):F77 z:=by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zdA (z:wb9) (h:(z.x15-2*z.x19)=512):wy9 z:=by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem zf3 (z:wb9) (h:6400<=(z.x15-2*z.x19)):zah z:=by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zf7 (z:wb9) (h:(z.x15-2*z.x19)=1024):wqC z:=by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem zie (z:wb9) (h:2*z.joint+1370<=(z.x15-2*z.x19)):zdG z:=by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem zlX (z:wb9) (h:z.xr<=0):zdx z:=h
private theorem zp5 (z:wb9) (h:(z.x15-2*z.x19)<=768):F88 z:=by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zqk (z:wb9) (h:512*z.joint<=28735+148*(z.x15-2*z.x19)):F40 z:=by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem zpC (z:wb9) (h:z.joint<=596):F91 z:=by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem zrs (z:wb9) (h:(z.x15-2*z.x19)=3072):ww2 z:=by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem zri (z:wb9) (h:(z.x15-2*z.x19)=256):zl1 z:=by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem ztr (z:wb9) (h:(z.x15-2*z.x19)=768):F88 z:=by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zuK (z:wb9) (h:z.joint<=560):F92 z:=by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem zuE (z:wb9) (h:(z.x15-2*z.x19)=3584):zvP z:=by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem zzK (z:wb9) (h:2*z.joint+160<=(z.x15-2*z.x19)):zuR z:=by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem zCS (z:wb9) (h:2304<=(z.x15-2*z.x19)):zun z:=by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zHz (z:wb9) (h:5120<=(z.x15-2*z.x19)):zsm z:=by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zMN (z:wb9) (h:(z.x15-2*z.x19)<=512):F95 z:=by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zMc (z:wb9) (h:2*z.joint+1460<=(z.x15-2*z.x19)):zEQ z:=by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem zMQ (z:wb9) (h:7936<=(z.x15-2*z.x19)):zFR z:=by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zQI (z:wb9) (h:(z.x15-2*z.x19)=512):F95 z:=by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zP8 (z:wb9) (h:1024<=(z.x15-2*z.x19)):wqC z:=by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zQx (z:wb9) (h:(z.x15-2*z.x19)<=6144):F61 z:=by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem zOK (z:wb9) (h:z.joint<=1048):F84 z:=by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem zQm (z:wb9) (h:(z.x15-2*z.x19)=2560):zDG z:=by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem zTm (z:wb9) (h:z.joint<=161):zKu z:=by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem zUi (z:wb9) (h:z.joint<=210):zLy z:=by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem zUr (z:wb9) (h:z.joint<=249):zHR z:=by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem zVw (z:wb9) (h:(z.x15-2*z.x19)=1280):zI7 z:=by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem zSe (z:wb9) (h:z.joint<=316):zJi z:=by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem zTr (z:wb9) (h:z.joint<=350):F99 z:=by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem zUc (z:wb9) (h:(z.x15-2*z.x19)=1792):zJI z:=by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem zUG (z:wb9) (h:z.joint<=698):F90 z:=by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem qeM (z:wb9) (h:4*z.joint+((z.x18-z.x19)/2)<=2200):F66 z:=by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*h
private theorem qix (z:wb9) (h:(z.x15-2*z.x19)=3072):F72 z:=by change (-3072)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem qgh (z:wb9) (h:2*z.joint+((z.x18-z.x19)/2)<=(z.x15-2*z.x19)+120):zSp z:=by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*h
private theorem qCv (z:wb9) (h:(z.x15-2*z.x19)=4096):wkX z:=by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*h
private theorem qFF (z:wb9) (h:z.joint<=128):qpk z:=by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem qSn (z:wb9) (h:z.joint<=205):qo4 z:=by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem qMa (z:wb9) (h:2*z.joint+((z.x18-z.x19)/2)<=2048):F68 z:=by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*h
private theorem qKL (z:wb9) (h:((z.x18-z.x19)/2)=128):zq3 z:=by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem qQZ (z:wb9) (h:((z.x18-z.x19)/2)<=128):zq3 z:=by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem qUd (z:wb9) (h:z.joint<=550):F93 z:=by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem qTn (z:wb9) (h:320*z.joint<=2097152+133*(z.x15-2*z.x19)):F22 z:=by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem qSM (z:wb9) (h:((z.x18-z.x19)/2)=256):F97 z:=by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem qUt (z:wb9) (h:((z.x18-z.x19)/2)<=256):F97 z:=by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem qWU (z:wb9) (h:z.joint<=64):wt9 z:=by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem xrm (z:wb9) (h:(z.x15-2*z.x19)=1024):F85 z:=by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem xq4 (z:wb9) (h:(z.x15-2*z.x19)=1280):F83 z:=by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem xtR (z:wb9) (h:(z.x15-2*z.x19)=1792):F80 z:=by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem xrH (z:wb9) (h:z.joint<=172):qGh z:=by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem xpt (z:wb9) (h:z.joint<=266):qGD z:=by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem xpV (z:wb9) (h:2048<=(z.x15-2*z.x19)):wnd z:=by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem xr0 (z:wb9) (h:3072<=(z.x15-2*z.x19)):ww2 z:=by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem xsX (z:wb9) (h:20*z.joint<=11*(z.x15-2*z.x19)):qve z:=by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem xsl (z:wb9) (h:z.x10=z.x11):zFr z:=by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*h
private theorem xrQ (z:wb9) (h:z.x11<=z.x10):zFr z:=by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*h
private theorem xrS (z:wb9) (h:z.x11=(2*z.x8+4*z.x14)):qGw z:=by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*h
private theorem xKN (z:wb9) (h:z.x10=z.x11):zD6 z:=by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*h
private theorem xFI (z:wb9) (h:z.x10<=z.x11):zD6 z:=by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*h
private theorem xIo (z:wb9) (h:((z.x18-z.x19)/2)=128):qTG z:=by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*h
private theorem xvX (z:wb9) (h:((z.x18-z.x19)/2)=256):qUA z:=by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*h
private theorem xwo (z:wb9) (h:((z.x18-z.x19)/2)=384):qTV z:=by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*h
private theorem xL2 (z:wb9) (h:32768<=(z.x15-2*z.x19)):qg5 z:=by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem xLR (z:wb9) (h:(2*z.x8+4*z.x14)<=z.x10):zGk z:=by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*h
private theorem xyF (z:wb9) (h:z.x10=(2*z.x8+4*z.x14)):zGk z:=by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*h
private theorem xTi (z:wb9) (h:(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))):zF7 z:=by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem xQ3 (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))):zF7 z:=by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*h
private theorem xUh (z:wb9) (h:((z.x18-z.x19)/2)<=512):F86 z:=by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem xSl (z:wb9) (h:5*z.joint<=2*(z.x15-2*z.x19)+400):F98 z:=by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem xRR (z:wb9) (h:8704<=(z.x15-2*z.x19)):wzv z:=by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem jn8 (z:wb9) (h:z.x10=(2*z.x8+4*z.x14)):qW0 z:=by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*h
private theorem jnq (z:wb9) (h:(z.x15-2*z.x19)<=4608):F64 z:=by change (-4608)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem jtn (z:wb9) (h:((z.x18-z.x19)/2)=384):F89 z:=by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem jfT (z:wb9) (h:((z.x18-z.x19)/2)<=384):F89 z:=by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem FeK (z:wb9) (h:12032<=(z.x15-2*z.x19)):xM8 z:=by change 12032+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Ffl (z:wb9) (h:10240<=(z.x15-2*z.x19)):qye z:=by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem FdY (z:wb9) (h:(z.x15-2*z.x19)<=7040):F59 z:=by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem FeM (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)):qdO z:=by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*h
private theorem jRo (z:wb9) (h:(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))):qdO z:=by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem Fbp (z:wb9) (h:7552*z.joint<=2097152+3771*(z.x15-2*z.x19)):F26 z:=by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem Fei (z:wb9) (h:((z.x18-z.x19)/2)<=1408):F73 z:=by change (-2816)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem FaF (z:wb9) (h:576*z.joint<=2097152+265*(z.x15-2*z.x19)):F25 z:=by change (-2097152)+(576*z.joint+((-265)*z.x15+(530*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem Fa2 (z:wb9) (h:z.x11=(2*z.x8+4*z.x14)):xsW z:=by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*h
private theorem Fds (z:wb9) (h:7*z.joint<=25794+(z.x15-2*z.x19)):F41 z:=by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem jUC (z:wb9) (h:z.joint<=532):F94 z:=by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem jTm (z:wb9) (h:z.joint<=834):F87 z:=by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem Fp1 (z:wb9) (h:(z.x15-2*z.x19)<=15744):F48 z:=by change (-15744)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Vsl (z:wb9) (h:(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))):xMo z:=by change z.x15+(4*z.x16+((-2)*z.x17))<=0;linear_combination (1:ℚ)*h
private theorem xJU (z:wb9) (h:1000*z.joint<=899376+246*(z.x15-2*z.x19)-276*((z.x18-z.x19)/2)):F33 z:=by change (-449688)+(500*z.joint+((-123)*z.x15+(69*z.x18+(177*z.x19))))<=0;linear_combination (1/2:ℚ)*h
private theorem xz3 (z:wb9) (h:128*z.joint<=24576+65*(z.x15-2*z.x19)):F42 z:=by change (-24576)+(128*z.joint+((-65)*z.x15+(130*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem xxt (z:wb9) (h:(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))):jb9 z:=by change (-1)*z.x15+((-4)*z.x16+(2*z.x17))<=0;linear_combination (-1:ℚ)*h
private theorem xD9 (z:wb9) (h:4096<=z.cash):xSF z:=by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*h
private theorem xIf (z:wb9) (h:32767<=(z.x15-2*z.x19)):jrX z:=by change 32767+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem xAG (z:wb9) (h:(z.x15-2*z.x19)=256):xS7 z:=by change (-256)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem jHu (z:wb9) (h:(z.x15-2*z.x19)<=20928):F44 z:=by change (-20928)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem jfw (z:wb9) (h:25088<=(z.x15-2*z.x19)):FYq z:=by change 25088+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem jBI (z:wb9) (h:(z.x15-2*z.x19)<=17248):F47 z:=by change (-17248)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem jla (z:wb9) (h:640*z.joint<=4194304+138*(z.x15-2*z.x19)):F23 z:=by change (-2097152)+(320*z.joint+((-69)*z.x15+(138*z.x19)))<=0;linear_combination (1/2:ℚ)*h
private theorem xZ3 (z:wb9) (h:(z.x15-2*z.x19)<=12416):F52 z:=by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem jwm (z:wb9) (h:14976<=(z.x15-2*z.x19)):xSa z:=by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem jpp (z:wb9) (h:8*z.joint<=17312+2*(z.x15-2*z.x19)):F55 z:=by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*h
private theorem jzn (z:wb9) (h:(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+2048):qou z:=by change 2048+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*h
private theorem jeA (z:wb9) (h:(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+4096):zlc z:=by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*h
private theorem juP (z:wb9) (h:(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192):zNb z:=by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*h
private theorem jm7 (z:wb9) (h:13520<=(z.x15-2*z.x19)):xPJ z:=by change 13520+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem jDC (z:wb9) (h:448*z.joint<=2097152+199*(z.x15-2*z.x19)):F24 z:=by change (-2097152)+(448*z.joint+((-199)*z.x15+(398*z.x19)))<=0;linear_combination (1:ℚ)*h
private theorem Ftb (z:wb9) (h:4*((z.x18-z.x19)/2)+4096<=(z.x15-2*z.x19)):zlc z:=by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*h
private theorem VqS (z:wb9) (h:(z.x15-2*z.x19)<=1408):F82 z:=by change (-1408)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Fqs (z:wb9) (h:7104<=(z.x15-2*z.x19)):Fq8 z:=by change 7104+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Fs5 (z:wb9) (h:128*z.joint<=17408+68*(z.x15-2*z.x19)):F67 z:=by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))<=0;linear_combination (1/4:ℚ)*h
private theorem FBY (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)):xtU z:=by change (-3)*z.x15+((-4)*z.x16+(2*z.x18+(z.x8+(z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem FAK (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xtU z:=by change (-3)*z.x15+((-4)*z.x16+(2*z.x18+(z.x8+(z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem Fkl (z:wb9) (h:1000*z.joint<=899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash):F32 z:=by change (-449688)+((-26)*z.cash+(500*z.joint+((-97)*z.x15+(17*z.x18+(177*z.x19)))))<=0;linear_combination (1/2:ℚ)*h
private theorem Fu0 (z:wb9) (h:10752<=(z.x15-2*z.x19)):F232 z:=by change 10752+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Vrz (z:wb9) (h:(z.x15-2*z.x19)<=12736):F51 z:=by change (-12736)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem VsQ (z:wb9) (h:(z.x15-2*z.x19)<=14016):F50 z:=by change (-14016)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Viy (z:wb9) (h:(z.x15-2*z.x19)<=15104):F49 z:=by change (-15104)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem FpD (z:wb9) (h:((z.x18-z.x19)/2)<=3744):F58 z:=by change (-7488)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem FE2 (z:wb9) (h:((z.x18-z.x19)/2)<=3904):F57 z:=by change (-7808)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*h
private theorem FWZ (z:wb9) (h:15808<=(z.x15-2*z.x19)):FO7 z:=by change 15808+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem Vxx (z:wb9) (h:18624<=(z.x15-2*z.x19)):F241 z:=by change 18624+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*h
private theorem FgY (z:wb9) (h:256*z.joint<=9258+132*(z.x15-2*z.x19)):F63 z:=by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*h
theorem wnp (z:wb9) (h:0<=1326314049190016-4178553200*z.x1-84921040*z.back-2717975113*z.x4-4976208520*z.x5+5074039447*z.x6-7665929200*z.db-1850840640*z.dt+4263474240*z.du-6793683200*z.ix-18059411353*z.j-12200000000*z.l+20840000000*z.g):F0 z:=by
 change (-1326314049190016)+(84921040*z.back+(7665929200*z.db+(1850840640*z.dt+((-4263474240)*z.du+((-20840000000)*z.g+(6793683200*z.ix+(18059411353*z.j+(12200000000*z.l+(4178553200*z.x1+(2717975113*z.x4+(4976208520*z.x5+((-5074039447)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem zin (z:wb9) (h:0<=1295196809476992-4080424400*z.x1-87101680*z.back-2577184851*z.x4-2789394400*z.x5+4978354149*z.x6-7862777960*z.db-2103794880*z.dt+4167526080*z.du-6968134400*z.ix-19906763251*z.j-12200000000*z.l+20840000000*z.g):F1 z:=by
 change (-1295196809476992)+(87101680*z.back+(7862777960*z.db+(2103794880*z.dt+((-4167526080)*z.du+((-20840000000)*z.g+(6968134400*z.ix+(19906763251*z.j+(12200000000*z.l+(4080424400*z.x1+(2577184851*z.x4+(2789394400*z.x5+((-4978354149)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem wiC (z:wb9) (h:0<=1210616589236608-3807119600*z.x1-93175120*z.back-2173094689*z.x4-3814346440*z.x5+4687838271*z.x6-8411034840*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-17745870769*z.j-12200000000*z.l+20840000000*z.g):F2 z:=by
 change (-1210616589236608)+(93175120*z.back+(8411034840*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-20840000000)*z.g+(7454009600*z.ix+(17745870769*z.j+(12200000000*z.l+(3807119600*z.x1+(2173094689*z.x4+(3814346440*z.x5+((-4687838271)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem wjt (z:wb9) (h:0<=1119687566107264-3503538800*z.x1-99921360*z.back-1729438377*z.x4-2868127840*z.x5+4375527543*z.x6-9020027000*z.db-3590877760*z.dt+3603460160*z.du-7993708800*z.ix-17109353017*z.j-12200000000*z.l+20840000000*z.g):F3 z:=by
 change (-1119687566107264)+(99921360*z.back+(9020027000*z.db+(3590877760*z.dt+((-3603460160)*z.du+((-20840000000)*z.g+(7993708800*z.ix+(17109353017*z.j+(12200000000*z.l+(3503538800*z.x1+(1729438377*z.x4+(2868127840*z.x5+((-4375527543)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem zfL (z:wb9) (h:0<=1397573366649856-4398279200*z.x1-80038240*z.back-5478925358*z.x4-5673928600*z.x5+5315231162*z.x6-7225152160*z.db-1284435840*z.dt+4478317440*z.du-6403059200*z.ix-17925546518*z.j-7600000000*z.l+20840000000*z.g):F4 z:=by
 change (-698786683324928)+(40019120*z.back+(3612576080*z.db+(642217920*z.dt+((-2239158720)*z.du+((-10420000000)*z.g+(3201529600*z.ix+(8962773259*z.j+(3800000000*z.l+(2199139600*z.x1+(2739462679*z.x4+(2836964300*z.x5+((-2657615581)*z.x6))))))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem zdH (z:wb9) (h:0<=1397572070649856-4398279200*z.x1-80038240*z.back-3046649318*z.x4-5673928600*z.x5+5315231162*z.x6-7225152160*z.db-1284435840*z.dt+4478317440*z.du-6403059200*z.ix-17925441118*z.j-12200000000*z.l+20840000000*z.g):F5 z:=by
 change (-698786035324928)+(40019120*z.back+(3612576080*z.db+(642217920*z.dt+((-2239158720)*z.du+((-10420000000)*z.g+(3201529600*z.ix+(8962720559*z.j+(6100000000*z.l+(2199139600*z.x1+(1523324659*z.x4+(2836964300*z.x5+((-2657615581)*z.x6))))))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem wg9 (z:wb9) (h:0<=1136682428699520-3561182000*z.x1-98640400*(z.back+z.boost)-1813420525*z.x4-3047282880*z.x5+4434357795*z.x6-8904392360*z.db-3442286400*z.dt+3659822400*z.du-7891232000*z.ix-17253281205*z.j-12200000000*z.l+20840000000*z.g):F6 z:=by
 change (-227336485739904)+(19728080*z.back+(19728080*z.boost+(1780878472*z.db+(688457280*z.dt+((-731964480)*z.du+((-4168000000)*z.g+(1578246400*z.ix+(3450656241*z.j+(2440000000*z.l+(712236400*z.x1+(362684105*z.x4+(609456576*z.x5+((-886871559)*z.x6)))))))))))))<=0
 linear_combination (1/5:ℚ)*h
theorem whI (z:wb9) (h:0<=1156866192809984-3629052800*z.x1-97132160*(z.back+z.boost)+1369518808*z.x4-3259896440*z.x5+4505231208*z.x6-9538319880*z.db-3267330560*z.dt+3726184960*z.du-7770572800*z.ix-17407055312*z.j-17968000000*z.l+27200000000*z.g):F7 z:=by
 change (-144608274101248)+(12141520*z.back+(12141520*z.boost+(1192289985*z.db+(408416320*z.dt+((-465773120)*z.du+((-3400000000)*z.g+(971321600*z.ix+(2175881914*z.j+(2246000000*z.l+(453631600*z.x1+((-171189851)*z.x4+(407487055*z.x5+((-563153901)*z.x6)))))))))))))<=0
 linear_combination (1/8:ℚ)*h
theorem wii (z:wb9) (h:1000000*z.x1+2350477*z.x4+1175133*z.x5-1103560*z.x6-85519*z.x27<290400902475):F8 z:=by
 change (-290400902475)+(1000000*z.x1+((-85519)*z.x27+(2350477*z.x4+(1175133*z.x5+((-1103560)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem wg1 (z:wb9) (h:1000000*z.x1+2308008*z.x4+1153875*z.x5-1087569*z.x6-89769*z.x27<289020414745):F9 z:=by
 change (-289020414745)+(1000000*z.x1+((-89769)*z.x27+(2308008*z.x4+(1153875*z.x5+((-1087569)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem wei (z:wb9) (h:1000000*z.x1+2294668*z.x4+1147192*z.x5-1103801*z.x6-96674*z.x27<286690184010):F10 z:=by
 change (-286690184010)+(1000000*z.x1+((-96674)*z.x27+(2294668*z.x4+(1147192*z.x5+((-1103801)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem wcX (z:wb9) (h:1000000*z.x1+2277384*z.x4+1138549*z.x5-1095446*z.x6-99008*z.x27<285987039201):F11 z:=by
 change (-285987039201)+(1000000*z.x1+((-99008)*z.x27+(2277384*z.x4+(1138549*z.x5+((-1095446)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem wdJ (z:wb9) (h:1000000*z.x1+2244772*z.x4+1122289*z.x5-1101832*z.x6-109671*z.x27<283326868238):F12 z:=by
 change (-283326868238)+(1000000*z.x1+((-109671)*z.x27+(2244772*z.x4+(1122289*z.x5+((-1101832)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem wgk (z:wb9) (h:1000000*z.x1+2143824*z.x4+1071734*z.x5-1075335*z.x6-123822*z.x27<279861165893):F13 z:=by
 change (-279861165893)+(1000000*z.x1+((-123822)*z.x27+(2143824*z.x4+(1071734*z.x5+((-1075335)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem wef (z:wb9) (h:-344058128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.whn z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):F17 z:=by
 unfold ucl.whn at h
 change ((-1376432512)+(80*z.back+(80*z.boost+((-32000)*z.db+((-38720)*z.dt+((-4480)*z.du+(48000*z.g+((-33600)*z.ix+((-22079)*z.j+((-32400)*z.l+(4400*z.x1+(15453*z.x4+(5652*z.x5+(-5347)*z.x6)))))))))))))<=0
 linarith only[h,le_max_left (0:ℚ) (-3279745040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6-415800*z.db+318472*z.dt-15752*z.du+371360*z.ix-38236*z.j)]
theorem wix (z:wb9) (h:-344058128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.whn z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):wvH z:=by
 unfold ucl.whn at h
 change ((-347337873040)+(24642*z.back+(20000*z.boost+((-8415800)*z.db+((-9361528)*z.dt+((-1135752)*z.du+(12000000*z.g+((-8028640)*z.ix+((-5557986)*z.j+((-8100000)*z.l+(1111110*z.x1+(3607940*z.x4+(1226099*z.x5+(-1369501)*z.x6)))))))))))))<=0
 linarith only[h,le_max_right (0:ℚ) (-3279745040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6-415800*z.db+318472*z.dt-15752*z.du+371360*z.ix-38236*z.j)]
theorem wth (z:wb9) (h:0<=1210609666844288-3807119600*z.x1+73710311*z.x4-3814347280*z.x5+4687838871*z.x6-8851636600*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-93175120*z.back-17745886689*z.j-16200000000*z.l+24000000000*z.g-104094928*z.boost):zzG z:=by
 change ((-1210609666844288)+(93175120*z.back+(104094928*z.boost+(8851636600*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-24000000000)*z.g+(7454009600*z.ix+(17745886689*z.j+(16200000000*z.l+(3807119600*z.x1+((-73710311)*z.x4+(3814347280*z.x5+(-4687838871)*z.x6)))))))))))))<=0
 linarith only[h]
theorem zeg (z:wb9) (h:0<=1295180606696832-4080424400*z.x1+2563082469*z.x4-4675690320*z.x5+4978354989*z.x6-8698989720*z.db-2103794880*z.dt+4167526080*z.du-6968134400*z.ix-87101680*z.back-18020494251*z.j-20736000000*z.l+30720000000*z.g-107738992*z.boost):qcj z:=by
 change ((-1295180606696832)+(87101680*z.back+(107738992*z.boost+(8698989720*z.db+(2103794880*z.dt+((-4167526080)*z.du+((-30720000000)*z.g+(6968134400*z.ix+(18020494251*z.j+(20736000000*z.l+(4080424400*z.x1+((-2563082469)*z.x4+(4675690320*z.x5+(-4978354989)*z.x6)))))))))))))<=0
 linarith only[h]
theorem xCM (z:wb9) (h:0<=1210602556110208-3807119600*z.x1+3045495511*z.x4-3814348240*z.x5+4687839791*z.x6-9310778800*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-93175120*z.back-17745903529*z.j-20952000000*z.l+31040000000*z.g-104094928*z.boost):Vdt z:=by
 change ((-1210602556110208)+(93175120*z.back+(104094928*z.boost+(9310778800*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-31040000000)*z.g+(7454009600*z.ix+(17745903529*z.j+(20952000000*z.l+(3807119600*z.x1+((-3045495511)*z.x4+(3814348240*z.x5+(-4687839791)*z.x6)))))))))))))<=0
 linarith only[h]
theorem xHS (z:wb9) (h:0<=1245087687820544-3919464800*z.x1-82901202*z.x4-4187967640*z.x5+4826499478*z.x6-8614463200*z.db-2518712960*z.dt+4010143360*z.du-7254284800*z.ix-90678560*z.back-17857749802*z.j-16200000000*z.l+24000000000*z.g-105592864*z.boost):FBo z:=by
 change ((-622543843910272)+(45339280*z.back+(52796432*z.boost+(4307231600*z.db+(1259356480*z.dt+((-2005071680)*z.du+((-12000000000)*z.g+(3627142400*z.ix+(8928874901*z.j+(8100000000*z.l+(1959732400*z.x1+(41450601*z.x4+(2093983820*z.x5+(-2413249739)*z.x6)))))))))))))<=0
 linarith only[h]
theorem wfk (z:wb9) (h:1000*z.x1+1266*(2*z.x4+z.x5)<=317735000+1186*z.x6):F18 z:=by
 change (-158867500)+(500*z.x1+(1266*z.x4+(633*z.x5+((-593)*z.x6))))<=0
 linear_combination (1/2:ℚ)*h
theorem wdN (z:wb9) (h:1000*z.x1+1278*(2*z.x4+z.x5)<=317345000+1210*z.x6):F19 z:=by
 change (-158672500)+(500*z.x1+(1278*z.x4+(639*z.x5+((-605)*z.x6))))<=0
 linear_combination (1/2:ℚ)*h
theorem wge (z:wb9) (h:1000*z.x1+1275*(2*z.x4+z.x5)<=317447000+1200*z.x6):F20 z:=by
 change (-12697880)+(40*z.x1+(102*z.x4+(51*z.x5+((-48)*z.x6))))<=0
 linear_combination (1/25:ℚ)*h
theorem qDX (z:wb9) (h:4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)<=4380000+8*z.x6):F21 z:=by
 change (-2190000)+(6*z.x1+(4*z.x14+(3*z.x15+((-6)*z.x19+((-2)*z.x27+(10*z.x4+(10*z.x5+((-4)*z.x6+(2*z.x8)))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem zvD (z:wb9) (h:4*z.x1+5*(z.x4+z.x5)<=1048577+z.x27):F27 z:=by
 change (-1048577)+(4*z.x1+((-1)*z.x27+(5*z.x4+(5*z.x5))))<=0
 linear_combination (1:ℚ)*h
theorem wmW (z:wb9) (h:128*z.joint<=524288+((z.x18-z.x19)/2)):F28 z:=by
 change (-1048576)+(256*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem wm1 (z:wb9) (h:256*z.joint<=524288+((z.x18-z.x19)/2)):F29 z:=by
 change (-1048576)+(512*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem wic (z:wb9) (h:512*z.joint<=524288+((z.x18-z.x19)/2)):F30 z:=by
 change (-1048576)+(1024*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem woO (z:wb9) (h:2048*z.joint<=524288+((z.x18-z.x19)/2)):F31 z:=by
 change (-1048576)+(4096*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem weX (z:wb9) (h:z.x27<195350):F34 z:=by
 change (-195350)+(z.x27)<0
 linear_combination (1:ℚ)*h
theorem wr6 (z:wb9) (h:2*z.x14+3*(z.x15-2*z.x19)+2*z.x4+2*z.x5<=153000):F35 z:=by
 change (-153000)+(2*z.x14+(3*z.x15+((-6)*z.x19+(2*z.x4+(2*z.x5)))))<=0
 linear_combination (1:ℚ)*h
theorem wkr (z:wb9) (h:z.x4+z.x5+z.x6<=24100):F43 z:=by
 change (-24100)+(z.x4+(z.x5+(z.x6)))<=0
 linear_combination (1:ℚ)*h
theorem zDC (z:wb9) (h:z.x6<=22390):F46 z:=by
 change (-22390)+(z.x6)<=0
 linear_combination (1:ℚ)*h
theorem wmZ (z:wb9) (h:3*z.joint<=4550+(z.x15-2*z.x19)):F65 z:=by
 change (-4550)+(3*z.joint+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem urv (z:wb9) (h:2*z.x13+1<=z.x8+z.x9):zzA z:=by
 change 1+(2*z.x13+((-1)*z.x8+((-1)*z.x9)))<=0
 linear_combination (1:ℚ)*h
theorem udf (z:wb9) (h:2*z.x17+z.x15+1<=z.x8+z.x9):wsn z:=by
 change 1+(z.x15+(2*z.x17+((-1)*z.x8+((-1)*z.x9))))<=0
 linear_combination (1:ℚ)*h
theorem Fsq (z:wb9) (h:z.x9+2*z.ix+z.sl+2<=z.x1):F116 z:=by
 change 2+(2*z.ix+(z.sl+((-1)*z.x1+(z.x9))))<=0
 linear_combination (1:ℚ)*h
theorem ue8 (z:wb9) (h:z.x9+2*z.ix+2<=z.x1):wqj z:=by
 change 2+(2*z.ix+((-1)*z.x1+(z.x9)))<=0
 linear_combination (1:ℚ)*h
theorem udr (z:wb9) (h:z.x9+2<=z.x1):wmh z:=by
 change 2+((-1)*z.x1+(z.x9))<=0
 linear_combination (1:ℚ)*h
theorem xBX (z:wb9) (h:2*z.x13+z.x12+5*z.ix+3<=2*z.x1):zKt z:=by
 change 3+(5*z.ix+((-2)*z.x1+(z.x12+(2*z.x13))))<=0
 linear_combination (1:ℚ)*h
theorem uz4 (z:wb9) (h:2*z.x13+7*z.ix+3<=2*z.x1):qu7 z:=by
 change 3+(7*z.ix+((-2)*z.x1+(2*z.x13)))<=0
 linear_combination (1:ℚ)*h
theorem ug9 (z:wb9) (h:2*z.x13+z.x12+3<=2*z.x1):wnh z:=by
 change 3+((-2)*z.x1+(z.x12+(2*z.x13)))<=0
 linear_combination (1:ℚ)*h
theorem ud8 (z:wb9) (h:z.x10+z.x12+3*z.ix+5<=2*z.x1):zjo z:=by
 change 5+(3*z.ix+((-2)*z.x1+(z.x10+(z.x12))))<=0
 linear_combination (1:ℚ)*h
theorem uen (z:wb9) (h:z.x10+5*z.ix+5<=2*z.x1):wsD z:=by
 change 5+(5*z.ix+((-2)*z.x1+(z.x10)))<=0
 linear_combination (1:ℚ)*h
theorem ueo (z:wb9) (h:z.x10+z.x12+5<=2*z.x1):ww4 z:=by
 change 5+((-2)*z.x1+(z.x10+(z.x12)))<=0
 linear_combination (1:ℚ)*h
theorem uwd (z:wb9) (h:9+2*z.x11+z.x17+z.x18<=3*z.x1+z.x12+2*z.x13):zEU z:=by
 change 9+((-3)*z.x1+(2*z.x11+((-1)*z.x12+((-2)*z.x13+(z.x17+(z.x18))))))<=0
 linear_combination (1:ℚ)*h
theorem ueR (z:wb9) (h:z.x8+(z.x15-2*z.x19)+4*(z.x10+z.x14-(524288+(z.x18-z.x19)/2))+2097176<=9*z.x1):whK z:=by
 change 24+((-9)*z.x1+(4*z.x10+(4*z.x14+(z.x15+((-2)*z.x18+(z.x8))))))<=0
 linear_combination (1:ℚ)*h
theorem up9 (z:wb9) (h:2*z.cr+32<=(z.x15-2*z.x19)):qVh z:=by
 change 32+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uuD (z:wb9) (h:4*((z.x18-z.x19)/2)+32<=(z.x15-2*z.x19)):xXN z:=by
 change 32+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem ueE (z:wb9) (h:52+8*z.x11+16*z.x17+28*z.ix<=17*z.x1+7*z.x8+4*z.x12+16*z.x16):wus z:=by
 change 52+(28*z.ix+((-17)*z.x1+(8*z.x11+((-4)*z.x12+((-16)*z.x16+(16*z.x17+((-7)*z.x8)))))))<=0
 linear_combination (1:ℚ)*h
theorem uiy (z:wb9) (h:52+8*z.x11+16*z.x17<=17*z.x1+7*z.x8+4*z.x12+16*z.x16):wmq z:=by
 change 52+((-17)*z.x1+(8*z.x11+((-4)*z.x12+((-16)*z.x16+(16*z.x17+((-7)*z.x8))))))<=0
 linear_combination (1:ℚ)*h
theorem uApO (z:wb9) (h:z.JB+64<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):FQO z:=by
 change 64+(z.JB+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem umC (z:wb9) (h:2*z.cr+64<=(z.x15-2*z.x19)):zC1 z:=by
 change 64+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uon (z:wb9) (h:4*((z.x18-z.x19)/2)+64<=(z.x15-2*z.x19)):ztg z:=by
 change 64+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem uk5 (z:wb9) (h:70+16*z.x11+9*z.x17+3*z.x18+25*z.ix<=22*z.x1+3*z.x8+15*z.x12+13*z.x13+6*z.x16):qmw z:=by
 change 70+(25*z.ix+((-22)*z.x1+(16*z.x11+((-15)*z.x12+((-13)*z.x13+((-6)*z.x16+(9*z.x17+(3*z.x18+((-3)*z.x8)))))))))<=0
 linear_combination (1:ℚ)*h
theorem uoP (z:wb9) (h:70+16*z.x11+9*z.x17+3*z.x18<=22*z.x1+3*z.x8+15*z.x12+13*z.x13+6*z.x16):ziz z:=by
 change 70+((-22)*z.x1+(16*z.x11+((-15)*z.x12+((-13)*z.x13+((-6)*z.x16+(9*z.x17+(3*z.x18+((-3)*z.x8))))))))<=0
 linear_combination (1:ℚ)*h
theorem uiz (z:wb9) (h:108+2*z.x8+8*z.x10+14*z.x11+4*z.x14+7*z.x17+7*z.x18<=39*z.x1+14*z.x13):zrH z:=by
 change 108+((-39)*z.x1+(8*z.x10+(14*z.x11+((-14)*z.x13+(4*z.x14+(7*z.x17+(7*z.x18+(2*z.x8))))))))<=0
 linear_combination (1:ℚ)*h
theorem uBUB (z:wb9) (h:z.JB+2*64<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):F141 z:=by
 change 128+(z.JB+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uApP (z:wb9) (h:128<=z.cash):F142 z:=by
 change 128+((-1)*z.cash)<=0
 linear_combination (1:ℚ)*h
theorem ume (z:wb9) (h:2*z.cr+128<=(z.x15-2*z.x19)):qTI z:=by
 change 128+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uph (z:wb9) (h:4*((z.x18-z.x19)/2)+128<=(z.x15-2*z.x19)):zJ6 z:=by
 change 128+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem urw (z:wb9) (h:2*z.mix+160<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F146 z:=by
 rw[max_eq_right e] at h
 change 160+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem VJ0 (z:wb9) (h:2*z.mix+160<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F147 z:=by
 change 160+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem urx (z:wb9) (h:2*z.mix+160<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F148 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 160+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem upJ (z:wb9) (h:4*z.xr+192<=3*(z.x15-2*z.x19)):znl z:=by
 change 192+((-3)*z.x15+(6*z.x19+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem uApQ (z:wb9) (h:256<=z.cash):Vr2 z:=by
 change 256+((-1)*z.cash)<=0
 linear_combination (1:ℚ)*h
theorem umS (z:wb9) (h:2*z.cr+256<=(z.x15-2*z.x19)):zFB z:=by
 change 256+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uoQ (z:wb9) (h:4*((z.x18-z.x19)/2)+256<=(z.x15-2*z.x19)):zGP z:=by
 change 256+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem u3q (z:wb9) (h:2*z.mix+320<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):Vst z:=by
 rw[max_eq_right e] at h
 change 320+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem VIg (z:wb9) (h:2*z.mix+320<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F156 z:=by
 change 320+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem u6H (z:wb9) (h:2*z.mix+320<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):VSP z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 320+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem XdG (z:wb9) (h:4*z.sr+1536<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F158 z:=by
 change 384+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem usm (z:wb9) (h:4*z.xr+384<=3*(z.x15-2*z.x19)):zVf z:=by
 change 384+((-3)*z.x15+(6*z.x19+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem um2 (z:wb9) (h:2*z.cr+512<=(z.x15-2*z.x19)):xz6 z:=by
 change 512+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem upi (z:wb9) (h:4*((z.x18-z.x19)/2)+512<=(z.x15-2*z.x19)):qfS z:=by
 change 512+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem uxe (z:wb9) (h:2*z.mix+640<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F165 z:=by
 rw[max_eq_right e] at h
 change 640+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem VFb (z:wb9) (h:2*z.mix+640<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F166 z:=by
 change 640+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uxf (z:wb9) (h:2*z.mix+640<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F167 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 640+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujJ (z:wb9) (h:4*z.sr+672<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F168 z:=by
 rw[max_eq_right e] at h
 change 672+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujK (z:wb9) (h:4*z.sr+672<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F169 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 672+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem VNw (z:wb9) (h:4*z.sr+3072<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F170 z:=by
 change 768+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem um3 (z:wb9) (h:2*z.cr+1024<=(z.x15-2*z.x19)):jMh z:=by
 change 1024+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem un3 (z:wb9) (h:4*((z.x18-z.x19)/2)+1024<=(z.x15-2*z.x19)):qzM z:=by
 change 1024+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem u1g (z:wb9) (h:2*z.mix+1280<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F177 z:=by
 rw[max_eq_right e] at h
 change 1280+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem VME (z:wb9) (h:2*z.mix+1280<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F178 z:=by
 change 1280+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uz5 (z:wb9) (h:2*z.mix+1280<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):Xmb z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 1280+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uim (z:wb9) (h:4*z.sr+1344<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xPO z:=by
 rw[max_eq_right e] at h
 change 1344+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem uin (z:wb9) (h:4*z.sr+1344<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):jzu z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 1344+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem XeG (z:wb9) (h:4*z.sr+6144<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):xxK z:=by
 change 1536+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem um4 (z:wb9) (h:2*z.cr+2048<=(z.x15-2*z.x19)):F189 z:=by
 change 2048+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem unM (z:wb9) (h:4*((z.x18-z.x19)/2)+2048<=(z.x15-2*z.x19)):qou z:=by
 change 2048+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem VVs (z:wb9) (h:2*z.mix+2560<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F194 z:=by
 rw[max_eq_right e] at h
 change 2560+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem VOS (z:wb9) (h:2*z.mix+2560<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):VXY z:=by
 change 2560+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem VGt (z:wb9) (h:2*z.mix+2560<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F196 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2560+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ui2 (z:wb9) (h:4*z.sr+2688<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F198 z:=by
 rw[max_eq_right e] at h
 change 2688+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ui3 (z:wb9) (h:4*z.sr+2688<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F199 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2688+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem VOK (z:wb9) (h:4*z.sr+12288<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F200 z:=by
 change 3072+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem um5 (z:wb9) (h:2*z.cr+4096<=(z.x15-2*z.x19)):F204 z:=by
 change 4096+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem unN (z:wb9) (h:4*((z.x18-z.x19)/2)+4096<=(z.x15-2*z.x19)):zlc z:=by
 change 4096+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem uAZi (z:wb9) (h:2*z.mix+5120<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F207 z:=by
 rw[max_eq_right e] at h
 change 5120+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem XcF (z:wb9) (h:2*z.mix+5120<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F208 z:=by
 change 5120+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uAZj (z:wb9) (h:2*z.mix+5120<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F209 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5120+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ui4 (z:wb9) (h:4*z.sr+5376<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):VpJ z:=by
 rw[max_eq_right e] at h
 change 5376+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ui5 (z:wb9) (h:4*z.sr+5376<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):Fnx z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5376+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem VZM (z:wb9) (h:4*z.sr+24576<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F215 z:=by
 change 6144+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem uAZk (z:wb9) (h:2*z.mix+10240<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F226 z:=by
 rw[max_eq_right e] at h
 change 10240+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem XhN (z:wb9) (h:2*z.mix+10240<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F227 z:=by
 change 10240+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem Xlf (z:wb9) (h:2*z.mix+10240<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F228 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 10240+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujL (z:wb9) (h:4*z.sr+10752<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F230 z:=by
 rw[max_eq_right e] at h
 change 10752+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujM (z:wb9) (h:4*z.sr+10752<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F231 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 10752+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem XhI (z:wb9) (h:4*z.sr+49152<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F234 z:=by
 change 12288+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem ugb (z:wb9) (h:15000<z.x4):F238 z:=by
 change 15000+((-1)*z.x4)<0
 linear_combination (1:ℚ)*h
theorem ugS (z:wb9) (h:19610<z.x4+z.x5):F242 z:=by
 change 19610+((-1)*z.x4+((-1)*z.x5))<0
 linear_combination (1:ℚ)*h
theorem uf9 (z:wb9) (h:22390<z.x6):jfq z:=by
 change 22390+((-1)*z.x6)<0
 linear_combination (1:ℚ)*h
theorem uAZl (z:wb9) (h:2*z.mix+20480<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F244 z:=by
 rw[max_eq_right e] at h
 change 20480+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem VU4 (z:wb9) (h:2*z.mix+20480<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F245 z:=by
 change 20480+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uAZm (z:wb9) (h:2*z.mix+20480<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F246 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 20480+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujN (z:wb9) (h:4*z.sr+21504<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F247 z:=by
 rw[max_eq_right e] at h
 change 21504+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujO (z:wb9) (h:4*z.sr+21504<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F248 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 21504+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ugA (z:wb9) (h:24100<z.x4+z.x5+z.x6):F249 z:=by
 change 24100+((-1)*z.x4+((-1)*z.x5+((-1)*z.x6)))<0
 linear_combination (1:ℚ)*h
theorem VVR (z:wb9) (h:4*z.sr+98304<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F250 z:=by
 change 24576+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem ugJ (z:wb9) (h:3*z.x27+32500<=2*z.x1+4*(z.x4+z.x5)):F252 z:=by
 change 32500+((-2)*z.x1+(3*z.x27+((-4)*z.x4+((-4)*z.x5))))<=0
 linear_combination (1:ℚ)*h
theorem ujP (z:wb9) (h:4*z.sr+43008<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F256 z:=by
 rw[max_eq_right e] at h
 change 43008+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujQ (z:wb9) (h:4*z.sr+43008<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F257 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 43008+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujR (z:wb9) (h:4*z.sr+86016<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F258 z:=by
 rw[max_eq_right e] at h
 change 86016+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujS (z:wb9) (h:4*z.sr+86016<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F259 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 86016+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ugK (z:wb9) (h:106850+z.x27<z.x1+(z.x4+z.x5)):F260 z:=by
 change 106850+((-1)*z.x1+(z.x27+((-1)*z.x4+((-1)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem ugB (z:wb9) (h:153000<2*z.x14+3*(z.x15-2*z.x19)+2*z.x4+2*z.x5):F261 z:=by
 change 153000+((-2)*z.x14+((-3)*z.x15+(6*z.x19+((-2)*z.x4+((-2)*z.x5)))))<0
 linear_combination (1:ℚ)*h
theorem ugC (z:wb9) (h:348200<z.x1+3*(z.x4+z.x5)):FKB z:=by
 change 348200+((-1)*z.x1+((-3)*z.x4+((-3)*z.x5)))<0
 linear_combination (1:ℚ)*h
theorem uAZn (z:wb9) (h:4*z.x6-2*z.x5-3*z.x4<=z.x10+z.x14-(524288+(z.x18-z.x19)/2)):F263 z:=by
 change 1048576+((-2)*z.x10+((-2)*z.x14+(z.x18+((-1)*z.x19+((-6)*z.x4+((-4)*z.x5+(8*z.x6)))))))<=0
 linear_combination (2:ℚ)*h
theorem u1h (z:wb9) (h:524288+(z.x18-z.x19)/2+2*(z.x15-2*z.x19)<=z.x10/2+(z.x17+z.x15-z.x19)+z.x14+2*z.x6+2*(z.x4+z.x5)):F264 z:=by
 change 1048576+((-1)*z.x10+((-2)*z.x14+(2*z.x15+((-2)*z.x17+(z.x18+((-7)*z.x19+((-4)*z.x4+((-4)*z.x5+((-4)*z.x6)))))))))<=0
 linear_combination (2:ℚ)*h
theorem ugL (z:wb9) (h:1048577+z.x27<4*z.x1+5*(z.x4+z.x5)):F265 z:=by
 change 1048577+((-4)*z.x1+(z.x27+((-5)*z.x4+((-5)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem ugD (z:wb9) (h:1640000<150*z.db+230*z.dt+90*z.x4+183*z.ix):F266 z:=by
 change 1640000+((-150)*z.db+((-230)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem ugE (z:wb9) (h:4380000+8*z.x6<4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)):F267 z:=by
 change 2190000+((-6)*z.x1+((-4)*z.x14+((-3)*z.x15+(6*z.x19+(2*z.x27+((-10)*z.x4+((-10)*z.x5+(4*z.x6+((-2)*z.x8)))))))))<0
 linear_combination (1/2:ℚ)*h
theorem umf (z:wb9) (h:3145727+6*z.x6<8*(z.x1+z.x4+z.x5)+6*(z.x8-z.x27)+6*(z.x4+z.x5)+6*z.x14+8*(z.x15-2*z.x19)):F268 z:=by
 change 3145727+((-8)*z.x1+((-6)*z.x14+((-8)*z.x15+(16*z.x19+(6*z.x27+((-14)*z.x4+((-14)*z.x5+(6*z.x6+((-6)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem ugj (z:wb9) (h:4194303+8*z.x6<4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)):F269 z:=by
 change 4194303+((-12)*z.x1+((-8)*z.x14+((-6)*z.x15+(12*z.x19+(4*z.x27+((-20)*z.x4+((-20)*z.x5+(8*z.x6+((-4)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem ulD (z:wb9) (h:4*z.x6+z.x23<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):zrD z:=by
 change 5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+(2*z.x23+((-20)*z.x4+((-20)*z.x5+(8*z.x6))))))))))<=0
 linear_combination (2:ℚ)*h
theorem zGJ (z:wb9) (h:6*z.x6+z.x23<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):xbX z:=by
 change (5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+(2*z.x23+((-20)*z.x4+((-20)*z.x5+12*z.x6))))))))))<=0
 linarith only [h]
theorem wfc (z:wb9) (hx:0<=z.x6) (h:6*z.x6+z.x23<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):zrD z:=by
 exact ulD z (by linarith only [hx,h])
theorem uhR (z:wb9) (h:4*z.x6+z.x6<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):qYb z:=by
 change 5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+((-20)*z.x4+((-20)*z.x5+(10*z.x6)))))))))<=0
 linear_combination (2:ℚ)*h
theorem zGZ (z:wb9) (h:6*z.x6+(z.x6+z.x23-(z.x15-2*z.x19))<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):xdi z:=by
 change (5242880+((-4)*z.x10+((-2)*z.x14+((-10)*z.x15+((-8)*z.x17+(z.x18+(11*z.x19+(2*z.x23+((-20)*z.x4+((-20)*z.x5+14*z.x6))))))))))<=0
 linarith only [h]
theorem zew (z:wb9) (h:6*z.x6+z.x6<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):qdJ z:=by
 change (5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+((-20)*z.x4+((-20)*z.x5+14*z.x6)))))))))<=0
 linarith only [h]
theorem wet (z:wb9) (hx:0<=z.x6) (h:6*z.x6+z.x6<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):qYb z:=by
 exact uhR z (by linarith only [hx,h])
theorem uAZo (z:wb9) (h:40*524288-40*z.x14+28*((524288+(z.x18-z.x19)/2)-524288)-12*z.x10-50*(z.x17+z.x15-z.x19)+15*(z.x15-2*z.x19)-72*(z.x4+z.x5)+120*z.x6<=0):F272 z:=by
 change 20971520+((-12)*z.x10+((-40)*z.x14+((-35)*z.x15+((-50)*z.x17+(14*z.x18+(6*z.x19+((-72)*z.x4+((-72)*z.x5+(120*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem uApR (z:wb9) (h:44*(524288-z.x14)+16*z.x18-22*z.x19<=12*z.x10+60*z.x17+27*z.x15+4*(-13*z.x6+28*z.x5+30*z.x4)):VEN z:=by
 change 23068672+((-12)*z.x10+((-44)*z.x14+((-27)*z.x15+((-60)*z.x17+(16*z.x18+((-22)*z.x19+((-120)*z.x4+((-112)*z.x5+(52*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem u3r (z:wb9) (h:80*524288-80*z.x14+60*((524288+(z.x18-z.x19)/2)-524288)-40*z.x10-60*(z.x17+z.x15-z.x19)+15*(z.x15-2*z.x19)-200*(z.x4+z.x5)+176*z.x6+16*z.x5<=0):qEd z:=by
 change 41943040+((-40)*z.x10+((-80)*z.x14+((-45)*z.x15+((-60)*z.x17+(30*z.x18+((-200)*z.x4+((-184)*z.x5+(176*z.x6))))))))<=0
 linear_combination (1:ℚ)*h
theorem ury (z:wb9) (h:4*(111*524288-57*z.x14+66*((524288+(z.x18-z.x19)/2)-524288)-52*z.x10-95*(z.x17+z.x15-z.x19)- 260*(z.x4+z.x5)+260*z.x6)+127*(z.x15-2*z.x19)<=0):jCZ z:=by
 change 232783872+((-208)*z.x10+((-228)*z.x14+((-253)*z.x15+((-380)*z.x17+(132*z.x18+((-6)*z.x19+((-1040)*z.x4+((-1040)*z.x5+(1040*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem ugM (z:wb9) (h:0< -0x608c392799400+3601720800*z.x1-80038240*z.back+8753350682*z.x4+34526071400*z.x5+12915231162*z.x6-7225152160*z.db-6883288640*z.dt-3521682560*z.du+8003824000*z.ix-10525441118*z.j):F279 z:=by
 change 849242964675072+(40019120*z.back+(3612576080*z.db+(3441644320*z.dt+(1760841280*z.du+((-4001912000)*z.ix+(5262720559*z.j+((-1800860400)*z.x1+((-4376675341)*z.x4+((-17263035700)*z.x5+((-6457615581)*z.x6))))))))))<0
 linear_combination (1/2:ℚ)*h
theorem uApS (z:wb9) (h:z.JB+z.cash<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):F281 z:=by
 change z.JB+(z.cash+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uApT (z:wb9) (h:z.JB+2*z.cash<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):VC2 z:=by
 change z.JB+(2*z.cash+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem unh (z:wb9) (h:0<=z.back):zS1 z:=by
 change (-1)*z.back<=0
 linear_combination (1:ℚ)*h
theorem uft (z:wb9) (h:0<=z.boost):zfl z:=by
 change (-1)*z.boost<=0
 linear_combination (1:ℚ)*h
theorem u3s (z:wb9) (h:z.boost<=50*z.dt):zkh z:=by
 change z.boost+((-50)*z.dt)<=0
 linear_combination (1:ℚ)*h
theorem uBUC (z:wb9) (h:4*((z.x18-z.x19)/2)+z.cash<=(z.x15-2*z.x19)):F287 z:=by
 change z.cash+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem uAZp (z:wb9) (h:2*z.mix+5*z.cash<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):XlH z:=by
 rw[max_eq_right e] at h
 change 5*z.cash+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem uBUD (z:wb9) (h:2*z.mix+5*z.cash<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F289 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5*z.cash+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uAZq (z:wb9) (h:4*z.sr+21*z.cash<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):VJZ z:=by
 rw[max_eq_right e] at h
 change 21*z.cash+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem uApU (z:wb9) (h:4*z.sr+21*z.cash<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F291 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 21*z.cash+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uej (z:wb9) (h:4*z.cr<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):wfz z:=by
 change 4*z.cr+((-1)*z.x15+((-2)*z.x18+(4*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem udW (z:wb9) (h:0<=z.db):wpN z:=by
 change (-1)*z.db<=0
 linear_combination (1:ℚ)*h
theorem uiY (z:wb9) (h:z.du<=z.db):zom z:=by
 change (-1)*z.db+(z.du)<=0
 linear_combination (1:ℚ)*h
theorem uid (z:wb9) (h:z.g<=z.db):zmd z:=by
 change (-1)*z.db+(z.g)<=0
 linear_combination (1:ℚ)*h
theorem ujr (z:wb9) (h:z.x8-z.x27-(2*z.dt+z.du)<=z.x20):zl4 z:=by
 change (-2)*z.dt+((-1)*z.du+((-1)*z.x20+((-1)*z.x27+(z.x8))))<=0
 linear_combination (1:ℚ)*h
theorem uf5 (z:wb9) (h:0<=z.dt):wek z:=by
 change (-1)*z.dt<=0
 linear_combination (1:ℚ)*h
theorem ulq (z:wb9) (h:z.j<=z.dt):xcS z:=by
 change (-1)*z.dt+(z.j)<=0
 linear_combination (1:ℚ)*h
theorem ui6 (z:wb9) (h:z.dt=0):wyT z:=by
 change z.dt<=0
 linear_combination (1:ℚ)*h
theorem ugu (z:wb9) (h:z.x27+4*z.dt<=z.x8):qpM z:=by
 change 4*z.dt+(z.x27+((-1)*z.x8))<=0
 linear_combination (1:ℚ)*h
theorem udy (z:wb9) (h:0<=z.du):ww7 z:=by
 change (-1)*z.du<=0
 linear_combination (1:ℚ)*h
theorem uiE (z:wb9) (h:0<=z.g):wwT z:=by
 change (-1)*z.g<=0
 linear_combination (1:ℚ)*h
theorem ujs (z:wb9) (h:0<=z.ix):zGb z:=by
 change (-1)*z.ix<=0
 linear_combination (1:ℚ)*h
theorem ufd (z:wb9) (h:z.x8+4*z.ix+z.sl<=z.x1):woQ z:=by
 change 4*z.ix+(z.sl+((-1)*z.x1+(z.x8)))<=0
 linear_combination (1:ℚ)*h
theorem ug3 (z:wb9) (h:0<=z.j):zlQ z:=by
 change (-1)*z.j<=0
 linear_combination (1:ℚ)*h
theorem ueb (z:wb9) (h:z.joint<=(z.x15-2*z.x19)):whW z:=by
 change z.joint+((-1)*z.x15+(2*z.x19))<=0
 linear_combination (1:ℚ)*h
theorem umJ (z:wb9) (h:0<=z.l):zdy z:=by
 change (-1)*z.l<=0
 linear_combination (1:ℚ)*h
theorem uge (z:wb9) (h:z.l<=z.x4):wuB z:=by
 change z.l+((-1)*z.x4)<=0
 linear_combination (1:ℚ)*h
theorem ufe (z:wb9) (h:0<=z.sl):woM z:=by
 change (-1)*z.sl<=0
 linear_combination (1:ℚ)*h
theorem ukz (z:wb9) (h:4*z.sr<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+8*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):VJn z:=by
 rw[max_eq_right e] at h
 change z.sr+((-4)*z.x10+(8*z.x14+(2*z.x15+(8*z.x17+((-20)*z.x18+(24*z.x19))))))<=0
 linear_combination (1/4:ℚ)*h
theorem urz (z:wb9) (h:4*z.sr<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+8*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F315 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19)))<=0
 linear_combination (1/4:ℚ)*h
theorem uer (z:wb9) (h:2*z.sr<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F316 z:=by
 rw[max_eq_right e] at h
 change 2*z.sr+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19))))))<=0
 linear_combination (1:ℚ)*h
theorem um6 (z:wb9) (h:2*z.sr<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):VwG z:=by
 change 2*z.sr+((-5)*z.x15+((-8)*z.x18+(18*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem ues (z:wb9) (h:2*z.sr<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F318 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2*z.sr+((-5)*z.x15+((-4)*z.x18+(14*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uBUE (z:wb9) (h:4*z.trial<=3*(4*((z.x18-z.x19)/2)+(z.x15-2*z.x19))):F319 z:=by
 change 4*z.trial+((-3)*z.x15+((-6)*z.x18+(12*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem udX (z:wb9) (h:z.x8<=z.x1):wro z:=by
 change (-1)*z.x1+(z.x8)<=0
 linear_combination (1:ℚ)*h
theorem ubz (z:wb9) (h:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):zOs z:=by
 change (-1)*z.x10+(2*z.x14+(2*z.x15+(2*z.x17+((-2)*z.x18))))<=0
 linear_combination (1/2:ℚ)*h
theorem u6I (z:wb9) (h:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F326 z:=by
 change z.x10+((-2)*z.x14+((-2)*z.x15+((-2)*z.x17+(2*z.x18))))<0
 linear_combination (1/2:ℚ)*h
theorem udY (z:wb9) (h:z.x11=2*z.x15+2*z.x16+z.x17-z.x18+2*z.x14):wl3 z:=by
 change (-1)*z.x11+(2*z.x14+(2*z.x15+(2*z.x16+(z.x17+((-1)*z.x18)))))<=0
 linear_combination (-1:ℚ)*h
theorem uiN (z:wb9) (h:z.x11=2*z.x15+2*z.x16+z.x17-z.x18+2*z.x14):wmS z:=by
 change z.x11+((-2)*z.x14+((-2)*z.x15+((-2)*z.x16+((-1)*z.x17+(z.x18)))))<=0
 linear_combination (1:ℚ)*h
theorem ud3 (z:wb9) (h:0<=z.x12):wkP z:=by
 change (-1)*z.x12<=0
 linear_combination (1:ℚ)*h
theorem ujf (z:wb9) (h:z.x13=z.x15+2*z.x16):wrX z:=by
 change (-1)*z.x13+(z.x15+(2*z.x16))<=0
 linear_combination (-1:ℚ)*h
theorem uhS (z:wb9) (h:z.x13=z.x15+2*z.x16):zhX z:=by
 change z.x13+((-1)*z.x15+((-2)*z.x16))<=0
 linear_combination (1:ℚ)*h
theorem ueI (z:wb9) (h:4*z.xr<=8*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):wkb z:=by
 change (-1)*z.x15+((-4)*z.x18+(6*z.x19+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem ueC (z:wb9) (h:z.x19<=z.x18):weB z:=by
 change (-1)*z.x18+(z.x19)<=0
 linear_combination (1:ℚ)*h
theorem uuE (z:wb9) (h:z.x20=z.x8-z.x27):xQl z:=by
 change (-1)*z.x20+((-1)*z.x27+(z.x8))<=0
 linear_combination (-1:ℚ)*h
theorem ug5 (z:wb9) (h:z.x20=z.x8-z.x27):wuy z:=by
 change z.x20+(z.x27+((-1)*z.x8))<=0
 linear_combination (1:ℚ)*h
theorem uqA (z:wb9) (h:z.x27<=z.x8):zu1 z:=by
 change z.x27+((-1)*z.x8)<=0
 linear_combination (1:ℚ)*h
theorem udh (z:wb9) (h:0<=z.x4):wjD z:=by
 change (-1)*z.x4<=0
 linear_combination (1:ℚ)*h
theorem ueh (z:wb9) (h:0<=z.x5):wf9 z:=by
 change (-1)*z.x5<=0
 linear_combination (1:ℚ)*h
theorem udt (z:wb9) (h:0<=z.x6):whS z:=by
 change (-1)*z.x6<=0
 linear_combination (1:ℚ)*h
theorem uhm (z:wb9) (h:z.dt=0/\0<344908128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.wgu z.x1 z.x4 z.x5 z.x6 z.back/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<344908128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.wgu z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6)\/283000000<344908128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.wgu z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6))):qU0 z:=by
 unfold ucl.wgu at h
 rcases h with ⟨d,h,b|b|b⟩
 ·left;exact ⟨(by change ((-1379632512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),⟨(by change (16500+((-1)*z.x4+((-1)*z.x5+(-1)*z.x6)))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43474589920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩
 ·right;left;exact ⟨⟨(by change ((-34467112800)+(2009*z.back+(110000*z.x1+(142500*z.x4+(139500*z.x5+(-135475)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-1379632512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩,⟨(by change ((-173779859680)+(11709*z.back+(555120*z.x1+(620980*z.x4+(632908*z.x5+(-690400)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43474589920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩
 ·right;right;exact ⟨⟨(by change ((-1379632512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-1378500512)+(80*z.back+(4400*z.x1+(5700*z.x4+(5580*z.x5+(-5419)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩,⟨(by change ((-43474589920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43439214920)+(2916*z.back+(138780*z.x1+(155245*z.x4+(158227*z.x5+(-172600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩
theorem uml (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):zlR z:=by
 rcases h with v1|v1
 ·exact (Or.inl (xKN z v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (jn8 z v2.1)))
  ·exact (Or.inl (xFI z v2.2))
theorem uCGA (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F967 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),⟨(zzK z v4.2.2),(zP8 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQx z v5.2.1),(_a2 z v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uAez (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xD5 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(zTm z v2.2.2)⟩,⟨(xIo z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(xrm z v3.1),⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(xq4 z v4.1),(zUr z v4.2.2)⟩,⟨(xvX z v4.2.1),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v5.1),⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(xtR z v6.1),(zTr z v6.2.2)⟩,⟨(xwo z v6.2.1),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem jvi (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jZv z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),(_a0 z v3.1)⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),(_a0 z v3.1)⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),(_a0 z v3.1)⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),⟨(zOK z v7.2),(_a0 z v3.1)⟩⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),⟨(zOK z v7.2),(_a0 z v3.1)⟩⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),⟨(zOK z v7.2),(_a0 z v3.1)⟩⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
theorem u0O (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):zPJ z:=by
 have h:=band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (jnq z v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (FeK z v2))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (xJU z v3))))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(Ftb z v3.2),(Ffl z v3.1)⟩)))
theorem uCGB (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F971 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uAvi (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F972 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zTm z v2.2.2),⟨(xIo z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(zUi z v3.2.2),(zf7 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(zUr z v4.2.2),⟨(xvX z v4.2.1),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zSe z v5.2.2),(_a7 z v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zTr z v6.2.2),⟨(xwo z v6.2.1),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qeM z v7.2.2.2),⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(zie z v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),(zMc z v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem jwR (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xr6 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a5 z v1.2.1),(zdA z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(zlX z v1.2.2.2.2)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qWU z v2.2.1),⟨(zf7 z v2.1),(_a1 z v2.2.2.2)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xrH z v3.2),(_a7 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xpt z v4.2.2),(xpV z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(zUG z v5.2.2),(xr0 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zUG z v6.2.2),(_a2 z v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (zHz z v6))))
theorem uwt (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):zy8 z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (FdY z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (xL2 z v2)))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr ⟨(Fp1 z v3),(xsX z v2.1)⟩)))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(xz3 z v3),(xsX z v2.1)⟩)))
theorem u4R (z:wb9) (h:(z.x15-2*z.x19)<2048\/2048<(z.x15-2*z.x19)\/((z.x18-z.x19)/2)<0\/0<((z.x18-z.x19)/2)\/z.joint<=1800\/z.cr<=0):xWq z:=by
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-2048)+(z.x15+((-2)*z.x19))<0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 2048+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change z.x18+((-1)*z.x19)<0;linear_combination (2:ℚ)*v3)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl (by change (-1)*z.x18+(z.x19)<0;linear_combination (2:ℚ)*v4))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl (by change (-1800)+(z.joint)<=0;linear_combination (1:ℚ)*v5))
     ·exact (Or.inr (Or.inl (_a1 z v5)))
theorem u4S (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xnr z:=by
 have h:=band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (VqS z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Fqs z v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(zcA z v3.1),⟨(_a4 z v3.1),(_a0 z v3.2)⟩⟩))
   ·exact (Or.inl (Fs5 z v3))
theorem jRL (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):VQQ z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(zf7 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(qFF z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),(qCv z v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v4)))))
theorem uAvj (z:wb9):F978 z:=Or.inl (show xsP z from le_refl 0)
theorem utf (z:wb9) (h:z.dt=0/\0<344908128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.wgu z.x1 z.x4 z.x5 z.x6 z.back/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<344908128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.wgu z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6)\/283000000<344908128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.wgu z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6))):Vzg z:=by
 unfold ucl.wgu at h
 rcases h with ⟨d,h,b|b|b⟩
 ·left;exact ⟨⟨(by change ((-1379632512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change (16500+((-1)*z.x4+((-1)*z.x5+(-1)*z.x6)))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩,⟨(by change z.dt<=0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43474589920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩
 ·right;left;exact ⟨⟨(by change ((-34467112800)+(2009*z.back+(110000*z.x1+(142500*z.x4+(139500*z.x5+(-135475)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-1379632512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩,⟨(by change z.dt<=0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),⟨(by change ((-173779859680)+(11709*z.back+(555120*z.x1+(620980*z.x4+(632908*z.x5+(-690400)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43474589920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩⟩
 ·right;right;exact ⟨⟨(by change ((-1379632512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-1378500512)+(80*z.back+(4400*z.x1+(5700*z.x4+(5580*z.x5+(-5419)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩,⟨(by change z.dt<=0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),⟨(by change ((-43474589920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43439214920)+(2916*z.back+(138780*z.x1+(155245*z.x4+(158227*z.x5+(-172600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩⟩
theorem uwu (z:wb9) (h:2*(z.x17+z.x14)<=2*z.x16+z.x1-4\/4*(z.x17+z.x14)<=4*z.x16+2*(z.x9+z.x1-z.x13)-z.x12-7):xKC z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change 4+((-1)*z.x1+(2*z.x14+((-2)*z.x16+(2*z.x17))))<=0;linear_combination (1:ℚ)*v1))
 ·exact (Or.inr (by change 7+((-2)*z.x1+(z.x12+(2*z.x13+(4*z.x14+((-4)*z.x16+(4*z.x17+((-2)*z.x9)))))))<=0;linear_combination (1:ℚ)*v1))
theorem uwv (z:wb9) (h:z.x11+4<=z.x1+z.x13\/z.x11+2<=2*z.x12+2*z.x13):qpA z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change 4+((-1)*z.x1+(z.x11+((-1)*z.x13)))<=0;linear_combination (1:ℚ)*v1))
 ·exact (Or.inr (by change 2+(z.x11+((-2)*z.x12+((-2)*z.x13)))<=0;linear_combination (1:ℚ)*v1))
theorem uCGC (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):F982 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (xsl z v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (xrQ z v2.2))
  ·exact (Or.inr (Or.inr (xrS z v2.1)))
theorem uCGD (z:wb9) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F983 z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩)
 ·exact (Or.inl (_a2 z v1))
theorem uCGE (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F984 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(zri z v1.1),(_a0 z v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),⟨(zzK z v4.2.2),(zP8 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQx z v5.2.1),(_a2 z v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uCGF (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F985 z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),⟨(zOK z v7.2),(_a0 z v3.1)⟩⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),⟨(zOK z v7.2),(_a0 z v3.1)⟩⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),⟨(zOK z v7.2),(_a0 z v3.1)⟩⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
theorem u4T (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):jll z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xsl z v1.1),(xLR z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(xrQ z v2.2),(xyF z v2.1)⟩)
  ·exact (Or.inr (Or.inr (xrS z v2.1)))
theorem jTT (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):F987 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(FBY z v1.1),⟨(xTi z v1.2),(FeM z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(xQ3 z v2.1),(jRo z v2.2)⟩))
  ·exact (Or.inr (Or.inr ⟨(FAK z v2.2),(xxt z v2.1)⟩))
theorem uAvk (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F988 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uAvl (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F989 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(zTm z v2.2.2)⟩,⟨(xIo z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(zUi z v3.2.2),(zf7 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(zUr z v4.2.2),⟨(xvX z v4.2.1),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v5.1),⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zTr z v6.2.2),⟨(xwo z v6.2.1),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uCGG (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F990 z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),(_a0 z v3.1)⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),(_a0 z v3.1)⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),(_a0 z v3.1)⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),(_a0 z v3.1)⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),(_a0 z v3.1)⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),(_a0 z v3.1)⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
theorem uyj (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):VE9 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (xLR z v1.2))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (xyF z v2.1))
  ·exact (Or.inr (Or.inr (xrS z v2.1)))
theorem Vwk (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Fdw z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a5 z v1.2.1),⟨(zdA z v1.1),(_a1 z v1.2.2.2.1)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qWU z v2.2.1),⟨(zf7 z v2.1),(_a1 z v2.2.2.2)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xrH z v3.2),(_a7 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xpt z v4.2.2),(xpV z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(zUG z v5.2.2),(xr0 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zUG z v6.2.2),(_a2 z v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (zHz z v6))))
theorem uCGH (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F993 z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (jHu z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (xL2 z v2))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(Fbp z v2.1),(jfw z v3)⟩))
   ·exact (Or.inr (Or.inr (Or.inl (Fbp z v2.1))))
theorem uww (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xA2 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xTi z v1.2),(FeM z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(xQ3 z v2.1),(jRo z v2.2)⟩)
  ·exact (Or.inr (Or.inr (xxt z v2.1)))
theorem uAvm (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):VIS z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xsl z v1.1),(xLR z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(xrQ z v2.2),(xyF z v2.1)⟩)
  ·exact (Or.inr (Or.inr (xrS z v2.1)))
theorem uCGI (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Xip z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(zf7 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(qFF z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),(qCv z v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v4)))))
theorem jXG (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):jEV z:=by
 rcases h with v1|v1
 ·exact (Or.inl (xTi z v1.2))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (xQ3 z v2.1))
  ·exact (Or.inr (Or.inr (xxt z v2.1)))
theorem VTp (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):XiQ z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a5 z v1.2.1),⟨(zf7 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(qFF z v2.2.1),⟨(_a4 z v2.1),(_a1 z v2.2.2.2)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),(qCv z v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v4)))))
theorem uCGJ (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):VXl z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQx z v5.2.1),(_a2 z v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uAep (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FyC z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
theorem uqG (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):wrH z:=by
 rcases h with v1|v1
 ·exact (Or.inl (xKN z v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (jn8 z v2.1)))
  ·exact (Or.inl (xFI z v2.2))
theorem uCEf (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FMl z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQx z v5.2.1),⟨(Fei z v5.2.2.2),(_a2 z v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uCEg (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FAr z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(ztr z v2.1),(_a8 z v2.1)⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (xrm z v3.1))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (xq4 z v4.1))))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a9 z v5.1)))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (xtR z v6.1)))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zcA z v7.1))))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl (_a6 z v9))))
         ·exact (Or.inr (Or.inl (zMc z v9)))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uCEh (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1004 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zTm z v2.2.2),⟨(xIo z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(zUi z v3.2.2),(zf7 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(zUr z v4.2.2),⟨(xvX z v4.2.1),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zSe z v5.2.2),(_a7 z v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zTr z v6.2.2),⟨(xwo z v6.2.1),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(zie z v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),(zMc z v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uyi (z:wb9) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):zqx z:=by
 have h:=band.upper16x74 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change 34368+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·exact (Or.inr (Or.inr (qTn z v1.1)))
  ·exact (Or.inr (Or.inl ⟨(qTn z v1.1),(FaF z v2)⟩))
theorem u18 (z:wb9) (h:z.dt=0/\0<344908128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.wgu z.x1 z.x4 z.x5 z.x6 z.back/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<344908128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.wgu z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6)\/283000000<344908128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.wgu z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6))):Vwn z:=by
 unfold ucl.wgu at h
 rcases h with ⟨d,h,b|b|b⟩
 ·left;exact ⟨(by change ((-1379632512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43474589920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩
 ·right;left;exact ⟨(by change ((-1379632512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43474589920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩
 ·right;right;exact ⟨(by change ((-1379632512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43474589920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩
theorem uCEi (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jwL z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a5 z v1.2.1),(zdA z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qWU z v2.2.1),(zf7 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xrH z v3.2),(_a7 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xpt z v4.2.2),(xpV z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(zUG z v5.2.2),(xr0 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zUG z v6.2.2),(_a2 z v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (zHz z v6))))
theorem uAvQ (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):F1008 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (xTi z v1.2))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (xQ3 z v2.1))
  ·exact (Or.inr (Or.inr (Vsl z v2.1)))
theorem uCEj (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FSA z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(zf7 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(qFF z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),⟨(xUh z v4.2.2),(qCv z v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v4)))))
theorem uws (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):zVY z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xLR z v1.2),(xKN z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(xyF z v2.1),(jn8 z v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(xFI z v2.2),(xrS z v2.1)⟩))
theorem usA (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):zwV z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xTi z v1.2),(FeM z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(xQ3 z v2.1),(jRo z v2.2)⟩)
  ·exact (Or.inr (Or.inr (Vsl z v2.1)))
theorem uCEk (z:wb9) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xGY z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(_a5 z v1.2.1),(_a4 z v1.1)⟩)
 ·exact (Or.inl (_a2 z v1))
theorem u2A (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):qiO z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xsl z v1.1),⟨(xLR z v1.2),(xKN z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(xrQ z v2.2),⟨(xyF z v2.1),(jn8 z v2.1)⟩⟩))
  ·exact (Or.inr (Or.inr ⟨(xFI z v2.2),⟨(xrS z v2.1),(Fa2 z v2.1)⟩⟩))
theorem xY2 (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):qRl z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xsl z v1.1),(xLR z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(xrQ z v2.2),(xyF z v2.1)⟩)
  ·exact (Or.inr (Or.inr ⟨(xrS z v2.1),(Fa2 z v2.1)⟩))
theorem uCEl (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xK2 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),⟨(zzK z v4.2.2),(zP8 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQx z v5.2.1),⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uCEm (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FiF z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(qKL z v2.2.1)⟩,⟨(zTm z v2.2.2),⟨(xIo z v2.2.1),(_a8 z v2.1)⟩⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨⟨(xrm z v3.1),(qQZ z v3.2.1)⟩,⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(xq4 z v4.1),(qSM z v4.2.1)⟩,⟨(zUr z v4.2.2),⟨(xvX z v4.2.1),(zVw z v4.1)⟩⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(qUt z v5.2.1)⟩,⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(xtR z v6.1),(zTr z v6.2.2)⟩,⟨(xwo z v6.2.1),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qeM z v7.2.2.2),⟨(zcA z v7.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uCEn (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1017 z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),(_a0 z v3.1)⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),(_a0 z v3.1)⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),(_a0 z v3.1)⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),(_a0 z v3.1)⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),(_a0 z v3.1)⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),(_a0 z v3.1)⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),(_a0 z v3.1)⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),(_a0 z v3.1)⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),(_a0 z v3.1)⟩)))))
theorem uCEo (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Fo9 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uCEp (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jAT z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qKL z v2.2.1),(zTm z v2.2.2)⟩,⟨(xIo z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(qQZ z v3.2.1),⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(zUr z v4.2.2),⟨(xvX z v4.2.1),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zSe z v5.2.2),(_a7 z v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(jtn z v6.2.1),(zTr z v6.2.2)⟩,⟨(xwo z v6.2.1),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qeM z v7.2.2.2),⟨(jfT z v7.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(zie z v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),(zMc z v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uCEq (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FQC z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v2.2.1),⟨(zdA z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (qgh z v5.2.2.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem VGI (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jrr z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),⟨(zzK z v4.2.2),(zP8 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQx z v5.2.1),(_a2 z v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uCEr (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jhn z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(qKL z v2.2.1)⟩,⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨⟨(xrm z v3.1),(qQZ z v3.2.1)⟩,⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(xq4 z v4.1),(qSM z v4.2.1)⟩,⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(qUt z v5.2.1)⟩,⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(xtR z v6.1),(jtn z v6.2.1)⟩,⟨(zTr z v6.2.2),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(jfT z v7.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uCEs (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):VyJ z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),⟨(zzK z v4.2.2),(zP8 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQx z v5.2.1),⟨(Fei z v5.2.2.2),(_a2 z v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uCEt (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Fwo z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(qKL z v2.2.1)⟩,⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨⟨(xrm z v3.1),(qQZ z v3.2.1)⟩,⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(xq4 z v4.1),(qSM z v4.2.1)⟩,⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(qUt z v5.2.1)⟩,⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(xtR z v6.1),(jtn z v6.2.1)⟩,⟨(zTr z v6.2.2),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(jfT z v7.2.1),⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem FLr (z:wb9) (h:(z.x15-2*z.x19)<512\/512<(z.x15-2*z.x19)\/z.joint<=64):qqH z:=by
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 512+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inr (qWU z v2)))
theorem uAeq (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Vrg z:=by
 have h:=band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (jnq z v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (FeK z v2))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (xJU z v3))))
   ·exact (Or.inr (Or.inr (Or.inl (Ffl z v3.1))))
theorem uCEv (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Vv3 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zf3 z v5))))))
theorem uCEw (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Vfa z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(ztr z v2.1),(qKL z v2.2.1)⟩,⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qQZ z v3.2.1),⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨(qSM z v4.2.1),⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(qUt z v5.2.1)⟩,⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(jtn z v6.2.1),⟨(zTr z v6.2.2),(zUc z v6.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(jfT z v7.2.1),(_a4 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8))))))))))
theorem uAvS (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xGg z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (zp5 z v1))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (zp5 z v1))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (zp5 z v1))))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (_a2 z v2))
   ·rcases v3 with v4|v4
    ·exact (Or.inl (_a2 z v2))
    ·exact (Or.inl (_a2 z v2))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩))
      ·exact (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩)))
       ·exact (Or.inr (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩)))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQm z v6.1),(_a0 z v3.1)⟩))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQm z v6.1),(_a0 z v3.1)⟩))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQm z v6.1),(_a0 z v3.1)⟩))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zrs z v7.1),(_a0 z v3.1)⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zrs z v7.1),(_a0 z v3.1)⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zrs z v7.1),(_a0 z v3.1)⟩)))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩))))))
theorem uAer (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xFC z:=by
 have h:=band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (jnq z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl (FeK z v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (xJU z v3))
   ·exact (Or.inr (Or.inl ⟨(Ftb z v3.2),(Ffl z v3.1)⟩))
theorem uAvT (z:wb9) (h:(z.x15-2*z.x19)<=4608\/12032<=(z.x15-2*z.x19)\/1000*z.joint<=899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash\/(4096<=z.cash/\10752<=(z.x15-2*z.x19))\/(4096<=z.cash/\10240<=(z.x15-2*z.x19)/\4*((z.x18-z.x19)/2)+8192<=(z.x15-2*z.x19))):jpy z:=by
 rcases h with v1|v1
 ·exact (Or.inl (jnq z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (FeK z v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (Fkl z v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xD9 z v4.1),(Fu0 z v4.2)⟩))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(xD9 z v4.1),⟨(by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v4.2.2),(Ffl z v4.2.1)⟩⟩))))
theorem uCEx (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FiD z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),(_a1 z v2.2.2.2)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zf3 z v5))))))
theorem uCEy (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FTb z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(zTm z v2.2.2),⟨(xIo z v2.2.1),(_a8 z v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zUi z v3.2.2),(zf7 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨(zUr z v4.2.2),⟨(xvX z v4.2.1),(zVw z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zSe z v5.2.2),(_a7 z v5.1)⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(zTr z v6.2.2),⟨(xwo z v6.2.1),(zUc z v6.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨(qeM z v7.2.2.2),⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(zie z v8.2.1)⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zie z v8.2.1),(zMc z v9)⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8))))))))))
theorem uCEz (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Vhe z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a5 z v1.2.1),⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQx z v5.2.1),(_a2 z v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zf3 z v5))))))
theorem uCE0 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):VcH z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(ztr z v2.1),(qKL z v2.2.1)⟩,⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(xrm z v3.1),(qQZ z v3.2.1)⟩,⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨⟨(xq4 z v4.1),(qSM z v4.2.1)⟩,⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(qUt z v5.2.1)⟩,⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(xtR z v6.1),(jtn z v6.2.1)⟩,⟨(zTr z v6.2.2),(zUc z v6.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(jfT z v7.2.1),(_a4 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8))))))))))
theorem uCE1 (z:wb9):FM2 z:=Or.inr (Or.inl (show xsP z from le_refl 0))
theorem uCE2 (z:wb9) (h:(z.x15-2*z.x19)<=4608\/12032<=(z.x15-2*z.x19)\/1000*z.joint<=899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash\/(4096<=z.cash/\10752<=(z.x15-2*z.x19))\/(4096<=z.cash/\10240<=(z.x15-2*z.x19)/\4*((z.x18-z.x19)/2)+8192<=(z.x15-2*z.x19))):FWN z:=by
 rcases h with v1|v1
 ·exact (Or.inl (jnq z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (FeK z v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (Fkl z v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xD9 z v4.1),(Fu0 z v4.2)⟩))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(xD9 z v4.1),(Ffl z v4.2.1)⟩))))
theorem uCE3 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Vrv z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a5 z v1.2.1),⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zf3 z v5))))))
theorem uCE4 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FC3 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(qKL z v2.2.1),⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qQZ z v3.2.1),⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨(qSM z v4.2.1),⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qUt z v5.2.1),⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(zTr z v6.2.2),(zUc z v6.1)⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨(qeM z v7.2.2.2),⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(zie z v8.2.1)⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zie z v8.2.1),(zMc z v9)⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8))))))))))
theorem uAvU (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):VzQ z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uCE5 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jAI z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(qKL z v2.2.1)⟩,⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(qQZ z v3.2.1),⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(qSM z v4.2.1),⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(qUt z v5.2.1)⟩,⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(jtn z v6.2.1),⟨(zTr z v6.2.2),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(jfT z v7.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uCE6 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FtV z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(qKL z v2.2.1)⟩,⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨⟨(xrm z v3.1),(qQZ z v3.2.1)⟩,⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(xq4 z v4.1),(qSM z v4.2.1)⟩,⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(qUt z v5.2.1)⟩,⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xtR z v6.1),⟨(zTr z v6.2.2),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uCE7 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1043 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQx z v5.2.1),(qgh z v5.2.2.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uCE8 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1044 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qKL z v2.2.1),⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(qQZ z v3.2.1),⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(qSM z v4.2.1),⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qUt z v5.2.1),⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zTr z v6.2.2),(zUc z v6.1)⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qeM z v7.2.2.2),(_a4 z v7.1)⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(zie z v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),(zMc z v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uAvV (z:wb9) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jez z:=by
 have h:=band.upper16x74 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change 34368+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·exact (Or.inr (Or.inr ⟨(qTn z v1.1),(jBI z v2)⟩))
  ·exact (Or.inr (Or.inl ⟨(qTn z v1.1),(FaF z v2)⟩))
theorem uAvW (z:wb9):F1046 z:=Or.inr (Or.inl (show xsP z from le_refl 0))
theorem uCE9 (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):F1047 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(FBY z v1.1),(xTi z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (xQ3 z v2.1)))
  ·exact (Or.inr (Or.inr (FAK z v2.2)))
theorem uAvX (z:wb9) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Fip z:=by
 have h:=band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (xIf z v1))
  ·exact (Or.inl (xIf z v1))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (qTn z v1.1)))
   ·exact (Or.inr (Or.inr (qTn z v1.1)))
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(qTn z v1.1),(FaF z v2)⟩))
   ·exact (Or.inr (Or.inl ⟨(qTn z v1.1),(FaF z v2)⟩))
theorem uCFA (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):qZS z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xsl z v1.1),(xKN z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(xrQ z v2.2),(jn8 z v2.1)⟩))
  ·exact (Or.inr (Or.inr (xFI z v2.2)))
theorem FQt (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jko z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a5 z v1.2.1),(zdA z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qWU z v2.2.1),(zf7 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xrH z v3.2),(_a7 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xpt z v4.2.2),(xpV z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(zUG z v5.2.2),(xr0 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zUG z v6.2.2),(_a2 z v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (zHz z v6))))
theorem uCFB (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):F1051 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xTi z v1.2),(FeM z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(xQ3 z v2.1),(jRo z v2.2)⟩)
  ·exact (Or.inr (Or.inr (Vsl z v2.1)))
theorem uCFC (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1052 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a5 z v1.2.1),(zdA z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qWU z v2.2.1),(zf7 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v3.1),(xrH z v3.2)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-2560)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),⟨(xpt z v4.2.2),(xpV z v4.1)⟩⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(zUG z v5.2.2),(xr0 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zUG z v6.2.2),(_a2 z v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (zHz z v6))))
theorem uCFD (z:wb9):F1053 z:=Or.inr (Or.inr ((show xsP z from le_refl 0)))
theorem uCFE (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1054 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a5 z v1.2.1),(zdA z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qWU z v2.2.1),(zf7 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v3.1),(xrH z v3.2)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xpt z v4.2.2),(xpV z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-3584)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(zUG z v5.2.2),(xr0 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(jnq z v6.2.1),⟨(zUG z v6.2.2),(_a2 z v6.1)⟩⟩))
      ·exact (Or.inr (Or.inr (Or.inl (zHz z v6))))
theorem uCFF (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FDd z:=by
 have h:=band.p32 rfl
 rcases h with v1|v1
 ·exact (Or.inl (Vrz z v1.2.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (VsQ z v2.2.1))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(jla z v3.2.2.1),⟨(Viy z v3.2.1),(FpD z v3.2.2.2)⟩⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Fp1 z v4.2.1),(FE2 z v4.2.2.2)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (FWZ z v5.1)))))
     ·exact (Or.inr (Or.inl (Vxx z v5)))
theorem uCFG (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jIn z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (jHu z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (xL2 z v2))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(Fbp z v2.1),(jfw z v3)⟩))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(jla z v3),(Fbp z v2.1)⟩)))
theorem Vil (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):zRH z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (FdY z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (xL2 z v2)))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(Fp1 z v3),(xsX z v2.1)⟩)))
   ·exact (Or.inr (Or.inr (Or.inr ⟨(xz3 z v3),(xsX z v2.1)⟩)))
theorem uAvY (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xeV z:=by
 have h:=band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (VqS z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Fqs z v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(zcA z v3.1),(_a0 z v3.2)⟩)
   ·exact (Or.inr (Or.inl (Fs5 z v3)))
theorem uAvZ (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xao z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (jHu z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (xL2 z v2))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(Fbp z v2.1),(jfw z v3)⟩)))
   ·exact (Or.inr (Or.inl ⟨(jla z v3),(Fbp z v2.1)⟩))
theorem uCFH (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FwY z:=by
 have h:=band.p32 rfl
 rcases h with v1|v1
 ·exact (Or.inl (Vrz z v1.2.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (VsQ z v2.2.1))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(Viy z v3.2.1),(FpD z v3.2.2.2)⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Fp1 z v4.2.1),(FE2 z v4.2.2.2)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (FWZ z v5.1)))))
     ·exact (Or.inr (Or.inl (Vxx z v5)))
theorem uCFI (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jmY z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(zf7 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(qFF z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v3.1),⟨(qSn z v3.2),(zrs z v3.1)⟩⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),⟨(xUh z v4.2.2),(qCv z v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v4)))))
theorem xYQ (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):qSa z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(zf7 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(qFF z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),⟨(xUh z v4.2.2),(qCv z v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v4)))))
theorem uCFJ (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1063 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(qFF z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),⟨(xUh z v4.2.2),(qCv z v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v4)))))
theorem uCFK (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1064 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a5 z v1.2.1),⟨(zf7 z v1.1),(zlX z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(qFF z v2.2.1),(_a4 z v2.1)⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),(qCv z v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v4)))))
theorem uCFL (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1065 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(zf7 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(qFF z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v3.1),⟨(qSn z v3.2),(zrs z v3.1)⟩⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(qMa z v4.2.1),(by change (-4096)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩,⟨(xUh z v4.2.2),(qCv z v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v4)))))
theorem uAva (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):FUv z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xsl z v1.1),⟨(xLR z v1.2),(xKN z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(xrQ z v2.2),(xyF z v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(xFI z v2.2),⟨(xrS z v2.1),(Fa2 z v2.1)⟩⟩))
theorem VHx (z:wb9) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):qYa z:=by
 have h:=band.price64 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-2304)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (xL2 z v2))
  ·rcases v2.2.1 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr ⟨(by change (-9344)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3),(FgY z v2.2.2.2)⟩)))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(FgY z v2.2.2.2),(by change 25*z.joint+((-13)*z.x15+(26*z.x19))<=0;linear_combination (1:ℚ)*v3)⟩)))
theorem uCFN (z:wb9) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xxT z:=by
 have h:=band.narrow64x74 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inl (xZ3 z v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (jwm z v3))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (jpp z v4))))))
    ·rcases v4 with v5|v5
     ·rcases v5.1 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(Fds z v5.2),(jzn z v6)⟩)))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Fds z v5.2),(jeA z v6)⟩))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (juP z v5))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl (xZ3 z v3)))
   ·rcases v3 with v4|v4
    ·exact (Or.inl (jwm z v4))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (jpp z v5))))))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(Fds z v6.2),(jzn z v7)⟩)))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Fds z v6.2),(jeA z v7)⟩))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (juP z v6))))))
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl (xZ3 z v3)))
   ·rcases v3 with v4|v4
    ·exact (Or.inl (jwm z v4))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (jpp z v5))))))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(Fds z v6.2),(jzn z v7)⟩)))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Fds z v6.2),(jeA z v7)⟩))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (juP z v6))))))
theorem XeW (z:wb9) (h:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):qNH z:=by
 rcases h.1 with v1|v1
 ·exact (Or.inl (by change (-7000)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 13568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-20480)+(11*z.joint+((-3)*z.x15+(6*z.x19)))<=0;linear_combination (1:ℚ)*v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v4.2),(by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-8448)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v5.1)⟩)))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2.2.1),(by change (-8960)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.2.1)⟩,⟨(by change 1024+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v6.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v7.2.2.1),⟨(by change 1024+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v7.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v7.1)⟩⟩)))))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1),(by change 9472+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.2.1)⟩⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-53247)+(13*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1),(by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.2.1)⟩⟩))))))))
theorem uCFP (z:wb9) (h:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):jCQ z:=by
 rcases h.1 with v1|v1
 ·exact (Or.inl (by change (-7000)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 13568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-20480)+(11*z.joint+((-3)*z.x15+(6*z.x19)))<=0;linear_combination (1:ℚ)*v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v4.2),(by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-8448)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v5.1)⟩)))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2.2.1),(by change (-8960)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.2.1)⟩,⟨(by change 1024+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v6.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v7.2.2.1),⟨(by change 1024+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v7.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v7.1)⟩⟩)))))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1)⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-53247)+(13*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1),(by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.2.1)⟩⟩))))))))
theorem uCFQ (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1071 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(qKL z v2.2.1)⟩,⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(qQZ z v3.2.1),⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(qSM z v4.2.1),⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(qUt z v5.2.1)⟩,⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zTr z v6.2.2),(zUc z v6.1)⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uCFR (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1072 z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zrs z v7.1),(_a0 z v3.1)⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zrs z v7.1),(_a0 z v3.1)⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zrs z v7.1),(_a0 z v3.1)⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))
theorem uCFS (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Vke z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (zf3 z v5))))
theorem uCFT (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1074 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(zTm z v2.2.2)⟩,⟨(xIo z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(zUi z v3.2.2),(zf7 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(zUr z v4.2.2),⟨(xvX z v4.2.1),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v5.1),⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zTr z v6.2.2),⟨(xwo z v6.2.1),(zUc z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zcA z v7.1),⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uCFU (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1075 z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zp5 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zqk z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),(_a7 z v4.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),(_a7 z v4.1)⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),(_a7 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),(_a4 z v5.1)⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),(_a4 z v5.1)⟩))
       ·exact (Or.inr (Or.inl ⟨(zcA z v5.1),(_a4 z v5.1)⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl (zuK z v6.2))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl (zuK z v6.2))))
        ·exact (Or.inr (Or.inr (Or.inl (zuK z v6.2))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),(zOK z v7.2)⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),(zOK z v7.2)⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),(zOK z v7.2)⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),(zuE z v7.1)⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),(zuE z v7.1)⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),(zuE z v7.1)⟩)))))
theorem uCFV (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1076 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zMN z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qKL z v2.2.1),⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(qQZ z v3.2.1),⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(qSM z v4.2.1),⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qUt z v5.2.1),⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zTr z v6.2.2),(zUc z v6.1)⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qeM z v7.2.2.2),⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(zie z v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(zie z v8.2.1),(zMc z v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zMQ z v8)))))
theorem uCFW (z:wb9) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1077 z:=by
 have h:=band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (jm7 z v2))
  ·exact (Or.inr (jDC z v2))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (jm7 z v3))
   ·exact (Or.inr (jDC z v3))
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (jm7 z v3))
   ·exact (Or.inr (jDC z v3))
theorem uCFX (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jj5 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨⟨(zQx z v5.2.1),(Fei z v5.2.2.2)⟩,⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uAvb (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):qvw z:=by
 have h:=band.middle128 rfl
 rcases h with v1|v1
 ·exact (Or.inl (zQx z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr ⟨(by change 2000+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v2.2),(zf3 z v2.1)⟩))
theorem jOU (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):zql z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (_a6 z v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl (xSl z v3)))
   ·exact (Or.inl (xRR z v3))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (_a6 z v3)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl (xSl z v4)))
    ·exact (Or.inl (xRR z v4))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (_a6 z v4)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (xSl z v5)))
     ·exact (Or.inl (xRR z v5))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (_a6 z v5)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl (xSl z v6)))
      ·exact (Or.inl (xRR z v6))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (_a6 z v6)))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl (xSl z v7)))
       ·exact (Or.inl (xRR z v7))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (_a6 z v7)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inl (xSl z v8)))
        ·exact (Or.inl (xRR z v8))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (_a6 z v8)))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inl (xSl z v9)))
         ·exact (Or.inl (xRR z v9))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (_a6 z v8)))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inl (xSl z v9)))
         ·exact (Or.inl (xRR z v9))
theorem uAet (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):qFH z:=by
 have h:=band.wedge73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (zQx z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-176)*z.x15+(352*z.x19)))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr (by change 8448+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem uAvc (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1082 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),(zri z v1.1)⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),(zdA z v2.1)⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (qgh z v5.2.2.1)))
     ·exact (Or.inl (zf3 z v5))
theorem uCFY (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FjF z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(zri z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),⟨(zdA z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),⟨(zzK z v4.2.2),(zP8 z v4.1)⟩⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a2 z v5.1)))
     ·exact (Or.inl (zf3 z v5))
theorem uAvd (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1084 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(zri z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),⟨(zdA z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(zQx z v5.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uAeu (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):FQr z:=by
 rcases h with v1|v1
 ·exact (Or.inl (xsl z v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (xrQ z v2.2))
  ·exact (Or.inr (Fa2 z v2.1))
theorem uCFZ (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FEF z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zdA z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(qWU z v2.2.1),(zf7 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(xrH z v3.2),(_a7 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xpt z v4.2.2),(xpV z v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(zUG z v5.2.2),(xr0 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zUG z v6.2.2),(_a2 z v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v6)))))))
theorem VBz (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):zEJ z:=by
 have h:5120<(z.x15-2*z.x19)\/((z.x18-z.x19)/2)=0\/1024*z.joint<=30783+139*(z.x15-2*z.x19):=by
  rcases lt_or_ge 5120 (z.x15-2*z.x19) with h|h
  ·exact .inl h
  ·exact .inr (band.pole256x73 rfl h)
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2))
  ·exact (Or.inr (Or.inr (by change (-30783)+(1024*z.joint+((-139)*z.x15+(278*z.x19)))<=0;linear_combination (1:ℚ)*v2)))
theorem uAev (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xgt z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xTi z v1.2),(FeM z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(xQ3 z v2.1),(jRo z v2.2)⟩)
  ·exact (Or.inr (Or.inr ⟨(xxt z v2.1),(Vsl z v2.1)⟩))
theorem VSI (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):zHJ z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (FdY z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (xL2 z v2))))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (xsX z v2.1))))
   ·exact (Or.inr (Or.inl ⟨(xz3 z v3),(xsX z v2.1)⟩))
theorem u7N (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):ze8 z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (FdY z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (xL2 z v2))))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(Fp1 z v3),(xsX z v2.1)⟩)))
   ·exact (Or.inr (Or.inl ⟨(xz3 z v3),(xsX z v2.1)⟩))
theorem uCFa (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1091 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(zf7 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a4 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (zrs z v3.1)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xUh z v4.2.2),(qCv z v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (zHz z v4))))
theorem uCFb (z:wb9) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jcP z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(_a5 z v1.2.1),⟨(_a4 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)
 ·exact (Or.inl (_a2 z v1))
theorem uCFc (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xEv z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),⟨(zzK z v4.2.2),(zP8 z v4.1)⟩⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a2 z v5.1)))
     ·exact (Or.inl (zf3 z v5))
theorem uAew (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xYc z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (FdY z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (xL2 z v2))))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl (xsX z v2.1)))
   ·exact (Or.inr (Or.inl (xsX z v2.1)))
theorem uCFd (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):FPm z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xsl z v1.1),⟨(xLR z v1.2),(xKN z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(xrQ z v2.2),(xyF z v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(xFI z v2.2),(xrS z v2.1)⟩))
theorem uCFe (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1096 z:=by
 have h:=band.band66 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-5504)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 7424+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inr (by change 5568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1)))
theorem uCFf (z:wb9) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jJZ z:=by
 have h:=band.medium68 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-2432)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 7040+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr ⟨(FdY z v2.2.1),(by change 4*z.joint+((-3)*z.x15+(6*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2)⟩))
theorem uCFg (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1098 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uvs (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):zH6 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xLR z v1.2),(xKN z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(xyF z v2.1),(jn8 z v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(xFI z v2.2),⟨(xrS z v2.1),(Fa2 z v2.1)⟩⟩))
theorem uCFh (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xIT z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(zri z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),⟨(zdA z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(zQx z v5.2.1),⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCFi (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1101 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(xAG z v1.1),(_a5 z v1.2.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a3 z v3.2))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCFj (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1102 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(xAG z v1.1),⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zQI z v2.1),⟨(_a3 z v2.2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a3 z v3.2))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCFk (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FUR z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(xAG z v1.1),(_a5 z v1.2.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(zQx z v5.2.1),⟨(Fei z v5.2.2.2),(_a2 z v5.1)⟩⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCFl (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jId z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (zMN z v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(qKL z v2.2.1)⟩,⟨(zTm z v2.2.2),(_a8 z v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(xrm z v3.1),(qQZ z v3.2.1)⟩,⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(xq4 z v4.1),(qSM z v4.2.1)⟩,⟨(zUr z v4.2.2),(zVw z v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(qUt z v5.2.1)⟩,⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(xtR z v6.1),(jtn z v6.2.1)⟩,⟨(zTr z v6.2.2),(zUc z v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(jfT z v7.2.1),(_a4 z v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩))
         ·exact (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩)
        ·exact (Or.inr (Or.inr (Or.inl (zMQ z v8))))
theorem uAve (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jy2 z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (zp5 z v1))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (zp5 z v1))
   ·exact (Or.inl (zp5 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inl (zqk z v3)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (zqk z v3)))
     ·exact (Or.inr (Or.inl (zqk z v3)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v4.1),(jUC z v4.2)⟩,⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v4.1),(jUC z v4.2)⟩,⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v4.1),(jUC z v4.2)⟩,⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(zcA z v5.1),(jTm z v5.2)⟩,⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(zcA z v5.1),(jTm z v5.2)⟩,⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(zcA z v5.1),(jTm z v5.2)⟩,⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))))
theorem uCFm (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):VyE z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(xAG z v1.1),(_a5 z v1.2.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(zQx z v5.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCFn (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FBV z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (zMN z v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ztr z v2.1),(zTm z v2.2.2)⟩,⟨(xIo z v2.2.1),(_a8 z v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xrm z v3.1),⟨(zUi z v3.2.2),(zf7 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(xq4 z v4.1),(zUr z v4.2.2)⟩,⟨(xvX z v4.2.1),(zVw z v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v5.1),⟨(zSe z v5.2.2),(_a7 z v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(xtR z v6.1),(zTr z v6.2.2)⟩,⟨(xwo z v6.2.1),(zUc z v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(qeM z v7.2.2.2),(zcA z v7.1)⟩,⟨(qUd z v7.2.2.1),(_a4 z v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(_a6 z v9),⟨(zie z v8.2.1),(zCS z v8.1)⟩⟩))
         ·exact (Or.inl ⟨(zie z v8.2.1),⟨(zMc z v9),(zCS z v8.1)⟩⟩)
        ·exact (Or.inr (Or.inr (Or.inl (zMQ z v8))))
theorem uCFo (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FAE z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (zp5 z v1))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (zp5 z v1))
   ·exact (Or.inl (zp5 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inl (zqk z v3)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (zqk z v3)))
     ·exact (Or.inr (Or.inl (zqk z v3)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zcA z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qix z v7.1),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))))
theorem uCFp (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):VCu z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(zQx z v5.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCFq (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xfu z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(qWU z v2.2.1),(zf7 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(xrH z v3.2),(_a7 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xpt z v4.2.2),(xpV z v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(zUG z v5.2.2),(xr0 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zUG z v6.2.2),(_a2 z v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v6)))))))
theorem u0M (z:wb9) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):zNS z:=by
 rcases h with v1|v1
 ·exact (Or.inl (FeM z v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (jRo z v2.2))
  ·exact (Or.inr (Or.inr (Vsl z v2.1)))
theorem uCFr (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):ql7 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(zf7 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(qFF z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),⟨(xUh z v4.2.2),(qCv z v4.1)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (zHz z v4))))
theorem uCFs (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1113 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a5 z v1.2.1),⟨(zf7 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(qFF z v2.2.1),⟨(_a4 z v2.1),(_a1 z v2.2.2.2)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),(qCv z v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (zHz z v4))))
theorem uCFt (z:wb9) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FHA z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(_a5 z v1.2.1),⟨(_a4 z v1.1),(zlX z v1.2.2.2.2)⟩⟩)
 ·exact (Or.inl (_a2 z v1))
theorem uAvf (z:wb9) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):joS z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(_a5 z v1.2.1),⟨(_a1 z v1.2.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)
 ·exact (Or.inl (_a2 z v1))
theorem uAvg (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):qRM z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(zQx z v5.2.1),⟨(Fei z v5.2.2.2),(qgh z v5.2.2.1)⟩⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCFu (z:wb9) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):FPp z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(xsl z v1.1),(xKN z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(xrQ z v2.2),(jn8 z v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(xFI z v2.2),(Fa2 z v2.1)⟩))
theorem uCFv (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FEv z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨⟨(zQx z v5.2.1),(Fei z v5.2.2.2)⟩,⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCFw (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Vg6 z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (zp5 z v1))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (zp5 z v1))
   ·exact (Or.inl (zp5 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inl (zqk z v3)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (zqk z v3)))
     ·exact (Or.inr (Or.inl (zqk z v3)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inl ⟨(jUC z v4.2),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(jUC z v4.2),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
      ·exact (Or.inr (Or.inr (Or.inl ⟨(jUC z v4.2),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(jTm z v5.2),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(jTm z v5.2),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(jTm z v5.2),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zuK z v6.2),⟨(zQm z v6.1),(_a0 z v3.1)⟩⟩)))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zOK z v7.2),⟨(zrs z v7.1),(_a0 z v3.1)⟩⟩))))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zpC z v7.2),⟨(zuE z v7.1),(_a0 z v3.1)⟩⟩)))))))
theorem uCFx (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xuq z:=by
 have h:=band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (jnq z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl (FeK z v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (xJU z v3))
   ·exact (Or.inr (Or.inl (Ffl z v3.1)))
theorem uCFy (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1121 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(zQI z v2.1),(_a3 z v2.2.1)⟩,⟨(zdA z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(ztr z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zP8 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(zQx z v5.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCFz (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):FEL z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (zMN z v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(ztr z v2.1),(_a8 z v2.1)⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xrm z v3.1),(zf7 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (xq4 z v4.1)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v5.1),(_a7 z v5.1)⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (xtR z v6.1))))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zcA z v7.1),(_a4 z v7.1)⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl (_a6 z v9)))
         ·exact (Or.inl (zMc z v9))
        ·exact (Or.inr (Or.inr (Or.inl (zMQ z v8))))
theorem uCF0 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1123 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (qgh z v5.2.2.1)))
     ·exact (Or.inl (zf3 z v5))
theorem uCF1 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1124 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a2 z v5.1)))
     ·exact (Or.inl (zf3 z v5))
theorem uCF2 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1125 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(zQx z v5.2.1),⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCF3 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):jJx z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(zri z v1.1),(zlX z v1.2.2.2.2)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),(zdA z v2.1)⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (qgh z v5.2.2.1)))
     ·exact (Or.inl (zf3 z v5))
theorem uCF4 (z:wb9) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1127 z:=by
 have h:=band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (xIf z v1))
  ·exact (Or.inl (xIf z v1))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr ⟨(qTn z v1.1),(jBI z v2)⟩))
   ·exact (Or.inr (Or.inr ⟨(qTn z v1.1),(jBI z v2)⟩))
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(qTn z v1.1),(FaF z v2)⟩))
   ·exact (Or.inr (Or.inl ⟨(qTn z v1.1),(FaF z v2)⟩))
theorem uAex (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):zmL z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zdA z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(qWU z v2.2.1),(zf7 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(xrH z v3.2),(_a7 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xpt z v4.2.2),(xpV z v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(zUG z v5.2.2),(xr0 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zUG z v6.2.2),(_a2 z v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v6)))))))
theorem uAey (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):zQr z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(qFF z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),⟨(xUh z v4.2.2),(qCv z v4.1)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (zHz z v4))))
theorem uAvh (z:wb9) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Fvk z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(qFF z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(qSn z v3.2),(zrs z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(qMa z v4.2.1),(qCv z v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (zHz z v4))))
theorem uCF5 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xJ4 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCF6 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1132 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(zlX z v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(zdA z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl (zzK z v4.2.2)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCF7 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Vie z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(zri z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),⟨(zdA z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(qgh z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (zf3 z v5))
theorem uCF8 (z:wb9) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F1134 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zri z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(zlX z v1.2.2.2.2)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),⟨(zdA z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(zzK z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a2 z v5.1)))
     ·exact (Or.inl (zf3 z v5))
theorem uCF9 (z:wb9) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):Fx4 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(zdA z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(zlX z v1.2.2.2.2)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨(qWU z v2.2.1),⟨(zf7 z v2.1),(_a1 z v2.2.2.2)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(xrH z v3.2),(_a7 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(xpt z v4.2.2),(xpV z v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(zUG z v5.2.2),(xr0 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(zUG z v6.2.2),(_a2 z v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (zHz z v6)))))))
end ProximityPrize.SubmissionBinaryLower.uga.Frame
