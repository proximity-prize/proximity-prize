import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.MY
private theorem K2 (z:KP) (h:((z.KV-z.KL)/2)=0):AFY z:=by change z.KV+((-1)*z.KL)<=0;linear_combination (2:ℚ)*h
private theorem K3 (z:KP) (h:z.cr<=0):ARt z:=h
private theorem K4 (z:KP) (h:4096<=(z.KN-2*z.KL)):Aci z:=by change 4096+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem K5 (z:KP) (h:z.joint<=278):Apt z:=by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem K6 (z:KP) (h:(z.KN-2*z.KL)=2048):AlT z:=by change 2048+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem K7 (z:KP) (h:z.joint<=1):ArO z:=by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem K8 (z:KP) (h:(z.KN-2*z.KL)<=3840):F70 z:=by change (-3840)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem K9 (z:KP) (h:(z.KN-2*z.KL)=1536):A42 z:=by change 1536+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem Kj (z:KP) (h:(z.KN-2*z.KL)=768):A04 z:=by change 768+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem L6 (z:KP) (h:(z.KN-2*z.KL)=1536):F81 z:=by change (-1536)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem L5 (z:KP) (h:(z.KN-2*z.KL)=2048):F77 z:=by change (-2048)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem L7 (z:KP) (h:(z.KN-2*z.KL)=512):BEz z:=by change 512+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem L8 (z:KP) (h:6400<=(z.KN-2*z.KL)):BGA z:=by change 6400+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem L9 (z:KP) (h:(z.KN-2*z.KL)=1024):AwC z:=by change 1024+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem LC (z:KP) (h:2*z.joint+1370<=(z.KN-2*z.KL)):BPK z:=by change 1370+(2*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem LI (z:KP) (h:z.xr<=0):BIr z:=h
private theorem LL (z:KP) (h:(z.KN-2*z.KL)<=768):F88 z:=by change (-768)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem LP (z:KP) (h:512*z.joint<=28735+148*(z.KN-2*z.KL)):F40 z:=by change (-28735)+(512*z.joint+((-148)*z.KN+(296*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem LR (z:KP) (h:z.joint<=596):F91 z:=by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem Lg (z:KP) (h:(z.KN-2*z.KL)=3072):BBz z:=by change 3072+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem Ln (z:KP) (h:(z.KN-2*z.KL)=256):BdP z:=by change 256+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem Lo (z:KP) (h:(z.KN-2*z.KL)=768):F88 z:=by change (-768)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Lq (z:KP) (h:z.joint<=560):F92 z:=by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem Ls (z:KP) (h:(z.KN-2*z.KL)=3584):BvI z:=by change 3584+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem Lw (z:KP) (h:2*z.joint+160<=(z.KN-2*z.KL)):Br8 z:=by change 160+(2*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem Lx (z:KP) (h:2304<=(z.KN-2*z.KL)):BpI z:=by change 2304+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem M5 (z:KP) (h:5120<=(z.KN-2*z.KL)):BkB z:=by change 5120+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem M8 (z:KP) (h:(z.KN-2*z.KL)<=512):F95 z:=by change (-512)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem M9 (z:KP) (h:2*z.joint+1460<=(z.KN-2*z.KL)):CDR z:=by change 1460+(2*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem MM (z:KP) (h:7936<=(z.KN-2*z.KL)):CDS z:=by change 7936+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem MN (z:KP) (h:(z.KN-2*z.KL)=512):F95 z:=by change (-512)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem MP (z:KP) (h:1024<=(z.KN-2*z.KL)):AwC z:=by change 1024+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem MT (z:KP) (h:(z.KN-2*z.KL)<=6144):F61 z:=by change (-6144)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem MZ (z:KP) (h:z.joint<=1048):F84 z:=by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem Mc (z:KP) (h:(z.KN-2*z.KL)=2560):B5b z:=by change 2560+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem Md (z:KP) (h:z.joint<=161):CM2 z:=by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem Mo (z:KP) (h:z.joint<=210):CM1 z:=by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem Mp (z:KP) (h:z.joint<=249):CM0 z:=by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem Mr (z:KP) (h:(z.KN-2*z.KL)=1280):CM3 z:=by change 1280+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem Mx (z:KP) (h:z.joint<=316):CMz z:=by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem N0 (z:KP) (h:z.joint<=350):F99 z:=by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem N1 (z:KP) (h:(z.KN-2*z.KL)=1792):CM4 z:=by change 1792+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem N2 (z:KP) (h:z.joint<=698):F90 z:=by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem N4 (z:KP) (h:4*z.joint+((z.KV-z.KL)/2)<=2200):F66 z:=by change (-4400)+(8*z.joint+(z.KV+((-1)*z.KL)))<=0;linear_combination (2:ℚ)*h
private theorem N5 (z:KP) (h:(z.KN-2*z.KL)=3072):F72 z:=by change (-3072)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem N6 (z:KP) (h:2*z.joint+((z.KV-z.KL)/2)<=(z.KN-2*z.KL)+120):CXS z:=by change (-240)+(4*z.joint+((-2)*z.KN+(z.KV+(3*z.KL))))<=0;linear_combination (2:ℚ)*h
private theorem N7 (z:KP) (h:(z.KN-2*z.KL)=4096):Aci z:=by change 4096+((-1)*z.KN+(2*z.KL))<=0;linear_combination (-1:ℚ)*h
private theorem N8 (z:KP) (h:z.joint<=128):Cyu z:=by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem N9 (z:KP) (h:z.joint<=205):Cyt z:=by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem NL (z:KP) (h:2*z.joint+((z.KV-z.KL)/2)<=2048):F68 z:=by change (-4096)+(4*z.joint+(z.KV+((-1)*z.KL)))<=0;linear_combination (2:ℚ)*h
private theorem Nn (z:KP) (h:((z.KV-z.KL)/2)=128):BpG z:=by change (-256)+(z.KV+((-1)*z.KL))<=0;linear_combination (2:ℚ)*h
private theorem Nr (z:KP) (h:((z.KV-z.KL)/2)<=128):BpG z:=by change (-256)+(z.KV+((-1)*z.KL))<=0;linear_combination (2:ℚ)*h
private theorem Nt (z:KP) (h:z.joint<=550):F93 z:=by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem Nz (z:KP) (h:320*z.joint<=2097152+133*(z.KN-2*z.KL)):F22 z:=by change (-2097152)+(320*z.joint+((-133)*z.KN+(266*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem O0 (z:KP) (h:((z.KV-z.KL)/2)=256):F97 z:=by change (-512)+(z.KV+((-1)*z.KL))<=0;linear_combination (2:ℚ)*h
private theorem O2 (z:KP) (h:((z.KV-z.KL)/2)<=256):F97 z:=by change (-512)+(z.KV+((-1)*z.KL))<=0;linear_combination (2:ℚ)*h
private theorem On (z:KP) (h:z.joint<=64):A41 z:=by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem P5 (z:KP) (h:(z.KN-2*z.KL)=1024):F85 z:=by change (-1024)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem P6 (z:KP) (h:(z.KN-2*z.KL)=1280):F83 z:=by change (-1280)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem P7 (z:KP) (h:(z.KN-2*z.KL)=1792):F80 z:=by change (-1792)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem P8 (z:KP) (h:z.joint<=172):DQp z:=by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem P9 (z:KP) (h:z.joint<=266):DQo z:=by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem PL (z:KP) (h:2048<=(z.KN-2*z.KL)):AlT z:=by change 2048+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem PR (z:KP) (h:3072<=(z.KN-2*z.KL)):BBz z:=by change 3072+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Pe (z:KP) (h:20*z.joint<=11*(z.KN-2*z.KL)):DF8 z:=by change 20*z.joint+((-11)*z.KN+(22*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Pn (z:KP) (h:z.KW=z.LH):B1k z:=by change (-1)*z.KW+(z.LH)<=0;linear_combination (-1:ℚ)*h
private theorem Po (z:KP) (h:z.LH<=z.KW):B1k z:=by change (-1)*z.KW+(z.LH)<=0;linear_combination (1:ℚ)*h
private theorem Pq (z:KP) (h:z.LH=(2*z.x8+4*z.Kp)):DQq z:=by change (-1)*z.LH+(4*z.Kp+(2*z.x8))<=0;linear_combination (-1:ℚ)*h
private theorem Py (z:KP) (h:z.KW=z.LH):B1l z:=by change z.KW+((-1)*z.LH)<=0;linear_combination (1:ℚ)*h
private theorem Q0 (z:KP) (h:z.KW<=z.LH):B1l z:=by change z.KW+((-1)*z.LH)<=0;linear_combination (1:ℚ)*h
private theorem Q1 (z:KP) (h:((z.KV-z.KL)/2)=128):Do6 z:=by change 256+((-1)*z.KV+(z.KL))<=0;linear_combination (-2:ℚ)*h
private theorem Q3 (z:KP) (h:((z.KV-z.KL)/2)=256):Do7 z:=by change 512+((-1)*z.KV+(z.KL))<=0;linear_combination (-2:ℚ)*h
private theorem Q4 (z:KP) (h:((z.KV-z.KL)/2)=384):Do8 z:=by change 768+((-1)*z.KV+(z.KL))<=0;linear_combination (-2:ℚ)*h
private theorem Q6 (z:KP) (h:32768<=(z.KN-2*z.KL)):Cji z:=by change 32768+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Q7 (z:KP) (h:(2*z.x8+4*z.Kp)<=z.KW):B9f z:=by change (-1)*z.KW+(4*z.Kp+(2*z.x8))<=0;linear_combination (1:ℚ)*h
private theorem Q8 (z:KP) (h:z.KW=(2*z.x8+4*z.Kp)):B9f z:=by change (-1)*z.KW+(4*z.Kp+(2*z.x8))<=0;linear_combination (-1:ℚ)*h
private theorem Q9 (z:KP) (h:(2*(z.Ku-z.KL))<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))):B9g z:=by change 2*z.KN+(2*z.Ku+((-2)*z.KV+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem QL (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(2*(z.Ku-z.KL))):B9g z:=by change 2*z.KN+(2*z.Ku+((-2)*z.KV+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*h
private theorem Qn (z:KP) (h:((z.KV-z.KL)/2)<=512):F86 z:=by change (-1024)+(z.KV+((-1)*z.KL))<=0;linear_combination (2:ℚ)*h
private theorem Qv (z:KP) (h:5*z.joint<=2*(z.KN-2*z.KL)+400):F98 z:=by change (-400)+(5*z.joint+((-2)*z.KN+(4*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem RK (z:KP) (h:8704<=(z.KN-2*z.KL)):BIq z:=by change 8704+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Rd (z:KP) (h:z.KW=(2*z.x8+4*z.Kp)):Do9 z:=by change z.KW+((-4)*z.Kp+((-2)*z.x8))<=0;linear_combination (1:ℚ)*h
private theorem Re (z:KP) (h:(z.KN-2*z.KL)<=4608):F64 z:=by change (-4608)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Rf (z:KP) (h:((z.KV-z.KL)/2)=384):F89 z:=by change (-768)+(z.KV+((-1)*z.KL))<=0;linear_combination (2:ℚ)*h
private theorem Rh (z:KP) (h:((z.KV-z.KL)/2)<=384):F89 z:=by change (-768)+(z.KV+((-1)*z.KL))<=0;linear_combination (2:ℚ)*h
private theorem Rt (z:KP) (h:12032<=(z.KN-2*z.KL)):Ea5 z:=by change 12032+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Rv (z:KP) (h:10240<=(z.KN-2*z.KL)):Cyw z:=by change 10240+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem S0 (z:KP) (h:(z.KN-2*z.KL)<=7040):F59 z:=by change (-7040)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem S3 (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)):CdZ z:=by change 3*z.KN+(4*z.La+((-2)*z.KV+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*h
private theorem S5 (z:KP) (h:(z.KN-2*z.KL+4*z.La)<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))):CdZ z:=by change 3*z.KN+(4*z.La+((-2)*z.KV+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem SE (z:KP) (h:7552*z.joint<=2097152+3771*(z.KN-2*z.KL)):F26 z:=by change (-2097152)+(7552*z.joint+((-3771)*z.KN+(7542*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem SF (z:KP) (h:((z.KV-z.KL)/2)<=1408):F73 z:=by change (-2816)+(z.KV+((-1)*z.KL))<=0;linear_combination (2:ℚ)*h
private theorem SS (z:KP) (h:576*z.joint<=2097152+265*(z.KN-2*z.KL)):F25 z:=by change (-2097152)+(576*z.joint+((-265)*z.KN+(530*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem SW (z:KP) (h:z.LH=(2*z.x8+4*z.Kp)):DpA z:=by change z.LH+((-4)*z.Kp+((-2)*z.x8))<=0;linear_combination (1:ℚ)*h
private theorem Sm (z:KP) (h:7*z.joint<=25794+(z.KN-2*z.KL)):F41 z:=by change (-25794)+(7*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem Sn (z:KP) (h:z.joint<=532):F94 z:=by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem Sq (z:KP) (h:z.joint<=834):F87 z:=by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*h
private theorem Su (z:KP) (h:(z.KN-2*z.KL)<=15744):F48 z:=by change (-15744)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Sz (z:KP) (h:(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))):Ea7 z:=by change z.KN+(4*z.La+((-2)*z.Ku))<=0;linear_combination (1:ℚ)*h
private theorem T2 (z:KP) (h:1000*z.joint<=899376+246*(z.KN-2*z.KL)-276*((z.KV-z.KL)/2)):F33 z:=by change (-449688)+(500*z.joint+((-123)*z.KN+(69*z.KV+(177*z.KL))))<=0;linear_combination (1/2:ℚ)*h
private theorem T4 (z:KP) (h:128*z.joint<=24576+65*(z.KN-2*z.KL)):F42 z:=by change (-24576)+(128*z.joint+((-65)*z.KN+(130*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem T7 (z:KP) (h:(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))):Eut z:=by change (-1)*z.KN+((-4)*z.La+(2*z.Ku))<=0;linear_combination (-1:ℚ)*h
private theorem T8 (z:KP) (h:4096<=z.O7):Euq z:=by change 4096+((-1)*z.O7)<=0;linear_combination (1:ℚ)*h
private theorem T9 (z:KP) (h:32767<=(z.KN-2*z.KL)):Eus z:=by change 32767+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem TH (z:KP) (h:(z.KN-2*z.KL)=256):Ea3 z:=by change (-256)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem TR (z:KP) (h:(z.KN-2*z.KL)<=20928):F44 z:=by change (-20928)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem TT (z:KP) (h:25088<=(z.KN-2*z.KL)):Gfx z:=by change 25088+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Td (z:KP) (h:(z.KN-2*z.KL)<=17248):F47 z:=by change (-17248)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Te (z:KP) (h:640*z.joint<=4194304+138*(z.KN-2*z.KL)):F23 z:=by change (-2097152)+(320*z.joint+((-69)*z.KN+(138*z.KL)))<=0;linear_combination (1/2:ℚ)*h
private theorem Tf (z:KP) (h:(z.KN-2*z.KL)<=12416):F52 z:=by change (-12416)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem To (z:KP) (h:14976<=(z.KN-2*z.KL)):Eur z:=by change 14976+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Tq (z:KP) (h:8*z.joint<=17312+2*(z.KN-2*z.KL)):F55 z:=by change (-8656)+(4*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1/2:ℚ)*h
private theorem Tu (z:KP) (h:(z.KN-2*z.KL)=4*((z.KV-z.KL)/2)+2048):Cqn z:=by change 2048+((-1)*z.KN+(2*z.KV))<=0;linear_combination (-1:ℚ)*h
private theorem U1 (z:KP) (h:(z.KN-2*z.KL)=4*((z.KV-z.KL)/2)+4096):BQt z:=by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (-1:ℚ)*h
private theorem U4 (z:KP) (h:(z.KN-2*z.KL)=4*((z.KV-z.KL)/2)+8192):BpJ z:=by change 8192+((-1)*z.KN+(2*z.KV))<=0;linear_combination (-1:ℚ)*h
private theorem U6 (z:KP) (h:13520<=(z.KN-2*z.KL)):Ea6 z:=by change 13520+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem U7 (z:KP) (h:448*z.joint<=2097152+199*(z.KN-2*z.KL)):F24 z:=by change (-2097152)+(448*z.joint+((-199)*z.KN+(398*z.KL)))<=0;linear_combination (1:ℚ)*h
private theorem UD (z:KP) (h:4*((z.KV-z.KL)/2)+4096<=(z.KN-2*z.KL)):BQt z:=by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*h
private theorem UE (z:KP) (h:(z.KN-2*z.KL)<=1408):F82 z:=by change (-1408)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem UN (z:KP) (h:7104<=(z.KN-2*z.KL)):Ftu z:=by change 7104+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem UR (z:KP) (h:128*z.joint<=17408+68*(z.KN-2*z.KL)):F67 z:=by change (-4352)+(32*z.joint+((-17)*z.KN+(34*z.KL)))<=0;linear_combination (1/4:ℚ)*h
private theorem Ua (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)):DpB z:=by change (-3)*z.KN+((-4)*z.La+(2*z.KV+(z.x8+(z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem Ub (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))<=(z.KN-2*z.KL+4*z.La)):DpB z:=by change (-3)*z.KN+((-4)*z.La+(2*z.KV+(z.x8+(z.x9))))<=0;linear_combination (1:ℚ)*h
private theorem Uc (z:KP) (h:1000*z.joint<=899376+194*(z.KN-2*z.KL)-68*((z.KV-z.KL)/2)+52*z.O7):F32 z:=by change (-449688)+((-26)*z.O7+(500*z.joint+((-97)*z.KN+(17*z.KV+(177*z.KL)))))<=0;linear_combination (1/2:ℚ)*h
private theorem Ud (z:KP) (h:10752<=(z.KN-2*z.KL)):Izv z:=by change 10752+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Ue (z:KP) (h:(z.KN-2*z.KL)<=12736):F51 z:=by change (-12736)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Ug (z:KP) (h:(z.KN-2*z.KL)<=14016):F50 z:=by change (-14016)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Uh (z:KP) (h:(z.KN-2*z.KL)<=15104):F49 z:=by change (-15104)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Uj (z:KP) (h:((z.KV-z.KL)/2)<=3744):F58 z:=by change (-7488)+(z.KV+((-1)*z.KL))<=0;linear_combination (2:ℚ)*h
private theorem Uk (z:KP) (h:((z.KV-z.KL)/2)<=3904):F57 z:=by change (-7808)+(z.KV+((-1)*z.KL))<=0;linear_combination (2:ℚ)*h
private theorem Ul (z:KP) (h:15808<=(z.KN-2*z.KL)):Gfw z:=by change 15808+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Um (z:KP) (h:18624<=(z.KN-2*z.KL)):Izw z:=by change 18624+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*h
private theorem Un (z:KP) (h:256*z.joint<=9258+132*(z.KN-2*z.KL)):F63 z:=by change (-4629)+(128*z.joint+((-66)*z.KN+(132*z.KL)))<=0;linear_combination (1/2:ℚ)*h
theorem BLA (z:KP) (h:0<=1328643009190016-4178553200*z.x1-84921040*z.back-2717975113*z.x4-4976208520*z.x5+5074039447*z.x6-7665929200*z.db-1850840640*z.dt+4263474240*z.du-6793683200*z.ix-18059411353*z.j-12200000000*z.l+20840000000*z.g):F0 z:=by
 change (-1328643009190016)+(84921040*z.back+(7665929200*z.db+(1850840640*z.dt+((-4263474240)*z.du+((-20840000000)*z.g+(6793683200*z.ix+(18059411353*z.j+(12200000000*z.l+(4178553200*z.x1+(2717975113*z.x4+(4976208520*z.x5+((-5074039447)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem B9U (z:KP) (h:0<=1297420809476992-4080424400*z.x1-87101680*z.back-2577184851*z.x4-2789394400*z.x5+4978354149*z.x6-7862777960*z.db-2103794880*z.dt+4167526080*z.du-6968134400*z.ix-19906763251*z.j-12200000000*z.l+20840000000*z.g):F1 z:=by
 change (-1297420809476992)+(87101680*z.back+(7862777960*z.db+(2103794880*z.dt+((-4167526080)*z.du+((-20840000000)*z.g+(6968134400*z.ix+(19906763251*z.j+(12200000000*z.l+(4080424400*z.x1+(2577184851*z.x4+(2789394400*z.x5+((-4978354149)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem At0 (z:KP) (h:0<=1212568589236608-3807119600*z.x1-93175120*z.back-2173094689*z.x4-3814346440*z.x5+4687838271*z.x6-8411034840*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-17745870769*z.j-12200000000*z.l+20840000000*z.g):F2 z:=by
 change (-1212568589236608)+(93175120*z.back+(8411034840*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-20840000000)*z.g+(7454009600*z.ix+(17745870769*z.j+(12200000000*z.l+(3807119600*z.x1+(2173094689*z.x4+(3814346440*z.x5+((-4687838271)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem A6b (z:KP) (h:0<=1121378446107264-3503538800*z.x1-99921360*z.back-1729438377*z.x4-2868127840*z.x5+4375527543*z.x6-9020027000*z.db-3590877760*z.dt+3603460160*z.du-7993708800*z.ix-17109353017*z.j-12200000000*z.l+20840000000*z.g):F3 z:=by
 change (-1121378446107264)+(99921360*z.back+(9020027000*z.db+(3590877760*z.dt+((-3603460160)*z.du+((-20840000000)*z.g+(7993708800*z.ix+(17109353017*z.j+(12200000000*z.l+(3503538800*z.x1+(1729438377*z.x4+(2868127840*z.x5+((-4375527543)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem CMY (z:KP) (h:0<=1400165366649856-4398279200*z.x1-80038240*z.back-5478925358*z.x4-5673928600*z.x5+5315231162*z.x6-7225152160*z.db-1284435840*z.dt+4478317440*z.du-6403059200*z.ix-17925546518*z.j-7600000000*z.l+20840000000*z.g):F4 z:=by
 change (-700082683324928)+(40019120*z.back+(3612576080*z.db+(642217920*z.dt+((-2239158720)*z.du+((-10420000000)*z.g+(3201529600*z.ix+(8962773259*z.j+(3800000000*z.l+(2199139600*z.x1+(2739462679*z.x4+(2836964300*z.x5+((-2657615581)*z.x6))))))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem CRq (z:KP) (h:0<=1400164070649856-4398279200*z.x1-80038240*z.back-3046649318*z.x4-5673928600*z.x5+5315231162*z.x6-7225152160*z.db-1284435840*z.dt+4478317440*z.du-6403059200*z.ix-17925441118*z.j-12200000000*z.l+20840000000*z.g):F5 z:=by
 change (-700082035324928)+(40019120*z.back+(3612576080*z.db+(642217920*z.dt+((-2239158720)*z.du+((-10420000000)*z.g+(3201529600*z.ix+(8962720559*z.j+(6100000000*z.l+(2199139600*z.x1+(1523324659*z.x4+(2836964300*z.x5+((-2657615581)*z.x6))))))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem ArN (z:KP) (h:0<=1138420028699520-3561182000*z.x1-98640400*(z.back+z.Ov)-1813420525*z.x4-3047282880*z.x5+4434357795*z.x6-8904392360*z.db-3442286400*z.dt+3659822400*z.du-7891232000*z.ix-17253281205*z.j-12200000000*z.l+20840000000*z.g):F6 z:=by
 change (-227684005739904)+(19728080*z.back+(19728080*z.Ov+(1780878472*z.db+(688457280*z.dt+((-731964480)*z.du+((-4168000000)*z.g+(1578246400*z.ix+(3450656241*z.j+(2440000000*z.l+(712236400*z.x1+(362684105*z.x4+(609456576*z.x5+((-886871559)*z.x6)))))))))))))<=0
 linear_combination (1/5:ℚ)*h
theorem Aru (z:KP) (h:0<=1158660752809984-3629052800*z.x1-97132160*(z.back+z.Ov)+1369518808*z.x4-3259896440*z.x5+4505231208*z.x6-9538319880*z.db-3267330560*z.dt+3726184960*z.du-7770572800*z.ix-17407055312*z.j-17968000000*z.l+27200000000*z.g):F7 z:=by
 change (-144832594101248)+(12141520*z.back+(12141520*z.Ov+(1192289985*z.db+(408416320*z.dt+((-465773120)*z.du+((-3400000000)*z.g+(971321600*z.ix+(2175881914*z.j+(2246000000*z.l+(453631600*z.x1+((-171189851)*z.x4+(407487055*z.x5+((-563153901)*z.x6)))))))))))))<=0
 linear_combination (1/8:ℚ)*h
theorem A0M (z:KP) (h:1000000*z.x1+2350477*z.x4+1175133*z.x5-1103560*z.x6-85519*z.Lr<291180000000):F8 z:=by
 change (-291180000000)+(1000000*z.x1+((-85519)*z.Lr+(2350477*z.x4+(1175133*z.x5+((-1103560)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem Aso (z:KP) (h:1000000*z.x1+2308008*z.x4+1153875*z.x5-1087569*z.x6-89769*z.Lr<289807212049):F9 z:=by
 change (-289807212049)+(1000000*z.x1+((-89769)*z.Lr+(2308008*z.x4+(1153875*z.x5+((-1087569)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem Ac7 (z:KP) (h:1000000*z.x1+2294668*z.x4+1147192*z.x5-1103801*z.x6-96674*z.Lr<287576000000):F10 z:=by
 change (-287576000000)+(1000000*z.x1+((-96674)*z.Lr+(2294668*z.x4+(1147192*z.x5+((-1103801)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem ALT (z:KP) (h:1000000*z.x1+2277384*z.x4+1138549*z.x5-1095446*z.x6-99008*z.Lr<286831205220):F11 z:=by
 change (-286831205220)+(1000000*z.x1+((-99008)*z.Lr+(2277384*z.x4+(1138549*z.x5+((-1095446)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem Avh (z:KP) (h:1000000*z.x1+2244772*z.x4+1122289*z.x5-1101832*z.x6-109671*z.Lr<283796000000):F12 z:=by
 change (-283796000000)+(1000000*z.x1+((-109671)*z.Lr+(2244772*z.x4+(1122289*z.x5+((-1101832)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem A5e (z:KP) (h:1000000*z.x1+2143824*z.x4+1071734*z.x5-1075335*z.x6-123822*z.Lr<280365753321):F13 z:=by
 change (-280365753321)+(1000000*z.x1+((-123822)*z.Lr+(2143824*z.x4+(1071734*z.x5+((-1075335)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem BJq (z:KP) (h:1000000*z.x1+2149203*z.x4+1074423*z.x5-1080019*z.x6-124132*z.Lr<280249856898):AXF z:=by
 change (-280249856898)+(1000000*z.x1+((-124132)*z.Lr+(2149203*z.x4+(1074423*z.x5+((-1080019)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem A0J (z:KP) (h:1000000*z.x1+2170494*z.x4+1085083*z.x5-1059403*z.x6-116374*z.Lr<281972834251):AyH z:=by
 change (-281972834251)+(1000000*z.x1+((-116374)*z.Lr+(2170494*z.x4+(1085083*z.x5+((-1059403)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem AYa (z:KP) (h:-344706128000+1100000*z.x1+20000*(z.back+z.Ov)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.Afr z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):F17 z:=by
 unfold ucl.Afr at h
 change ((-1379024512)+(80*z.back+(80*z.Ov+((-32000)*z.db+((-38720)*z.dt+((-4480)*z.du+(48000*z.g+((-33600)*z.ix+((-22079)*z.j+((-32400)*z.l+(4400*z.x1+(15453*z.x4+(5652*z.x5+(-5347)*z.x6)))))))))))))<=0
 linarith only[h,le_max_left (0:ℚ) (max (-3226945040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6-415800*z.db+318472*z.dt-15752*z.du+371360*z.ix-38236*z.j) (-1273124160+440*z.x1+9768*z.back-537240*z.x4-441804*z.x5-43001*z.x6-783200*z.db+693088*z.dt-10208*z.du+781440*z.ix-31944*z.j))]
theorem Agu (z:KP) (h:-344706128000+1100000*z.x1+20000*(z.back+z.Ov)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.Afr z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):AgZ z:=by
 unfold ucl.Afr at h
 change ((-347933073040)+(24642*z.back+(20000*z.Ov+((-8415800)*z.db+((-9361528)*z.dt+((-1135752)*z.du+(12000000*z.g+((-8028640)*z.ix+((-5557986)*z.j+((-8100000)*z.l+(1111110*z.x1+(3607940*z.x4+(1226099*z.x5+(-1369501)*z.x6)))))))))))))<=0
 linarith only[h,le_max_left (-3226945040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6-415800*z.db+318472*z.dt-15752*z.du+371360*z.ix-38236*z.j) (-1273124160+440*z.x1+9768*z.back-537240*z.x4-441804*z.x5-43001*z.x6-783200*z.db+693088*z.dt-10208*z.du+781440*z.ix-31944*z.j),le_max_right (0:ℚ) (max (-3226945040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6-415800*z.db+318472*z.dt-15752*z.du+371360*z.ix-38236*z.j) (-1273124160+440*z.x1+9768*z.back-537240*z.x4-441804*z.x5-43001*z.x6-783200*z.db+693088*z.dt-10208*z.du+781440*z.ix-31944*z.j))]
theorem Ayw (z:KP) (h:-344706128000+1100000*z.x1+20000*(z.back+z.Ov)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.Afr z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g<=0):AyJ z:=by
 unfold ucl.Afr at h
 change ((-345979252160)+(29768*z.back+(20000*z.Ov+((-8783200)*z.db+((-8986912)*z.dt+((-1130208)*z.du+(12000000*z.g+((-7618560)*z.ix+((-5551694)*z.j+((-8100000)*z.l+(1100440*z.x1+(3326010*z.x4+(971196*z.x5+(-1379751)*z.x6)))))))))))))<=0
 linarith only[h,le_max_right (-3226945040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6-415800*z.db+318472*z.dt-15752*z.du+371360*z.ix-38236*z.j) (-1273124160+440*z.x1+9768*z.back-537240*z.x4-441804*z.x5-43001*z.x6-783200*z.db+693088*z.dt-10208*z.du+781440*z.ix-31944*z.j),le_max_right (0:ℚ) (max (-3226945040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6-415800*z.db+318472*z.dt-15752*z.du+371360*z.ix-38236*z.j) (-1273124160+440*z.x1+9768*z.back-537240*z.x4-441804*z.x5-43001*z.x6-783200*z.db+693088*z.dt-10208*z.du+781440*z.ix-31944*z.j))]
theorem BIZ (z:KP) (h:0<=1212561666844288-3807119600*z.x1+73710311*z.x4-3814347280*z.x5+4687838871*z.x6-8851636600*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-93175120*z.back-17745886689*z.j-16200000000*z.l+24000000000*z.g-104094928*z.Ov):BG4 z:=by
 change ((-1212561666844288)+(93175120*z.back+(104094928*z.Ov+(8851636600*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-24000000000)*z.g+(7454009600*z.ix+(17745886689*z.j+(16200000000*z.l+(3807119600*z.x1+((-73710311)*z.x4+(3814347280*z.x5+(-4687838871)*z.x6)))))))))))))<=0
 linarith only[h]
theorem CWa (z:KP) (h:0<=1297404606696832-4080424400*z.x1+2563082469*z.x4-4675690320*z.x5+4978354989*z.x6-8698989720*z.db-2103794880*z.dt+4167526080*z.du-6968134400*z.ix-87101680*z.back-18020494251*z.j-20736000000*z.l+30720000000*z.g-107738992*z.Ov):CRi z:=by
 change ((-1297404606696832)+(87101680*z.back+(107738992*z.Ov+(8698989720*z.db+(2103794880*z.dt+((-4167526080)*z.du+((-30720000000)*z.g+(6968134400*z.ix+(18020494251*z.j+(20736000000*z.l+(4080424400*z.x1+((-2563082469)*z.x4+(4675690320*z.x5+(-4978354989)*z.x6)))))))))))))<=0
 linarith only[h]
theorem GT9 (z:KP) (h:0<=1212554556110208-3807119600*z.x1+3045495511*z.x4-3814348240*z.x5+4687839791*z.x6-9310778800*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-93175120*z.back-17745903529*z.j-20952000000*z.l+31040000000*z.g-104094928*z.Ov):Fpe z:=by
 change ((-1212554556110208)+(93175120*z.back+(104094928*z.Ov+(9310778800*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-31040000000)*z.g+(7454009600*z.ix+(17745903529*z.j+(20952000000*z.l+(3807119600*z.x1+((-3045495511)*z.x4+(3814348240*z.x5+(-4687839791)*z.x6)))))))))))))<=0
 linarith only[h]
theorem Bxw (z:KP) (h:0<=1247151687820544-3919464800*z.x1-82901202*z.x4-4187967640*z.x5+4826499478*z.x6-8614463200*z.db-2518712960*z.dt+4010143360*z.du-7254284800*z.ix-90678560*z.back-17857749802*z.j-16200000000*z.l+24000000000*z.g-105592864*z.Ov):Buu z:=by
 change ((-623575843910272)+(45339280*z.back+(52796432*z.Ov+(4307231600*z.db+(1259356480*z.dt+((-2005071680)*z.du+((-12000000000)*z.g+(3627142400*z.ix+(8928874901*z.j+(8100000000*z.l+(1959732400*z.x1+(41450601*z.x4+(2093983820*z.x5+(-2413249739)*z.x6)))))))))))))<=0
 linarith only[h]
theorem BCf (z:KP) (h:1000*z.x1+1266*(2*z.x4+z.x5)<=318269000+1186*z.x6):F18 z:=by
 change (-159134500)+(500*z.x1+(1266*z.x4+(633*z.x5+((-593)*z.x6))))<=0
 linear_combination (1/2:ℚ)*h
theorem ATK (z:KP) (h:1000*z.x1+1278*(2*z.x4+z.x5)<=317876000+1210*z.x6):F19 z:=by
 change (-158938000)+(500*z.x1+(1278*z.x4+(639*z.x5+((-605)*z.x6))))<=0
 linear_combination (1/2:ℚ)*h
theorem A4G (z:KP) (h:1000*z.x1+1275*(2*z.x4+z.x5)<=317986000+1200*z.x6):F20 z:=by
 change (-12719440)+(40*z.x1+(102*z.x4+(51*z.x5+((-48)*z.x6))))<=0
 linear_combination (1/25:ℚ)*h
theorem HZc (z:KP) (h:4*(z.x8-z.Lr)+6*(z.KN-2*z.KL)+8*z.Kp+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)<=4380000+8*z.x6):F21 z:=by
 change (-2190000)+(6*z.x1+(4*z.Kp+(3*z.KN+((-6)*z.KL+((-2)*z.Lr+(10*z.x4+(10*z.x5+((-4)*z.x6+(2*z.x8)))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem D1r (z:KP) (h:4*z.x1+5*(z.x4+z.x5)<=1048577+z.Lr):F27 z:=by
 change (-1048577)+(4*z.x1+((-1)*z.Lr+(5*z.x4+(5*z.x5))))<=0
 linear_combination (1:ℚ)*h
theorem Bun (z:KP) (h:128*z.joint<=524288+((z.KV-z.KL)/2)):F28 z:=by
 change (-1048576)+(256*z.joint+((-1)*z.KV+(z.KL)))<=0
 linear_combination (2:ℚ)*h
theorem Buo (z:KP) (h:256*z.joint<=524288+((z.KV-z.KL)/2)):F29 z:=by
 change (-1048576)+(512*z.joint+((-1)*z.KV+(z.KL)))<=0
 linear_combination (2:ℚ)*h
theorem BK7 (z:KP) (h:512*z.joint<=524288+((z.KV-z.KL)/2)):F30 z:=by
 change (-1048576)+(1024*z.joint+((-1)*z.KV+(z.KL)))<=0
 linear_combination (2:ℚ)*h
theorem B9J (z:KP) (h:2048*z.joint<=524288+((z.KV-z.KL)/2)):F31 z:=by
 change (-1048576)+(4096*z.joint+((-1)*z.KV+(z.KL)))<=0
 linear_combination (2:ℚ)*h
theorem AmE (z:KP) (h:z.Lr<194350):F34 z:=by
 change (-194350)+(z.Lr)<0
 linear_combination (1:ℚ)*h
theorem CRa (z:KP) (h:2*z.Kp+3*(z.KN-2*z.KL)+2*z.x4+2*z.x5<=150000):F35 z:=by
 change (-150000)+(2*z.Kp+(3*z.KN+((-6)*z.KL+(2*z.x4+(2*z.x5)))))<=0
 linear_combination (1:ℚ)*h
theorem BfY (z:KP) (h:z.x4+z.x5+z.x6<=24100):F43 z:=by
 change (-24100)+(z.x4+(z.x5+(z.x6)))<=0
 linear_combination (1:ℚ)*h
theorem Erc (z:KP) (h:z.x6<=23200):F46 z:=by
 change (-23200)+(z.x6)<=0
 linear_combination (1:ℚ)*h
theorem Bup (z:KP) (h:3*z.joint<=4550+(z.KN-2*z.KL)):F65 z:=by
 change (-4550)+(3*z.joint+((-1)*z.KN+(2*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem urv (z:KP) (h:2*z.LU+1<=z.x8+z.x9):Bfn z:=by
 change 1+(2*z.LU+((-1)*z.x8+((-1)*z.x9)))<=0
 linear_combination (1:ℚ)*h
theorem udf (z:KP) (h:2*z.Ku+z.KN+1<=z.x8+z.x9):Asp z:=by
 change 1+(z.KN+(2*z.Ku+((-1)*z.x8+((-1)*z.x9))))<=0
 linear_combination (1:ℚ)*h
theorem G1b (z:KP) (h:z.x9+2*z.ix+z.sl+2<=z.x1):Lq7 z:=by
 change 2+(2*z.ix+(z.sl+((-1)*z.x1+(z.x9))))<=0
 linear_combination (1:ℚ)*h
theorem ue8 (z:KP) (h:z.x9+2*z.ix+2<=z.x1):Ao0 z:=by
 change 2+(2*z.ix+((-1)*z.x1+(z.x9)))<=0
 linear_combination (1:ℚ)*h
theorem udr (z:KP) (h:z.x9+2<=z.x1):Aac z:=by
 change 2+((-1)*z.x1+(z.x9))<=0
 linear_combination (1:ℚ)*h
theorem Cfu (z:KP) (h:2*z.LU+z.LS+5*z.ix+3<=2*z.x1):Bj8 z:=by
 change 3+(5*z.ix+((-2)*z.x1+(z.LS+(2*z.LU))))<=0
 linear_combination (1:ℚ)*h
theorem uz4 (z:KP) (h:2*z.LU+7*z.ix+3<=2*z.x1):Bj9 z:=by
 change 3+(7*z.ix+((-2)*z.x1+(2*z.LU)))<=0
 linear_combination (1:ℚ)*h
theorem ug9 (z:KP) (h:2*z.LU+z.LS+3<=2*z.x1):AVC z:=by
 change 3+((-2)*z.x1+(z.LS+(2*z.LU)))<=0
 linear_combination (1:ℚ)*h
theorem ud8 (z:KP) (h:z.KW+z.LS+3*z.ix+5<=2*z.x1):BMQ z:=by
 change 5+(3*z.ix+((-2)*z.x1+(z.KW+(z.LS))))<=0
 linear_combination (1:ℚ)*h
theorem uen (z:KP) (h:z.KW+5*z.ix+5<=2*z.x1):Axe z:=by
 change 5+(5*z.ix+((-2)*z.x1+(z.KW)))<=0
 linear_combination (1:ℚ)*h
theorem ueo (z:KP) (h:z.KW+z.LS+5<=2*z.x1):A7U z:=by
 change 5+((-2)*z.x1+(z.KW+(z.LS)))<=0
 linear_combination (1:ℚ)*h
theorem uwd (z:KP) (h:9+2*z.LH+z.Ku+z.KV<=3*z.x1+z.LS+2*z.LU):BNe z:=by
 change 9+((-3)*z.x1+(2*z.LH+((-1)*z.LS+((-2)*z.LU+(z.Ku+(z.KV))))))<=0
 linear_combination (1:ℚ)*h
theorem ueR (z:KP) (h:z.x8+(z.KN-2*z.KL)+4*(z.KW+z.Kp-(524288+(z.KV-z.KL)/2))+2097176<=9*z.x1):ALe z:=by
 change 24+((-9)*z.x1+(4*z.KW+(4*z.Kp+(z.KN+((-2)*z.KV+(z.x8))))))<=0
 linear_combination (1:ℚ)*h
theorem up9 (z:KP) (h:2*z.cr+32<=(z.KN-2*z.KL)):Cyv z:=by
 change 32+(2*z.cr+((-1)*z.KN+(2*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem uuD (z:KP) (h:4*((z.KV-z.KL)/2)+32<=(z.KN-2*z.KL)):Do5 z:=by
 change 32+((-1)*z.KN+(2*z.KV))<=0
 linear_combination (1:ℚ)*h
theorem ueE (z:KP) (h:52+8*z.LH+16*z.Ku+28*z.ix<=17*z.x1+7*z.x8+4*z.LS+16*z.La):A1q z:=by
 change 52+(28*z.ix+((-17)*z.x1+(8*z.LH+((-4)*z.LS+((-16)*z.La+(16*z.Ku+((-7)*z.x8)))))))<=0
 linear_combination (1:ℚ)*h
theorem uiy (z:KP) (h:52+8*z.LH+16*z.Ku<=17*z.x1+7*z.x8+4*z.LS+16*z.La):AVY z:=by
 change 52+((-17)*z.x1+(8*z.LH+((-4)*z.LS+((-16)*z.La+(16*z.Ku+((-7)*z.x8))))))<=0
 linear_combination (1:ℚ)*h
theorem MtZ (z:KP) (h:z.JB+64<=4*((z.KV-z.KL)/2)+(z.KN-2*z.KL)):Gfp z:=by
 change 64+(z.JB+((-1)*z.KN+((-2)*z.KV+(4*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem umC (z:KP) (h:2*z.cr+64<=(z.KN-2*z.KL)):B9e z:=by
 change 64+(2*z.cr+((-1)*z.KN+(2*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem uon (z:KP) (h:4*((z.KV-z.KL)/2)+64<=(z.KN-2*z.KL)):BpH z:=by
 change 64+((-1)*z.KN+(2*z.KV))<=0
 linear_combination (1:ℚ)*h
theorem uk5 (z:KP) (h:70+16*z.LH+9*z.Ku+3*z.KV+25*z.ix<=22*z.x1+3*z.x8+15*z.LS+13*z.LU+6*z.La):BkA z:=by
 change 70+(25*z.ix+((-22)*z.x1+(16*z.LH+((-15)*z.LS+((-13)*z.LU+((-6)*z.La+(9*z.Ku+(3*z.KV+((-3)*z.x8)))))))))<=0
 linear_combination (1:ℚ)*h
theorem uoP (z:KP) (h:70+16*z.LH+9*z.Ku+3*z.KV<=22*z.x1+3*z.x8+15*z.LS+13*z.LU+6*z.La):BA3 z:=by
 change 70+((-22)*z.x1+(16*z.LH+((-15)*z.LS+((-13)*z.LU+((-6)*z.La+(9*z.Ku+(3*z.KV+((-3)*z.x8))))))))<=0
 linear_combination (1:ℚ)*h
theorem uiz (z:KP) (h:108+2*z.x8+8*z.KW+14*z.LH+4*z.Kp+7*z.Ku+7*z.KV<=39*z.x1+14*z.LU):BPJ z:=by
 change 108+((-39)*z.x1+(8*z.KW+(14*z.LH+((-14)*z.LU+(4*z.Kp+(7*z.Ku+(7*z.KV+(2*z.x8))))))))<=0
 linear_combination (1:ℚ)*h
theorem Rid (z:KP) (h:z.JB+2*64<=8*((z.KV-z.KL)/2)+2*(z.KN-2*z.KL)):Izj z:=by
 change 128+(z.JB+((-2)*z.KN+((-4)*z.KV+(8*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem Mta (z:KP) (h:128<=z.O7):Izk z:=by
 change 128+((-1)*z.O7)<=0
 linear_combination (1:ℚ)*h
theorem ume (z:KP) (h:2*z.cr+128<=(z.KN-2*z.KL)):DcQ z:=by
 change 128+(2*z.cr+((-1)*z.KN+(2*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem uph (z:KP) (h:4*((z.KV-z.KL)/2)+128<=(z.KN-2*z.KL)):Br7 z:=by
 change 128+((-1)*z.KN+(2*z.KV))<=0
 linear_combination (1:ℚ)*h
theorem urw (z:KP) (h:2*z.mix+160<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):PfY z:=by
 rw[max_eq_right e] at h
 change 160+(2*z.mix+((-4)*z.KW+(8*z.Kp+(3*z.KN+(8*z.Ku+((-12)*z.KV+(14*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem IAI (z:KP) (h:2*z.mix+160<=36*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))):PfZ z:=by
 change 160+(2*z.mix+((-5)*z.KN+((-8)*z.KV+(18*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem urx (z:KP) (h:2*z.mix+160<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Pfa z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 160+(2*z.mix+((-5)*z.KN+((-4)*z.KV+(14*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem upJ (z:KP) (h:4*z.xr+192<=3*(z.KN-2*z.KL)):BdO z:=by
 change 192+((-3)*z.KN+(6*z.KL+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem Mtb (z:KP) (h:256<=z.O7):Gfq z:=by
 change 256+((-1)*z.O7)<=0
 linear_combination (1:ℚ)*h
theorem umS (z:KP) (h:2*z.cr+256<=(z.KN-2*z.KL)):CDP z:=by
 change 256+(2*z.cr+((-1)*z.KN+(2*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem uoQ (z:KP) (h:4*((z.KV-z.KL)/2)+256<=(z.KN-2*z.KL)):BvH z:=by
 change 256+((-1)*z.KN+(2*z.KV))<=0
 linear_combination (1:ℚ)*h
theorem u3q (z:KP) (h:2*z.mix+320<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):Gfr z:=by
 rw[max_eq_right e] at h
 change 320+(2*z.mix+((-4)*z.KW+(8*z.Kp+(3*z.KN+(8*z.Ku+((-12)*z.KV+(14*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem IAJ (z:KP) (h:2*z.mix+320<=36*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))):LrB z:=by
 change 320+(2*z.mix+((-5)*z.KN+((-8)*z.KV+(18*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem u6H (z:KP) (h:2*z.mix+320<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):HhQ z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 320+(2*z.mix+((-5)*z.KN+((-4)*z.KV+(14*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem IAK (z:KP) (h:4*z.sr+1536<=24*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))):Izl z:=by
 change 384+(z.sr+((-6)*z.KN+((-12)*z.KV+(24*z.KL))))<=0
 linear_combination (1/4:ℚ)*h
theorem usm (z:KP) (h:4*z.xr+384<=3*(z.KN-2*z.KL)):CDQ z:=by
 change 384+((-3)*z.KN+(6*z.KL+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem um2 (z:KP) (h:2*z.cr+512<=(z.KN-2*z.KL)):EJm z:=by
 change 512+(2*z.cr+((-1)*z.KN+(2*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem upi (z:KP) (h:4*((z.KV-z.KL)/2)+512<=(z.KN-2*z.KL)):B5a z:=by
 change 512+((-1)*z.KN+(2*z.KV))<=0
 linear_combination (1:ℚ)*h
theorem uxe (z:KP) (h:2*z.mix+640<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):LrC z:=by
 rw[max_eq_right e] at h
 change 640+(2*z.mix+((-4)*z.KW+(8*z.Kp+(3*z.KN+(8*z.Ku+((-12)*z.KV+(14*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem IAL (z:KP) (h:2*z.mix+640<=36*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))):Pfb z:=by
 change 640+(2*z.mix+((-5)*z.KN+((-8)*z.KV+(18*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem uxf (z:KP) (h:2*z.mix+640<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):LrD z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 640+(2*z.mix+((-5)*z.KN+((-4)*z.KV+(14*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem ujJ (z:KP) (h:4*z.sr+672<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):Pfc z:=by
 rw[max_eq_right e] at h
 change 672+(4*z.sr+((-24)*z.KW+(48*z.Kp+(27*z.KN+(48*z.Ku+((-90)*z.KV+(84*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujK (z:KP) (h:4*z.sr+672<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):LrE z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 672+(4*z.sr+((-21)*z.KN+((-42)*z.KV+(84*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem IAM (z:KP) (h:4*z.sr+3072<=24*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))):Pfd z:=by
 change 768+(z.sr+((-6)*z.KN+((-12)*z.KV+(24*z.KL))))<=0
 linear_combination (1/4:ℚ)*h
theorem um3 (z:KP) (h:2*z.cr+1024<=(z.KN-2*z.KL)):Ftt z:=by
 change 1024+(2*z.cr+((-1)*z.KN+(2*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem un3 (z:KP) (h:4*((z.KV-z.KL)/2)+1024<=(z.KN-2*z.KL)):Cqm z:=by
 change 1024+((-1)*z.KN+(2*z.KV))<=0
 linear_combination (1:ℚ)*h
theorem u1g (z:KP) (h:2*z.mix+1280<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):Izm z:=by
 rw[max_eq_right e] at h
 change 1280+(2*z.mix+((-4)*z.KW+(8*z.Kp+(3*z.KN+(8*z.Ku+((-12)*z.KV+(14*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem IAN (z:KP) (h:2*z.mix+1280<=36*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))):Izn z:=by
 change 1280+(2*z.mix+((-5)*z.KN+((-8)*z.KV+(18*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem uz5 (z:KP) (h:2*z.mix+1280<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):HhR z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 1280+(2*z.mix+((-5)*z.KN+((-4)*z.KV+(14*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem uim (z:KP) (h:4*z.sr+1344<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):Eup z:=by
 rw[max_eq_right e] at h
 change 1344+(4*z.sr+((-24)*z.KW+(48*z.Kp+(27*z.KN+(48*z.Ku+((-90)*z.KV+(84*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem uin (z:KP) (h:4*z.sr+1344<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):FL1 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 1344+(4*z.sr+((-21)*z.KN+((-42)*z.KV+(84*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem IAO (z:KP) (h:4*z.sr+6144<=24*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))):Ea4 z:=by
 change 1536+(z.sr+((-6)*z.KN+((-12)*z.KV+(24*z.KL))))<=0
 linear_combination (1/4:ℚ)*h
theorem um4 (z:KP) (h:2*z.cr+2048<=(z.KN-2*z.KL)):Pfe z:=by
 change 2048+(2*z.cr+((-1)*z.KN+(2*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem unM (z:KP) (h:4*((z.KV-z.KL)/2)+2048<=(z.KN-2*z.KL)):Cqn z:=by
 change 2048+((-1)*z.KN+(2*z.KV))<=0
 linear_combination (1:ℚ)*h
theorem IAP (z:KP) (h:2*z.mix+2560<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):LrF z:=by
 rw[max_eq_right e] at h
 change 2560+(2*z.mix+((-4)*z.KW+(8*z.Kp+(3*z.KN+(8*z.Ku+((-12)*z.KV+(14*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem IAQ (z:KP) (h:2*z.mix+2560<=36*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))):HhS z:=by
 change 2560+(2*z.mix+((-5)*z.KN+((-8)*z.KV+(18*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem IAR (z:KP) (h:2*z.mix+2560<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):LrG z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2560+(2*z.mix+((-5)*z.KN+((-4)*z.KV+(14*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem ui2 (z:KP) (h:4*z.sr+2688<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):LrH z:=by
 rw[max_eq_right e] at h
 change 2688+(4*z.sr+((-24)*z.KW+(48*z.Kp+(27*z.KN+(48*z.Ku+((-90)*z.KV+(84*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem ui3 (z:KP) (h:4*z.sr+2688<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):LrI z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2688+(4*z.sr+((-21)*z.KN+((-42)*z.KV+(84*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem IAS (z:KP) (h:4*z.sr+12288<=24*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))):Pfg z:=by
 change 3072+(z.sr+((-6)*z.KN+((-12)*z.KV+(24*z.KL))))<=0
 linear_combination (1/4:ℚ)*h
theorem um5 (z:KP) (h:2*z.cr+4096<=(z.KN-2*z.KL)):Izp z:=by
 change 4096+(2*z.cr+((-1)*z.KN+(2*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem unN (z:KP) (h:4*((z.KV-z.KL)/2)+4096<=(z.KN-2*z.KL)):BQt z:=by
 change 4096+((-1)*z.KN+(2*z.KV))<=0
 linear_combination (1:ℚ)*h
theorem Ji1 (z:KP) (h:2*z.mix+5120<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):LrJ z:=by
 rw[max_eq_right e] at h
 change 5120+(2*z.mix+((-4)*z.KW+(8*z.Kp+(3*z.KN+(8*z.Ku+((-12)*z.KV+(14*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem IAT (z:KP) (h:2*z.mix+5120<=36*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))):Pfh z:=by
 change 5120+(2*z.mix+((-5)*z.KN+((-8)*z.KV+(18*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem Ji2 (z:KP) (h:2*z.mix+5120<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Pfi z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5120+(2*z.mix+((-5)*z.KN+((-4)*z.KV+(14*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem ui4 (z:KP) (h:4*z.sr+5376<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):Gft z:=by
 rw[max_eq_right e] at h
 change 5376+(4*z.sr+((-24)*z.KW+(48*z.Kp+(27*z.KN+(48*z.Ku+((-90)*z.KV+(84*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem ui5 (z:KP) (h:4*z.sr+5376<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Gfu z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5376+(4*z.sr+((-21)*z.KN+((-42)*z.KV+(84*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem IAU (z:KP) (h:4*z.sr+24576<=24*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))):LrK z:=by
 change 6144+(z.sr+((-6)*z.KN+((-12)*z.KV+(24*z.KL))))<=0
 linear_combination (1/4:ℚ)*h
theorem Ji3 (z:KP) (h:2*z.mix+10240<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):Pfj z:=by
 rw[max_eq_right e] at h
 change 10240+(2*z.mix+((-4)*z.KW+(8*z.Kp+(3*z.KN+(8*z.Ku+((-12)*z.KV+(14*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem IAV (z:KP) (h:2*z.mix+10240<=36*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))):Pfk z:=by
 change 10240+(2*z.mix+((-5)*z.KN+((-8)*z.KV+(18*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem H9o (z:KP) (h:2*z.mix+10240<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Pfl z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 10240+(2*z.mix+((-5)*z.KN+((-4)*z.KV+(14*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem ujL (z:KP) (h:4*z.sr+10752<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):LrL z:=by
 rw[max_eq_right e] at h
 change 10752+(4*z.sr+((-24)*z.KW+(48*z.Kp+(27*z.KN+(48*z.Ku+((-90)*z.KV+(84*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujM (z:KP) (h:4*z.sr+10752<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Pfm z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 10752+(4*z.sr+((-21)*z.KN+((-42)*z.KV+(84*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem H9p (z:KP) (h:4*z.sr+49152<=24*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))):Pfn z:=by
 change 12288+(z.sr+((-6)*z.KN+((-12)*z.KV+(24*z.KL))))<=0
 linear_combination (1/4:ℚ)*h
theorem ugb (z:KP) (h:15000<z.x4):Pfo z:=by
 change 15000+((-1)*z.x4)<0
 linear_combination (1:ℚ)*h
theorem ugS (z:KP) (h:20272<z.x4+z.x5):LrO z:=by
 change 20272+((-1)*z.x4+((-1)*z.x5))<0
 linear_combination (1:ℚ)*h
theorem uf9 (z:KP) (h:23200<z.x6):FL2 z:=by
 change 23200+((-1)*z.x6)<0
 linear_combination (1:ℚ)*h
theorem Ji4 (z:KP) (h:2*z.mix+20480<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):LrP z:=by
 rw[max_eq_right e] at h
 change 20480+(2*z.mix+((-4)*z.KW+(8*z.Kp+(3*z.KN+(8*z.Ku+((-12)*z.KV+(14*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem H9q (z:KP) (h:2*z.mix+20480<=36*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))):Pfp z:=by
 change 20480+(2*z.mix+((-5)*z.KN+((-8)*z.KV+(18*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem Ji5 (z:KP) (h:2*z.mix+20480<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):LrQ z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 20480+(2*z.mix+((-5)*z.KN+((-4)*z.KV+(14*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem ujN (z:KP) (h:4*z.sr+21504<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):Izx z:=by
 rw[max_eq_right e] at h
 change 21504+(4*z.sr+((-24)*z.KW+(48*z.Kp+(27*z.KN+(48*z.Ku+((-90)*z.KV+(84*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujO (z:KP) (h:4*z.sr+21504<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Pfq z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 21504+(4*z.sr+((-21)*z.KN+((-42)*z.KV+(84*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem ugA (z:KP) (h:24100<z.x4+z.x5+z.x6):Pfr z:=by
 change 24100+((-1)*z.x4+((-1)*z.x5+((-1)*z.x6)))<0
 linear_combination (1:ℚ)*h
theorem H9r (z:KP) (h:4*z.sr+98304<=24*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))):Pfs z:=by
 change 24576+(z.sr+((-6)*z.KN+((-12)*z.KV+(24*z.KL))))<=0
 linear_combination (1/4:ℚ)*h
theorem ugJ (z:KP) (h:3*z.Lr+37100<=2*z.x1+4*(z.x4+z.x5)):Pft z:=by
 change 37100+((-2)*z.x1+(3*z.Lr+((-4)*z.x4+((-4)*z.x5))))<=0
 linear_combination (1:ℚ)*h
theorem ujP (z:KP) (h:4*z.sr+43008<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):Pfu z:=by
 rw[max_eq_right e] at h
 change 43008+(4*z.sr+((-24)*z.KW+(48*z.Kp+(27*z.KN+(48*z.Ku+((-90)*z.KV+(84*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujQ (z:KP) (h:4*z.sr+43008<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Pfv z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 43008+(4*z.sr+((-21)*z.KN+((-42)*z.KV+(84*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem ujR (z:KP) (h:4*z.sr+86016<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):LrR z:=by
 rw[max_eq_right e] at h
 change 86016+(4*z.sr+((-24)*z.KW+(48*z.Kp+(27*z.KN+(48*z.Ku+((-90)*z.KV+(84*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujS (z:KP) (h:4*z.sr+86016<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):LrS z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 86016+(4*z.sr+((-21)*z.KN+((-42)*z.KV+(84*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem ugK (z:KP) (h:110229+z.Lr<z.x1+(z.x4+z.x5)):Pfw z:=by
 change 110229+((-1)*z.x1+(z.Lr+((-1)*z.x4+((-1)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem ugB (z:KP) (h:150000<2*z.Kp+3*(z.KN-2*z.KL)+2*z.x4+2*z.x5):Pfx z:=by
 change 150000+((-2)*z.Kp+((-3)*z.KN+(6*z.KL+((-2)*z.x4+((-2)*z.x5)))))<0
 linear_combination (1:ℚ)*h
theorem ugC (z:KP) (h:348500<z.x1+3*(z.x4+z.x5)):Gfy z:=by
 change 348500+((-1)*z.x1+((-3)*z.x4+((-3)*z.x5)))<0
 linear_combination (1:ℚ)*h
theorem Ji6 (z:KP) (h:4*z.x6-2*z.x5-3*z.x4<=z.KW+z.Kp-(524288+(z.KV-z.KL)/2)):Pfy z:=by
 change 1048576+((-2)*z.KW+((-2)*z.Kp+(z.KV+((-1)*z.KL+((-6)*z.x4+((-4)*z.x5+(8*z.x6)))))))<=0
 linear_combination (2:ℚ)*h
theorem u1h (z:KP) (h:524288+(z.KV-z.KL)/2+2*(z.KN-2*z.KL)<=z.KW/2+(z.Ku+z.KN-z.KL)+z.Kp+2*z.x6+2*(z.x4+z.x5)):LrT z:=by
 change 1048576+((-1)*z.KW+((-2)*z.Kp+(2*z.KN+((-2)*z.Ku+(z.KV+((-7)*z.KL+((-4)*z.x4+((-4)*z.x5+((-4)*z.x6)))))))))<=0
 linear_combination (2:ℚ)*h
theorem ugL (z:KP) (h:1048577+z.Lr<4*z.x1+5*(z.x4+z.x5)):Pfz z:=by
 change 1048577+((-4)*z.x1+(z.Lr+((-5)*z.x4+((-5)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem ugD (z:KP) (h:1640000<150*z.db+230*z.dt+90*z.x4+183*z.ix):LrU z:=by
 change 1640000+((-150)*z.db+((-230)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem ugE (z:KP) (h:4380000+8*z.x6<4*(z.x8-z.Lr)+6*(z.KN-2*z.KL)+8*z.Kp+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)):Pf0 z:=by
 change 2190000+((-6)*z.x1+((-4)*z.Kp+((-3)*z.KN+(6*z.KL+(2*z.Lr+((-10)*z.x4+((-10)*z.x5+(4*z.x6+((-2)*z.x8)))))))))<0
 linear_combination (1/2:ℚ)*h
theorem umf (z:KP) (h:3145727+6*z.x6<8*(z.x1+z.x4+z.x5)+6*(z.x8-z.Lr)+6*(z.x4+z.x5)+6*z.Kp+8*(z.KN-2*z.KL)):Gfz z:=by
 change 3145727+((-8)*z.x1+((-6)*z.Kp+((-8)*z.KN+(16*z.KL+(6*z.Lr+((-14)*z.x4+((-14)*z.x5+(6*z.x6+((-6)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem ugj (z:KP) (h:4194303+8*z.x6<4*(z.x8-z.Lr)+6*(z.KN-2*z.KL)+8*z.Kp+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)):Pf1 z:=by
 change 4194303+((-12)*z.x1+((-8)*z.Kp+((-6)*z.KN+(12*z.KL+(4*z.Lr+((-20)*z.x4+((-20)*z.x5+(8*z.x6+((-4)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem ulD (z:KP) (h:4*z.x6+z.MD<=2*z.KW+4*(z.Ku+z.KN-z.KL)+z.Kp-5*(524288+(z.KV-z.KL)/2)+4*((z.KV-z.KL)/2)+10*(z.x4+z.x5)):BpK z:=by
 change 5242880+((-4)*z.KW+((-2)*z.Kp+((-8)*z.KN+((-8)*z.Ku+(z.KV+(7*z.KL+(2*z.MD+((-20)*z.x4+((-20)*z.x5+(8*z.x6))))))))))<=0
 linear_combination (2:ℚ)*h
theorem BfN (z:KP) (h:6*z.x6+z.MD<=2*z.KW+4*(z.Ku+z.KN-z.KL)+z.Kp-5*(524288+(z.KV-z.KL)/2)+4*((z.KV-z.KL)/2)+10*(z.x4+z.x5)):Bc7 z:=by
 change (5242880+((-4)*z.KW+((-2)*z.Kp+((-8)*z.KN+((-8)*z.Ku+(z.KV+(7*z.KL+(2*z.MD+((-20)*z.x4+((-20)*z.x5+12*z.x6))))))))))<=0
 linarith only [h]
theorem A4F (z:KP) (hx:0<=z.x6) (h:6*z.x6+z.MD<=2*z.KW+4*(z.Ku+z.KN-z.KL)+z.Kp-5*(524288+(z.KV-z.KL)/2)+4*((z.KV-z.KL)/2)+10*(z.x4+z.x5)):BpK z:=by
 exact ulD z (by linarith only [hx,h])
theorem uhR (z:KP) (h:4*z.x6+z.x6<=2*z.KW+4*(z.Ku+z.KN-z.KL)+z.Kp-5*(524288+(z.KV-z.KL)/2)+4*((z.KV-z.KL)/2)+10*(z.x4+z.x5)):D3j z:=by
 change 5242880+((-4)*z.KW+((-2)*z.Kp+((-8)*z.KN+((-8)*z.Ku+(z.KV+(7*z.KL+((-20)*z.x4+((-20)*z.x5+(10*z.x6)))))))))<=0
 linear_combination (2:ℚ)*h
theorem BYn (z:KP) (h:6*z.x6+(z.x6+z.MD-(z.KN-2*z.KL))<=2*z.KW+4*(z.Ku+z.KN-z.KL)+z.Kp-5*(524288+(z.KV-z.KL)/2)+4*((z.KV-z.KL)/2)+10*(z.x4+z.x5)):BXM z:=by
 change (5242880+((-4)*z.KW+((-2)*z.Kp+((-10)*z.KN+((-8)*z.Ku+(z.KV+(11*z.KL+(2*z.MD+((-20)*z.x4+((-20)*z.x5+14*z.x6))))))))))<=0
 linarith only [h]
theorem B9C (z:KP) (h:6*z.x6+z.x6<=2*z.KW+4*(z.Ku+z.KN-z.KL)+z.Kp-5*(524288+(z.KV-z.KL)/2)+4*((z.KV-z.KL)/2)+10*(z.x4+z.x5)):B5I z:=by
 change (5242880+((-4)*z.KW+((-2)*z.Kp+((-8)*z.KN+((-8)*z.Ku+(z.KV+(7*z.KL+((-20)*z.x4+((-20)*z.x5+14*z.x6)))))))))<=0
 linarith only [h]
theorem Atx (z:KP) (hx:0<=z.x6) (h:6*z.x6+z.x6<=2*z.KW+4*(z.Ku+z.KN-z.KL)+z.Kp-5*(524288+(z.KV-z.KL)/2)+4*((z.KV-z.KL)/2)+10*(z.x4+z.x5)):D3j z:=by
 exact uhR z (by linarith only [hx,h])
theorem Ji7 (z:KP) (h:40*524288-40*z.Kp+28*((524288+(z.KV-z.KL)/2)-524288)-12*z.KW-50*(z.Ku+z.KN-z.KL)+15*(z.KN-2*z.KL)-72*(z.x4+z.x5)+120*z.x6<=0):LrV z:=by
 change 20971520+((-12)*z.KW+((-40)*z.Kp+((-35)*z.KN+((-50)*z.Ku+(14*z.KV+(6*z.KL+((-72)*z.x4+((-72)*z.x5+(120*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem Mtc (z:KP) (h:44*(524288-z.Kp)+16*z.KV-22*z.KL<=12*z.KW+60*z.Ku+27*z.KN+4*(-13*z.x6+28*z.x5+30*z.x4)):HhT z:=by
 change 23068672+((-12)*z.KW+((-44)*z.Kp+((-27)*z.KN+((-60)*z.Ku+(16*z.KV+((-22)*z.KL+((-120)*z.x4+((-112)*z.x5+(52*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem u3r (z:KP) (h:80*524288-80*z.Kp+60*((524288+(z.KV-z.KL)/2)-524288)-40*z.KW-60*(z.Ku+z.KN-z.KL)+15*(z.KN-2*z.KL)-200*(z.x4+z.x5)+176*z.x6+16*z.x5<=0):Cyx z:=by
 change 41943040+((-40)*z.KW+((-80)*z.Kp+((-45)*z.KN+((-60)*z.Ku+(30*z.KV+((-200)*z.x4+((-184)*z.x5+(176*z.x6))))))))<=0
 linear_combination (1:ℚ)*h
theorem ury (z:KP) (h:4*(111*524288-57*z.Kp+66*((524288+(z.KV-z.KL)/2)-524288)-52*z.KW-95*(z.Ku+z.KN-z.KL)-260*(z.x4+z.x5)+260*z.x6)+127*(z.KN-2*z.KL)<=0):FL3 z:=by
 change 232783872+((-208)*z.KW+((-228)*z.Kp+((-253)*z.KN+((-380)*z.Ku+(132*z.KV+((-6)*z.KL+((-1040)*z.x4+((-1040)*z.x5+(1040*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem ugM (z:KP) (h:0< -1698485929350144+3601720800*z.x1-80038240*z.back+8753350682*z.x4+34526071400*z.x5+12915231162*z.x6-7225152160*z.db-6883288640*z.dt-3521682560*z.du+8003824000*z.ix-10525441118*z.j):LrW z:=by
 change 849242964675072+(40019120*z.back+(3612576080*z.db+(3441644320*z.dt+(1760841280*z.du+((-4001912000)*z.ix+(5262720559*z.j+((-1800860400)*z.x1+((-4376675341)*z.x4+((-17263035700)*z.x5+((-6457615581)*z.x6))))))))))<0
 linear_combination (1/2:ℚ)*h
theorem Mtd (z:KP) (h:z.JB+z.O7<=4*((z.KV-z.KL)/2)+(z.KN-2*z.KL)):Izz z:=by
 change z.JB+(z.O7+((-1)*z.KN+((-2)*z.KV+(4*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem Mte (z:KP) (h:z.JB+2*z.O7<=8*((z.KV-z.KL)/2)+2*(z.KN-2*z.KL)):Gf1 z:=by
 change z.JB+(2*z.O7+((-2)*z.KN+((-4)*z.KV+(8*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem unh (z:KP) (h:0<=z.back):CM5 z:=by
 change (-1)*z.back<=0
 linear_combination (1:ℚ)*h
theorem uft (z:KP) (h:0<=z.Ov):BGB z:=by
 change (-1)*z.Ov<=0
 linear_combination (1:ℚ)*h
theorem u3s (z:KP) (h:z.Ov<=50*z.dt):BGC z:=by
 change z.Ov+((-50)*z.dt)<=0
 linear_combination (1:ℚ)*h
theorem Rie (z:KP) (h:4*((z.KV-z.KL)/2)+z.O7<=(z.KN-2*z.KL)):Iz0 z:=by
 change z.O7+((-1)*z.KN+(2*z.KV))<=0
 linear_combination (1:ℚ)*h
theorem Ji8 (z:KP) (h:2*z.mix+5*z.O7<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):HhU z:=by
 rw[max_eq_right e] at h
 change 5*z.O7+(2*z.mix+((-4)*z.KW+(8*z.Kp+(3*z.KN+(8*z.Ku+((-12)*z.KV+(14*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem Rif (z:KP) (h:2*z.mix+5*z.O7<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):LrX z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5*z.O7+(2*z.mix+((-5)*z.KN+((-4)*z.KV+(14*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem Ji9 (z:KP) (h:4*z.sr+21*z.O7<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):HhV z:=by
 rw[max_eq_right e] at h
 change 21*z.O7+(4*z.sr+((-24)*z.KW+(48*z.Kp+(27*z.KN+(48*z.Ku+((-90)*z.KV+(84*z.KL)))))))<=0
 linear_combination (1:ℚ)*h
theorem Mtf (z:KP) (h:4*z.sr+21*z.O7<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Iz1 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 21*z.O7+(4*z.sr+((-21)*z.KN+((-42)*z.KV+(84*z.KL))))<=0
 linear_combination (1:ℚ)*h
theorem uej (z:KP) (h:4*z.cr<=4*((z.KV-z.KL)/2)+(z.KN-2*z.KL)):AEU z:=by
 change 4*z.cr+((-1)*z.KN+((-2)*z.KV+(4*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem udW (z:KP) (h:0<=z.db):Avi z:=by
 change (-1)*z.db<=0
 linear_combination (1:ℚ)*h
theorem uiY (z:KP) (h:z.du<=z.db):BbJ z:=by
 change (-1)*z.db+(z.du)<=0
 linear_combination (1:ℚ)*h
theorem uid (z:KP) (h:z.g<=z.db):BdQ z:=by
 change (-1)*z.db+(z.g)<=0
 linear_combination (1:ℚ)*h
theorem ujr (z:KP) (h:z.x8-z.Lr-(2*z.dt+z.du)<=z.MI):AWX z:=by
 change (-2)*z.dt+((-1)*z.du+((-1)*z.MI+((-1)*z.Lr+(z.x8))))<=0
 linear_combination (1:ℚ)*h
theorem uf5 (z:KP) (h:0<=z.dt):vS z:=by
 change (-1)*z.dt<=0
 linear_combination (1:ℚ)*h
theorem ulq (z:KP) (h:z.j<=z.dt):D3k z:=by
 change (-1)*z.dt+(z.j)<=0
 linear_combination (1:ℚ)*h
theorem ui6 (z:KP) (h:z.dt=0):Axf z:=by
 change z.dt<=0
 linear_combination (1:ℚ)*h
theorem ugu (z:KP) (h:z.Lr+4*z.dt<=z.x8):BkC z:=by
 change 4*z.dt+(z.Lr+((-1)*z.x8))<=0
 linear_combination (1:ℚ)*h
theorem udy (z:KP) (h:0<=z.du):BB0 z:=by
 change (-1)*z.du<=0
 linear_combination (1:ℚ)*h
theorem uiE (z:KP) (h:0<=z.g):A3U z:=by
 change (-1)*z.g<=0
 linear_combination (1:ℚ)*h
theorem ujs (z:KP) (h:0<=z.ix):CDT z:=by
 change (-1)*z.ix<=0
 linear_combination (1:ℚ)*h
theorem ufd (z:KP) (h:z.x8+4*z.ix+z.sl<=z.x1):AiX z:=by
 change 4*z.ix+(z.sl+((-1)*z.x1+(z.x8)))<=0
 linear_combination (1:ℚ)*h
theorem ug3 (z:KP) (h:0<=z.j):BY5 z:=by
 change (-1)*z.j<=0
 linear_combination (1:ℚ)*h
theorem ueb (z:KP) (h:z.joint<=(z.KN-2*z.KL)):ARC z:=by
 change z.joint+((-1)*z.KN+(2*z.KL))<=0
 linear_combination (1:ℚ)*h
theorem umJ (z:KP) (h:0<=z.l):A9J z:=by
 change (-1)*z.l<=0
 linear_combination (1:ℚ)*h
theorem uge (z:KP) (h:z.l<=z.x4):A1r z:=by
 change z.l+((-1)*z.x4)<=0
 linear_combination (1:ℚ)*h
theorem ufe (z:KP) (h:0<=z.sl):AiY z:=by
 change (-1)*z.sl<=0
 linear_combination (1:ℚ)*h
theorem ukz (z:KP) (h:4*z.sr<=24*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+8*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):HhW z:=by
 rw[max_eq_right e] at h
 change z.sr+((-4)*z.KW+(8*z.Kp+(2*z.KN+(8*z.Ku+((-20)*z.KV+(24*z.KL))))))<=0
 linear_combination (1/4:ℚ)*h
theorem urz (z:KP) (h:4*z.sr<=24*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)))+8*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Pf5 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change z.sr+((-6)*z.KN+((-12)*z.KV+(24*z.KL)))<=0
 linear_combination (1/4:ℚ)*h
theorem uer (z:KP) (h:2*z.sr<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):LrY z:=by
 rw[max_eq_right e] at h
 change 2*z.sr+((-4)*z.KW+(8*z.Kp+(3*z.KN+(8*z.Ku+((-12)*z.KV+(14*z.KL))))))<=0
 linear_combination (1:ℚ)*h
theorem um6 (z:KP) (h:2*z.sr<=36*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))):Gf2 z:=by
 change 2*z.sr+((-5)*z.KN+((-8)*z.KV+(18*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem ues (z:KP) (h:2*z.sr<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2))+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)) (e:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):LrZ z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2*z.sr+((-5)*z.KN+((-4)*z.KV+(14*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem Rig (z:KP) (h:4*z.AUK<=3*(4*((z.KV-z.KL)/2)+(z.KN-2*z.KL))):Lra z:=by
 change 4*z.AUK+((-3)*z.KN+((-6)*z.KV+(12*z.KL)))<=0
 linear_combination (1:ℚ)*h
theorem udX (z:KP) (h:z.x8<=z.x1):At6 z:=by
 change (-1)*z.x1+(z.x8)<=0
 linear_combination (1:ℚ)*h
theorem jF (z:KP) (h:0<=(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)):CXT z:=by
 change (-1)*z.KW+(2*z.Kp+(2*z.KN+(2*z.Ku+((-2)*z.KV))))<=0
 linear_combination (1/2:ℚ)*h
theorem u6I (z:KP) (h:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Iz4 z:=by
 change z.KW+((-2)*z.Kp+((-2)*z.KN+((-2)*z.Ku+(2*z.KV))))<0
 linear_combination (1/2:ℚ)*h
theorem udY (z:KP) (h:z.LH=2*z.KN+2*z.La+z.Ku-z.KV+2*z.Kp):AWY z:=by
 change (-1)*z.LH+(2*z.Kp+(2*z.KN+(2*z.La+(z.Ku+((-1)*z.KV)))))<=0
 linear_combination (-1:ℚ)*h
theorem uiN (z:KP) (h:z.LH=2*z.KN+2*z.La+z.Ku-z.KV+2*z.Kp):AQU z:=by
 change z.LH+((-2)*z.Kp+((-2)*z.KN+((-2)*z.La+((-1)*z.Ku+(z.KV)))))<=0
 linear_combination (1:ℚ)*h
theorem ud3 (z:KP) (h:0<=z.LS):AVo z:=by
 change (-1)*z.LS<=0
 linear_combination (1:ℚ)*h
theorem ujf (z:KP) (h:z.LU=z.KN+2*z.La):Akv z:=by
 change (-1)*z.LU+(z.KN+(2*z.La))<=0
 linear_combination (-1:ℚ)*h
theorem uhS (z:KP) (h:z.LU=z.KN+2*z.La):BHG z:=by
 change z.LU+((-1)*z.KN+((-2)*z.La))<=0
 linear_combination (1:ℚ)*h
theorem ueI (z:KP) (h:4*z.xr<=8*((z.KV-z.KL)/2)+(z.KN-2*z.KL)):ATS z:=by
 change (-1)*z.KN+((-4)*z.KV+(6*z.KL+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem ueC (z:KP) (h:z.KL<=z.KV):AAp z:=by
 change (-1)*z.KV+(z.KL)<=0
 linear_combination (1:ℚ)*h
theorem uuE (z:KP) (h:z.MI=z.x8-z.Lr):DF9 z:=by
 change (-1)*z.MI+((-1)*z.Lr+(z.x8))<=0
 linear_combination (-1:ℚ)*h
theorem ug5 (z:KP) (h:z.MI=z.x8-z.Lr):AWZ z:=by
 change z.MI+(z.Lr+((-1)*z.x8))<=0
 linear_combination (1:ℚ)*h
theorem uqA (z:KP) (h:z.Lr<=z.x8):Agz z:=by
 change z.Lr+((-1)*z.x8)<=0
 linear_combination (1:ℚ)*h
theorem udh (z:KP) (h:0<=z.x4):AXo z:=by
 change (-1)*z.x4<=0
 linear_combination (1:ℚ)*h
theorem ueh (z:KP) (h:0<=z.x5):AH1 z:=by
 change (-1)*z.x5<=0
 linear_combination (1:ℚ)*h
theorem udt (z:KP) (h:0<=z.x6):AOk z:=by
 change (-1)*z.x6<=0
 linear_combination (1:ℚ)*h
theorem uhm (z:KP) (h:z.dt=0/\0<345566128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.Atz z.x1 z.x4 z.x5 z.x6 z.back/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<345566128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.Atz z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6)\/283000000<345566128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.Atz z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6))):DpK z:=by
 unfold ucl.Atz at h
 rcases h with ⟨d,h,b|b|b⟩
 .left;exact ⟨(by change ((-1382264512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),⟨(by change (16500+((-1)*z.x4+((-1)*z.x5+(-1)*z.x6)))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43556839920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩
 .right;left;exact ⟨⟨(by change ((-34532912800)+(2009*z.back+(110000*z.x1+(142500*z.x4+(139500*z.x5+(-135475)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-1382264512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩,⟨(by change ((-174108859680)+(11709*z.back+(555120*z.x1+(620980*z.x4+(632908*z.x5+(-690400)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43556839920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩
 .right;right;exact ⟨⟨(by change ((-1382264512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-1381132512)+(80*z.back+(4400*z.x1+(5700*z.x4+(5580*z.x5+(-5419)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩,⟨(by change ((-43556839920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43521464920)+(2916*z.back+(138780*z.x1+(155245*z.x4+(158227*z.x5+(-172600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩
theorem uml (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):Bfo z:=by
 rcases h with v1|v1
 .exact (Or.inl (Py z v1.1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (Rd z v2.1)))
  .exact (Or.inl (Q0 z v2.2))
theorem SFo (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Lt4 z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(K3 z v1.2.2.2.1)⟩,⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),⟨(Lw z v4.2.2),(MP z v4.1)⟩⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MT z v5.2.1),(K4 z v5.1)⟩))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem JnT (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):EbI z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Md z v2.2.2)⟩,⟨(Q1 z v2.2.1),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(P5 z v3.1),⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(P6 z v4.1),(Mp z v4.2.2)⟩,⟨(Q3 z v4.2.1),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L6 z v5.1),⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(P7 z v6.1),(N0 z v6.2.2)⟩,⟨(Q4 z v6.2.1),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem FWv (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):FuS z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
     .rcases v5 with v6|v6
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),(K2 z v3.1)⟩)))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),(K2 z v3.1)⟩)))
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),(K2 z v3.1)⟩)))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),⟨(MZ z v7.2),(K2 z v3.1)⟩⟩))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),⟨(MZ z v7.2),(K2 z v3.1)⟩⟩))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),⟨(MZ z v7.2),(K2 z v3.1)⟩⟩))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
theorem u0O (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):BvK z:=by
 have h:=LN.EHT rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inl (Re z v1)))
 .rcases v1 with v2|v2
  .exact (Or.inl (Rt z v2))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (T2 z v3))))
   .exact (Or.inr (Or.inr (Or.inl ⟨(UD z v3.2),(Rv z v3.1)⟩)))
theorem SFp (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):PiS z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(K3 z v1.2.2.2.1)⟩,⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(K5 z v3.2),(Kj z v3.1)⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),(MP z v4.1)⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (K4 z v5.1)))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem Myb (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):PiT z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Md z v2.2.2),⟨(Q1 z v2.2.1),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(Mo z v3.2.2),(L9 z v3.1)⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Mp z v4.2.2),⟨(Q3 z v4.2.1),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Mx z v5.2.2),(K9 z v5.1)⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N0 z v6.2.2),⟨(Q4 z v6.2.1),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N4 z v7.2.2.2),⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),(LC z v8.2.1)⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),(M9 z v9)⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem FWw (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):EJy z:=by
 have h:=LN.Ctp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(K7 z v1.2.1),(L7 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(LI z v1.2.2.2.2)⟩⟩))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(On z v2.2.1),⟨(L9 z v2.1),(K3 z v2.2.2.2)⟩⟩))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P8 z v3.2),(K9 z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P9 z v4.2.2),(PL z v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inl ⟨(N2 z v5.2.2),(PR z v5.1)⟩)
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inl ⟨(N2 z v6.2.2),(K4 z v6.1)⟩))
      .exact (Or.inr (Or.inr (Or.inl (M5 z v6))))
theorem uwt (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):BvL z:=by
 have h:=LN.EV5 rfl
 rcases h with v1|v1
 .exact (Or.inl (S0 z v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (Q6 z v2)))
  .rcases v2.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr ⟨(Su z v3),(Pe z v2.1)⟩)))
   .exact (Or.inr (Or.inr (Or.inl ⟨(T4 z v3),(Pe z v2.1)⟩)))
theorem u4R (z:KP) (h:(z.KN-2*z.KL)<2048\/2048<(z.KN-2*z.KL)\/((z.KV-z.KL)/2)<0\/0<((z.KV-z.KL)/2)\/z.joint<=1800\/z.cr<=0):Eu9 z:=by
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-2048)+(z.KN+((-2)*z.KL))<0;linear_combination (1:ℚ)*v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 2048+((-1)*z.KN+(2*z.KL))<0;linear_combination (1:ℚ)*v2))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inl (by change z.KV+((-1)*z.KL)<0;linear_combination (2:ℚ)*v3)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inl (by change (-1)*z.KV+(z.KL)<0;linear_combination (2:ℚ)*v4))))
    .rcases v4 with v5|v5
     .exact (Or.inl (by change (-1800)+(z.joint)<=0;linear_combination (1:ℚ)*v5))
     .exact (Or.inr (Or.inl (K3 z v5)))
theorem u4S (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):DcW z:=by
 have h:=LN.Dth rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl (UE z v1))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (UN z v2))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(L5 z v3.1),⟨(K6 z v3.1),(K2 z v3.2)⟩⟩))
   .exact (Or.inl (UR z v3))
theorem GBU (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Hif z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(L9 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(N8 z v2.2.1),(K6 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),(N7 z v4.1)⟩)))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v4)))))
theorem Myc (z:KP):Lt5 z:=Or.inl (show EJx z from le_refl 0)
theorem utf (z:KP) (h:z.dt=0/\0<345566128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.Atz z.x1 z.x4 z.x5 z.x6 z.back/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<345566128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.Atz z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6)\/283000000<345566128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.Atz z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6))):GgW z:=by
 unfold ucl.Atz at h
 rcases h with ⟨d,h,b|b|b⟩
 .left;exact ⟨⟨(by change ((-1382264512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change (16500+((-1)*z.x4+((-1)*z.x5+(-1)*z.x6)))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩,⟨(by change z.dt<=0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43556839920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩
 .right;left;exact ⟨⟨(by change ((-34532912800)+(2009*z.back+(110000*z.x1+(142500*z.x4+(139500*z.x5+(-135475)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-1382264512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩,⟨(by change z.dt<=0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),⟨(by change ((-174108859680)+(11709*z.back+(555120*z.x1+(620980*z.x4+(632908*z.x5+(-690400)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43556839920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩⟩
 .right;right;exact ⟨⟨(by change ((-1382264512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-1381132512)+(80*z.back+(4400*z.x1+(5700*z.x4+(5580*z.x5+(-5419)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩,⟨(by change z.dt<=0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),⟨(by change ((-43556839920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43521464920)+(2916*z.back+(138780*z.x1+(155245*z.x4+(158227*z.x5+(-172600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩⟩⟩
theorem uwu (z:KP) (h:2*(z.Ku+z.Kp)<=2*z.La+z.x1-4\/4*(z.Ku+z.Kp)<=4*z.La+2*(z.x9+z.x1-z.LU)-z.LS-7):EJz z:=by
 rcases h with v1|v1
 .exact (Or.inl (by change 4+((-1)*z.x1+(2*z.Kp+((-2)*z.La+(2*z.Ku))))<=0;linear_combination (1:ℚ)*v1))
 .exact (Or.inr (by change 7+((-2)*z.x1+(z.LS+(2*z.LU+(4*z.Kp+((-4)*z.La+(4*z.Ku+((-2)*z.x9)))))))<=0;linear_combination (1:ℚ)*v1))
theorem uwv (z:KP) (h:z.LH+4<=z.x1+z.LU\/z.LH+2<=2*z.LS+2*z.LU):Cjj z:=by
 rcases h with v1|v1
 .exact (Or.inl (by change 4+((-1)*z.x1+(z.LH+((-1)*z.LU)))<=0;linear_combination (1:ℚ)*v1))
 .exact (Or.inr (by change 2+(z.LH+((-2)*z.LS+((-2)*z.LU)))<=0;linear_combination (1:ℚ)*v1))
theorem SFq (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):PiU z:=by
 rcases h with v1|v1
 .exact (Or.inl (Pn z v1.1))
 .rcases v1 with v2|v2
  .exact (Or.inl (Po z v2.2))
  .exact (Or.inr (Or.inr (Pq z v2.1)))
theorem M7l (z:KP) (LN:ACL 1024 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Lt6 z:=by
 have h:=LN.DcC rfl
 rcases h with v1|v1
 .exact (Or.inr ⟨(K7 z v1.2.1),(K3 z v1.2.2.2.1)⟩)
 .exact (Or.inl (K4 z v1))
theorem SFr (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):I1U z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K7 z v1.2.1),⟨(Ln z v1.1),(K2 z v1.2.2.1)⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),⟨(Lw z v4.2.2),(MP z v4.1)⟩⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MT z v5.2.1),(K4 z v5.1)⟩))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem SFs (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Lt7 z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
     .rcases v5 with v6|v6
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),⟨(MZ z v7.2),(K2 z v3.1)⟩⟩))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),⟨(MZ z v7.2),(K2 z v3.1)⟩⟩))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),⟨(MZ z v7.2),(K2 z v3.1)⟩⟩))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
theorem u4T (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):FMM z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Pn z v1.1),(Q7 z v1.2)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inl ⟨(Po z v2.2),(Q8 z v2.1)⟩)
  .exact (Or.inr (Or.inr (Pq z v2.1)))
theorem CUN (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)/\(2*(z.Ku-z.KL))<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(2*(z.Ku-z.KL))/\(z.KN-2*z.KL+4*z.La)<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))/\(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))<=(z.KN-2*z.KL+4*z.La)):Cjk z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Ua z v1.1),⟨(Q9 z v1.2),(S3 z v1.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(QL z v2.1),(S5 z v2.2)⟩))
  .exact (Or.inr (Or.inr ⟨(Ub z v2.2),(T7 z v2.1)⟩))
theorem Js4 (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):I1V z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),(MP z v4.1)⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (K4 z v5.1)))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem Myd (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Lt8 z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Md z v2.2.2)⟩,⟨(Q1 z v2.2.1),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(Mo z v3.2.2),(L9 z v3.1)⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Mp z v4.2.2),⟨(Q3 z v4.2.1),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L6 z v5.1),⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N0 z v6.2.2),⟨(Q4 z v6.2.1),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem SFt (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Lt9 z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
     .rcases v5 with v6|v6
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),(K2 z v3.1)⟩)))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),(K2 z v3.1)⟩)))
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),(K2 z v3.1)⟩)))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),(K2 z v3.1)⟩))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),(K2 z v3.1)⟩))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),(K2 z v3.1)⟩))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
theorem uyj (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):Hig z:=by
 rcases h with v1|v1
 .exact (Or.inl (Q7 z v1.2))
 .rcases v1 with v2|v2
  .exact (Or.inl (Q8 z v2.1))
  .exact (Or.inr (Or.inr (Pq z v2.1)))
theorem HC8 (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):FuT z:=by
 have h:=LN.Ctp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K7 z v1.2.1),⟨(L7 z v1.1),(K3 z v1.2.2.2.1)⟩⟩))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(On z v2.2.1),⟨(L9 z v2.1),(K3 z v2.2.2.2)⟩⟩))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P8 z v3.2),(K9 z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P9 z v4.2.2),(PL z v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inl ⟨(N2 z v5.2.2),(PR z v5.1)⟩)
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inl ⟨(N2 z v6.2.2),(K4 z v6.1)⟩))
      .exact (Or.inr (Or.inr (Or.inl (M5 z v6))))
theorem M7m (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):I1W z:=by
 have h:=LN.FlL rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (TR z v1))))
 .rcases v1 with v2|v2
  .exact (Or.inl (Q6 z v2))
  .rcases v2.2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(SE z v2.1),(TT z v3)⟩))
   .exact (Or.inr (Or.inr (Or.inl (SE z v2.1))))
theorem uww (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)/\(2*(z.Ku-z.KL))<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(2*(z.Ku-z.KL))/\(z.KN-2*z.KL+4*z.La)<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))/\(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))<=(z.KN-2*z.KL+4*z.La)):EbJ z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Q9 z v1.2),(S3 z v1.1)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inl ⟨(QL z v2.1),(S5 z v2.2)⟩)
  .exact (Or.inr (Or.inr (T7 z v2.1)))
theorem Js5 (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):Hih z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Pn z v1.1),(Q7 z v1.2)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inl ⟨(Po z v2.2),(Q8 z v2.1)⟩)
  .exact (Or.inr (Or.inr (Pq z v2.1)))
theorem M7n (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Hii z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(L9 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(N8 z v2.2.1),(K6 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),(N7 z v4.1)⟩)))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v4)))))
theorem GBV (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)/\(2*(z.Ku-z.KL))<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(2*(z.Ku-z.KL))/\(z.KN-2*z.KL+4*z.La)<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))/\(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))<=(z.KN-2*z.KL+4*z.La)):FMN z:=by
 rcases h with v1|v1
 .exact (Or.inl (Q9 z v1.2))
 .rcases v1 with v2|v2
  .exact (Or.inl (QL z v2.1))
  .exact (Or.inr (Or.inr (T7 z v2.1)))
theorem IEw (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Hij z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨(K7 z v1.2.1),⟨(L9 z v1.1),(K3 z v1.2.2.2.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(N8 z v2.2.1),⟨(K6 z v2.1),(K3 z v2.2.2.2)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),(N7 z v4.1)⟩)))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v4)))))
theorem M7o (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Hik z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),(MP z v4.1)⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MT z v5.2.1),(K4 z v5.1)⟩))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem JnM (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LY6 z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
     .rcases v5 with v6|v6
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
theorem uqG (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):Bj0 z:=by
 rcases h with v1|v1
 .exact (Or.inl (Py z v1.1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (Rd z v2.1)))
  .exact (Or.inl (Q0 z v2.2))
theorem SEb (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LY7 z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(LI z v1.2.2.2.2)⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),(K3 z v2.2.2.2)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MT z v5.2.1),⟨(SF z v5.2.2.2),(K4 z v5.1)⟩⟩))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem SEc (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LY8 z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lo z v2.1),(Kj z v2.1)⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl (P5 z v3.1))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (P6 z v4.1))))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L6 z v5.1)))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (P7 z v6.1)))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L5 z v7.1))))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl (K8 z v9))))
         .exact (Or.inr (Or.inl (M9 z v9)))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem SEd (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O52 z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Md z v2.2.2),⟨(Q1 z v2.2.1),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(Mo z v3.2.2),(L9 z v3.1)⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Mp z v4.2.2),⟨(Q3 z v4.2.1),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Mx z v5.2.2),(K9 z v5.1)⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N0 z v6.2.2),⟨(Q4 z v6.2.1),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),(LC z v8.2.1)⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),(M9 z v9)⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem uyi (z:KP) (LN:ACL 16 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):C63 z:=by
 have h:=LN.GTL rfl
 rcases h with v1|v1
 .exact (Or.inl (by change 34368+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*v1))
 .rcases v1.2 with v2|v2
  .exact (Or.inr (Or.inr (Nz z v1.1)))
  .exact (Or.inr (Or.inl ⟨(Nz z v1.1),(SS z v2)⟩))
theorem u18 (z:KP) (h:z.dt=0/\0<345566128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.Atz z.x1 z.x4 z.x5 z.x6 z.back/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<345566128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.Atz z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6)\/283000000<345566128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.Atz z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6))):LY9 z:=by
 unfold ucl.Atz at h
 rcases h with ⟨d,h,b|b|b⟩
 .left;exact ⟨(by change ((-1382264512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43556839920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩
 .right;left;exact ⟨(by change ((-1382264512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43556839920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩
 .right;right;exact ⟨(by change ((-1382264512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)]),(by change ((-43556839920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_max_right (0:ℚ) (-2888591360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6)])⟩
theorem SEe (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Inp z:=by
 have h:=LN.Ctp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(K7 z v1.2.1),(L7 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(On z v2.2.1),(L9 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P8 z v3.2),(K9 z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P9 z v4.2.2),(PL z v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inl ⟨(N2 z v5.2.2),(PR z v5.1)⟩)
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inl ⟨(N2 z v6.2.2),(K4 z v6.1)⟩))
      .exact (Or.inr (Or.inr (Or.inl (M5 z v6))))
theorem MyP (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)/\(2*(z.Ku-z.KL))<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(2*(z.Ku-z.KL))/\(z.KN-2*z.KL+4*z.La)<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))/\(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))<=(z.KN-2*z.KL+4*z.La)):O53 z:=by
 rcases h with v1|v1
 .exact (Or.inl (Q9 z v1.2))
 .rcases v1 with v2|v2
  .exact (Or.inl (QL z v2.1))
  .exact (Or.inr (Or.inr (Sz z v2.1)))
theorem M7g (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZA z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(L9 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(N8 z v2.2.1),(K6 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),⟨(Qn z v4.2.2),(N7 z v4.1)⟩⟩)))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v4)))))
theorem uws (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):EYw z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Q7 z v1.2),(Py z v1.1)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(Q8 z v2.1),(Rd z v2.1)⟩))
  .exact (Or.inr (Or.inr ⟨(Q0 z v2.2),(Pq z v2.1)⟩))
theorem usA (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)/\(2*(z.Ku-z.KL))<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(2*(z.Ku-z.KL))/\(z.KN-2*z.KL+4*z.La)<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))/\(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))<=(z.KN-2*z.KL+4*z.La)):AvB z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Q9 z v1.2),(S3 z v1.1)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inl ⟨(QL z v2.1),(S5 z v2.2)⟩)
  .exact (Or.inr (Or.inr (Sz z v2.1)))
theorem SEf (z:KP) (LN:ACL 1024 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):HbE z:=by
 have h:=LN.DcC rfl
 rcases h with v1|v1
 .exact (Or.inr ⟨(K7 z v1.2.1),(K6 z v1.1)⟩)
 .exact (Or.inl (K4 z v1))
theorem u2A (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):Aks z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Pn z v1.1),⟨(Q7 z v1.2),(Py z v1.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(Po z v2.2),⟨(Q8 z v2.1),(Rd z v2.1)⟩⟩))
  .exact (Or.inr (Or.inr ⟨(Q0 z v2.2),⟨(Pq z v2.1),(SW z v2.1)⟩⟩))
theorem FXA (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):FpZ z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Pn z v1.1),(Q7 z v1.2)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inl ⟨(Po z v2.2),(Q8 z v2.1)⟩)
  .exact (Or.inr (Or.inr ⟨(Pq z v2.1),(SW z v2.1)⟩))
theorem EOm (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):DbK z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),⟨(Lw z v4.2.2),(MP z v4.1)⟩⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MT z v5.2.1),⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩⟩))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem E2A (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):EsV z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Nn z v2.2.1)⟩,⟨(Md z v2.2.2),⟨(Q1 z v2.2.1),(Kj z v2.1)⟩⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨⟨(P5 z v3.1),(Nr z v3.2.1)⟩,⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(P6 z v4.1),(O0 z v4.2.1)⟩,⟨(Mp z v4.2.2),⟨(Q3 z v4.2.1),(Mr z v4.1)⟩⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v5.1),(O2 z v5.2.1)⟩,⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(P7 z v6.1),(N0 z v6.2.2)⟩,⟨(Q4 z v6.2.1),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N4 z v7.2.2.2),⟨(L5 z v7.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem SEg (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O54 z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
     .rcases v5 with v6|v6
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),(K2 z v3.1)⟩)))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),(K2 z v3.1)⟩)))
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),(K2 z v3.1)⟩)))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),(K2 z v3.1)⟩))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),(K2 z v3.1)⟩))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),(K2 z v3.1)⟩))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),(K2 z v3.1)⟩)))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),(K2 z v3.1)⟩)))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),(K2 z v3.1)⟩)))))
theorem SEh (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZB z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(K3 z v1.2.2.2.1)⟩,⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(K5 z v3.2),(Kj z v3.1)⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),(MP z v4.1)⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (K4 z v5.1)))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem SEi (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Inq z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Nn z v2.2.1),(Md z v2.2.2)⟩,⟨(Q1 z v2.2.1),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(Nr z v3.2.1),⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Mp z v4.2.2),⟨(Q3 z v4.2.1),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Mx z v5.2.2),(K9 z v5.1)⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Rf z v6.2.1),(N0 z v6.2.2)⟩,⟨(Q4 z v6.2.1),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N4 z v7.2.2.2),⟨(Rh z v7.2.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),(LC z v8.2.1)⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),(M9 z v9)⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem SEj (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZC z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(LI z v1.2.2.2.2)⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v2.2.1),⟨(L7 z v2.1),(K3 z v2.2.2.2)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(K5 z v3.2),(Kj z v3.1)⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (N6 z v5.2.2.1)))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem IEv (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Inr z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),⟨(Lw z v4.2.2),(MP z v4.1)⟩⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MT z v5.2.1),(K4 z v5.1)⟩))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem SEk (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Ins z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Nn z v2.2.1)⟩,⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨⟨(P5 z v3.1),(Nr z v3.2.1)⟩,⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(P6 z v4.1),(O0 z v4.2.1)⟩,⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v5.1),(O2 z v5.2.1)⟩,⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(P7 z v6.1),(Rf z v6.2.1)⟩,⟨(N0 z v6.2.2),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Rh z v7.2.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem M7h (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Inu z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),⟨(Lw z v4.2.2),(MP z v4.1)⟩⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MT z v5.2.1),⟨(SF z v5.2.2.2),(K4 z v5.1)⟩⟩))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem SEl (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZD z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Nn z v2.2.1)⟩,⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨⟨(P5 z v3.1),(Nr z v3.2.1)⟩,⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(P6 z v4.1),(O0 z v4.2.1)⟩,⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v5.1),(O2 z v5.2.1)⟩,⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(P7 z v6.1),(Rf z v6.2.1)⟩,⟨(N0 z v6.2.2),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Rh z v7.2.1),⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem HDV (z:KP) (h:(z.KN-2*z.KL)<512\/512<(z.KN-2*z.KL)\/z.joint<=64):FIr z:=by
 rcases h with v1|v1
 .exact (Or.inr (Or.inl (by change (-512)+(z.KN+((-2)*z.KL))<0;linear_combination (1:ℚ)*v1)))
 .rcases v1 with v2|v2
  .exact (Or.inl (by change 512+((-1)*z.KN+(2*z.KL))<0;linear_combination (1:ℚ)*v2))
  .exact (Or.inr (Or.inr (On z v2)))
theorem JnN (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZE z:=by
 have h:=LN.EHT rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inl (Re z v1)))
 .rcases v1 with v2|v2
  .exact (Or.inl (Rt z v2))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (T2 z v3))))
   .exact (Or.inr (Or.inr (Or.inl (Rv z v3.1))))
theorem SEm (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZF z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩)))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K8 z v4.2.1),(MP z v4.1)⟩)))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (K4 z v5.1)))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L8 z v5))))))
theorem SEn (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZG z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1)))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(Lo z v2.1),(Nn z v2.2.1)⟩,⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩)))))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Nr z v3.2.1),⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inl ⟨(O0 z v4.2.1),⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v5.1),(O2 z v5.2.1)⟩,⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inl ⟨(Rf z v6.2.1),⟨(N0 z v6.2.2),(N1 z v6.1)⟩⟩)))
      .rcases v6 with v7|v7
       .exact (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Rh z v7.2.1),(K6 z v7.1)⟩⟩)
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))))))))
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8))))))))))
theorem MyQ (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):HbF z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (LL z v1))))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (LL z v1))))))))
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (LL z v1))))))))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inl (K4 z v2))
   .rcases v3 with v4|v4
    .exact (Or.inl (K4 z v2))
    .exact (Or.inl (K4 z v2))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inr (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩))
      .exact (Or.inr (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩))
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩)))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩)))
       .exact (Or.inr (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩)))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Mc z v6.1),(K2 z v3.1)⟩))))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Mc z v6.1),(K2 z v3.1)⟩))))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Mc z v6.1),(K2 z v3.1)⟩))))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lg z v7.1),(K2 z v3.1)⟩)))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lg z v7.1),(K2 z v3.1)⟩)))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lg z v7.1),(K2 z v3.1)⟩)))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩))))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩))))))
theorem JnO (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):HbG z:=by
 have h:=LN.EHT rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Re z v1))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inl (Rt z v2))))
  .rcases v2 with v3|v3
   .exact (Or.inl (T2 z v3))
   .exact (Or.inr (Or.inl ⟨(UD z v3.2),(Rv z v3.1)⟩))
theorem MyR (z:KP) (h:(z.KN-2*z.KL)<=4608\/12032<=(z.KN-2*z.KL)\/1000*z.joint<=899376+194*(z.KN-2*z.KL)-68*((z.KV-z.KL)/2)+52*z.O7\/(4096<=z.O7/\10752<=(z.KN-2*z.KL))\/(4096<=z.O7/\10240<=(z.KN-2*z.KL)/\4*((z.KV-z.KL)/2)+8192<=(z.KN-2*z.KL))):HbH z:=by
 rcases h with v1|v1
 .exact (Or.inl (Re z v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (Rt z v2)))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl (Uc z v3))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(T8 z v4.1),(Ud z v4.2)⟩))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(T8 z v4.1),⟨(by change 8192+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v4.2.2),(Rv z v4.2.1)⟩⟩))))
theorem SEo (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZH z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(LI z v1.2.2.2.2)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),(K3 z v2.2.2.2)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl ⟨(K5 z v3.2),(Kj z v3.1)⟩)))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K8 z v4.2.1),(MP z v4.1)⟩)))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (K4 z v5.1)))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L8 z v5))))))
theorem SEp (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZI z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1)))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Md z v2.2.2),⟨(Q1 z v2.2.1),(Kj z v2.1)⟩⟩)))))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Mo z v3.2.2),(L9 z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inl ⟨(Mp z v4.2.2),⟨(Q3 z v4.2.1),(Mr z v4.1)⟩⟩))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Mx z v5.2.2),(K9 z v5.1)⟩))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inl ⟨(N0 z v6.2.2),⟨(Q4 z v6.2.1),(N1 z v6.1)⟩⟩)))
      .rcases v6 with v7|v7
       .exact (Or.inl ⟨(N4 z v7.2.2.2),⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩)
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),(LC z v8.2.1)⟩)))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LC z v8.2.1),(M9 z v9)⟩))))))))
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8))))))))))
theorem SEq (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZJ z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨(K7 z v1.2.1),⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩)))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K8 z v4.2.1),(MP z v4.1)⟩)))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MT z v5.2.1),(K4 z v5.1)⟩))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L8 z v5))))))
theorem SD3 (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZK z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1)))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(Lo z v2.1),(Nn z v2.2.1)⟩,⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩)))))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(P5 z v3.1),(Nr z v3.2.1)⟩,⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inl ⟨⟨(P6 z v4.1),(O0 z v4.2.1)⟩,⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v5.1),(O2 z v5.2.1)⟩,⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inl ⟨⟨(P7 z v6.1),(Rf z v6.2.1)⟩,⟨(N0 z v6.2.2),(N1 z v6.1)⟩⟩)))
      .rcases v6 with v7|v7
       .exact (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Rh z v7.2.1),(K6 z v7.1)⟩⟩)
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))))))))
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8))))))))))
theorem SD4 (z:KP):LZL z:=Or.inr (Or.inl (show EJx z from le_refl 0))
theorem SD5 (z:KP) (h:(z.KN-2*z.KL)<=4608\/12032<=(z.KN-2*z.KL)\/1000*z.joint<=899376+194*(z.KN-2*z.KL)-68*((z.KV-z.KL)/2)+52*z.O7\/(4096<=z.O7/\10752<=(z.KN-2*z.KL))\/(4096<=z.O7/\10240<=(z.KN-2*z.KL)/\4*((z.KV-z.KL)/2)+8192<=(z.KN-2*z.KL))):LZM z:=by
 rcases h with v1|v1
 .exact (Or.inl (Re z v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (Rt z v2)))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl (Uc z v3))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(T8 z v4.1),(Ud z v4.2)⟩))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(T8 z v4.1),(Rv z v4.2.1)⟩))))
theorem SD6 (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZN z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨(K7 z v1.2.1),⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl ⟨(K5 z v3.2),(Kj z v3.1)⟩)))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K8 z v4.2.1),(MP z v4.1)⟩)))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (K4 z v5.1)))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L8 z v5))))))
theorem SD7 (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZO z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1)))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Nn z v2.2.1),⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩)))))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Nr z v3.2.1),⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inl ⟨(O0 z v4.2.1),⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(O2 z v5.2.1),⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inl ⟨(N0 z v6.2.2),(N1 z v6.1)⟩)))
      .rcases v6 with v7|v7
       .exact (Or.inl ⟨(N4 z v7.2.2.2),⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩)
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),(LC z v8.2.1)⟩)))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LC z v8.2.1),(M9 z v9)⟩))))))))
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8))))))))))
theorem Js2 (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZP z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),(MP z v4.1)⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (K4 z v5.1)))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem SD8 (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Inw z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Nn z v2.2.1)⟩,⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(Nr z v3.2.1),⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(O0 z v4.2.1),⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v5.1),(O2 z v5.2.1)⟩,⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Rf z v6.2.1),⟨(N0 z v6.2.2),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Rh z v7.2.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem M7e (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZQ z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Nn z v2.2.1)⟩,⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨⟨(P5 z v3.1),(Nr z v3.2.1)⟩,⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(P6 z v4.1),(O0 z v4.2.1)⟩,⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v5.1),(O2 z v5.2.1)⟩,⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P7 z v6.1),⟨(N0 z v6.2.2),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem SD9 (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O55 z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(K5 z v3.2),(Kj z v3.1)⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MT z v5.2.1),(N6 z v5.2.2.1)⟩))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem SEA (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O56 z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Nn z v2.2.1),⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(Nr z v3.2.1),⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(O0 z v4.2.1),⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(O2 z v5.2.1),⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N0 z v6.2.2),(N1 z v6.1)⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N4 z v7.2.2.2),(K6 z v7.1)⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),(LC z v8.2.1)⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),(M9 z v9)⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem CUP (z:KP) (LN:ACL 16 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):CDA z:=by
 have h:=LN.GTL rfl
 rcases h with v1|v1
 .exact (Or.inl (by change 34368+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*v1))
 .rcases v1.2 with v2|v2
  .exact (Or.inr (Or.inr ⟨(Nz z v1.1),(Td z v2)⟩))
  .exact (Or.inr (Or.inl ⟨(Nz z v1.1),(SS z v2)⟩))
theorem MyS (z:KP):O57 z:=Or.inr (Or.inl (show EJx z from le_refl 0))
theorem SEB (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)/\(2*(z.Ku-z.KL))<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(2*(z.Ku-z.KL))/\(z.KN-2*z.KL+4*z.La)<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))/\(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))<=(z.KN-2*z.KL+4*z.La)):O58 z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Ua z v1.1),(Q9 z v1.2)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (QL z v2.1)))
  .exact (Or.inr (Or.inr (Ub z v2.2)))
theorem MyT (z:KP) (LN:ACL 16 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZR z:=by
 have h:=LN.EXF rfl
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inl (T9 z v1))
  .exact (Or.inl (T9 z v1))
 .rcases v1.2 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Nz z v1.1)))
   .exact (Or.inr (Or.inr (Nz z v1.1)))
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Nz z v1.1),(SS z v2)⟩))
   .exact (Or.inr (Or.inl ⟨(Nz z v1.1),(SS z v2)⟩))
theorem M7i (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):GZq z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Pn z v1.1),(Py z v1.1)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(Po z v2.2),(Rd z v2.1)⟩))
  .exact (Or.inr (Or.inr (Q0 z v2.2)))
theorem E14 (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Fpa z:=by
 have h:=LN.Ctp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(K7 z v1.2.1),(L7 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(On z v2.2.1),(L9 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P8 z v3.2),(K9 z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P9 z v4.2.2),(PL z v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inl ⟨(N2 z v5.2.2),(PR z v5.1)⟩)
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inl ⟨(N2 z v6.2.2),(K4 z v6.1)⟩))
      .exact (Or.inr (Or.inr (Or.inl (M5 z v6))))
theorem SE1 (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)/\(2*(z.Ku-z.KL))<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(2*(z.Ku-z.KL))/\(z.KN-2*z.KL+4*z.La)<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))/\(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))<=(z.KN-2*z.KL+4*z.La)):O59 z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Q9 z v1.2),(S3 z v1.1)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inl ⟨(QL z v2.1),(S5 z v2.2)⟩)
  .exact (Or.inr (Or.inr (Sz z v2.1)))
theorem SE2 (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6A z:=by
 have h:=LN.Ctp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(K7 z v1.2.1),(L7 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(On z v2.2.1),(L9 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L6 z v3.1),(P8 z v3.2)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-2560)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v4.2.1),⟨(P9 z v4.2.2),(PL z v4.1)⟩⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inl ⟨(N2 z v5.2.2),(PR z v5.1)⟩)
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inl ⟨(N2 z v6.2.2),(K4 z v6.1)⟩))
      .exact (Or.inr (Or.inr (Or.inl (M5 z v6))))
theorem SE3 (z:KP):O6B z:=Or.inr (Or.inr ((show EJx z from le_refl 0)))
theorem Cfv (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Cc1 z:=by
 have h:=LN.Ctp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(K7 z v1.2.1),(L7 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(On z v2.2.1),(L9 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L6 z v3.1),(P8 z v3.2)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P9 z v4.2.2),(PL z v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inl ⟨(by change (-3584)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(N2 z v5.2.2),(PR z v5.1)⟩⟩)
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inl ⟨(Re z v6.2.1),⟨(N2 z v6.2.2),(K4 z v6.1)⟩⟩))
      .exact (Or.inr (Or.inr (Or.inl (M5 z v6))))
theorem IFI (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):GZr z:=by
 have h:=LN.p32 rfl
 rcases h with v1|v1
 .exact (Or.inl (Ue z v1.2.1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Ug z v2.2.1))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl ⟨(Te z v3.2.2.1),⟨(Uh z v3.2.1),(Uj z v3.2.2.2)⟩⟩)))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Su z v4.2.1),(Uk z v4.2.2.2)⟩)))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (Ul z v5.1)))))
     .exact (Or.inr (Or.inl (Um z v5)))
theorem Dtm (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):EYx z:=by
 have h:=LN.FlL rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (TR z v1))))
 .rcases v1 with v2|v2
  .exact (Or.inl (Q6 z v2))
  .rcases v2.2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(SE z v2.1),(TT z v3)⟩))
   .exact (Or.inr (Or.inr (Or.inl ⟨(Te z v3),(SE z v2.1)⟩)))
theorem G2b (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):EIH z:=by
 have h:=LN.EV5 rfl
 rcases h with v1|v1
 .exact (Or.inl (S0 z v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (Q6 z v2)))
  .rcases v2.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl ⟨(Su z v3),(Pe z v2.1)⟩)))
   .exact (Or.inr (Or.inr (Or.inr ⟨(T4 z v3),(Pe z v2.1)⟩)))
theorem MyU (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):GZs z:=by
 have h:=LN.Dth rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl (UE z v1))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (UN z v2))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(L5 z v3.1),(K2 z v3.2)⟩)
   .exact (Or.inr (Or.inl (UR z v3)))
theorem Js3 (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):GZt z:=by
 have h:=LN.FlL rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (TR z v1))))
 .rcases v1 with v2|v2
  .exact (Or.inl (Q6 z v2))
  .rcases v2.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl ⟨(SE z v2.1),(TT z v3)⟩)))
   .exact (Or.inr (Or.inl ⟨(Te z v3),(SE z v2.1)⟩))
theorem SE4 (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZS z:=by
 have h:=LN.p32 rfl
 rcases h with v1|v1
 .exact (Or.inl (Ue z v1.2.1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Ug z v2.2.1))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl ⟨(Uh z v3.2.1),(Uj z v3.2.2.2)⟩)))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Su z v4.2.1),(Uk z v4.2.2.2)⟩)))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (Ul z v5.1)))))
     .exact (Or.inr (Or.inl (Um z v5)))
theorem SE5 (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Inx z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(L9 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(N8 z v2.2.1),(K6 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v3.1),⟨(N9 z v3.2),(Lg z v3.1)⟩⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),⟨(Qn z v4.2.2),(N7 z v4.1)⟩⟩)))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v4)))))
theorem FWu (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Fpb z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(L9 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(N8 z v2.2.1),(K6 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),⟨(Qn z v4.2.2),(N7 z v4.1)⟩⟩)))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v4)))))
theorem SE6 (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6C z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(K3 z v1.2.2.2.1)⟩,⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(N8 z v2.2.1),(K6 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),⟨(Qn z v4.2.2),(N7 z v4.1)⟩⟩)))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v4)))))
theorem SE7 (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6D z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨(K7 z v1.2.1),⟨(L9 z v1.1),(LI z v1.2.2.2.2)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(N8 z v2.2.1),(K6 z v2.1)⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),(N7 z v4.1)⟩)))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v4)))))
theorem Dgr (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):DbL z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(L9 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(N8 z v2.2.1),(K6 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v3.1),⟨(N9 z v3.2),(Lg z v3.1)⟩⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inl ⟨⟨(NL z v4.2.1),(by change (-4096)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v4.1)⟩,⟨(Qn z v4.2.2),(N7 z v4.1)⟩⟩)))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v4)))))
theorem MyV (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):LZT z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Pn z v1.1),⟨(Q7 z v1.2),(Py z v1.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(Po z v2.2),(Q8 z v2.1)⟩))
  .exact (Or.inr (Or.inr ⟨(Q0 z v2.2),⟨(Pq z v2.1),(SW z v2.1)⟩⟩))
theorem CJl (z:KP) (LN:ACL 64 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):CMR z:=by
 have h:=LN.HXP rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inl (by change (-2304)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v1)))
 .rcases v1 with v2|v2
  .exact (Or.inl (Q6 z v2))
  .rcases v2.2.1 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr ⟨(by change (-9344)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v3),(Un z v2.2.2.2)⟩)))
   .exact (Or.inr (Or.inr (Or.inl ⟨(Un z v2.2.2.2),(by change 25*z.joint+((-13)*z.KN+(26*z.KL))<=0;linear_combination (1:ℚ)*v3)⟩)))
theorem M7j (z:KP) (LN:ACL 64 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):HbI z:=by
 have h:=LN.narrow64x74 rfl
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inr (Or.inl (Tf z v2)))
  .rcases v2 with v3|v3
   .exact (Or.inl (To z v3))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Tq z v4))))))
    .rcases v4 with v5|v5
     .rcases v5.1 with v6|v6
      .exact (Or.inr (Or.inr (Or.inl ⟨(Sm z v5.2),(Tu z v6)⟩)))
      .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Sm z v5.2),(U1 z v6)⟩))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (U4 z v5))))))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inl (Tf z v3)))
   .rcases v3 with v4|v4
    .exact (Or.inl (To z v4))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Tq z v5))))))
     .rcases v5 with v6|v6
      .rcases v6.1 with v7|v7
       .exact (Or.inr (Or.inr (Or.inl ⟨(Sm z v6.2),(Tu z v7)⟩)))
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Sm z v6.2),(U1 z v7)⟩))))
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (U4 z v6))))))
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inl (Tf z v3)))
   .rcases v3 with v4|v4
    .exact (Or.inl (To z v4))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Tq z v5))))))
     .rcases v5 with v6|v6
      .rcases v6.1 with v7|v7
       .exact (Or.inr (Or.inr (Or.inl ⟨(Sm z v6.2),(Tu z v7)⟩)))
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Sm z v6.2),(U1 z v7)⟩))))
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (U4 z v6))))))
theorem IFJ (z:KP) (h:ErJ ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.O7):Fpc z:=by
 rcases h.1 with v1|v1
 .exact (Or.inl (by change (-7000)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (by change 13568+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*v2)))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl (by change (-20480)+(11*z.joint+((-3)*z.KN+(6*z.KL)))<=0;linear_combination (1:ℚ)*v3))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.O7)<=0;linear_combination (1:ℚ)*v4.2),(by change 8192+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-8448)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v5.1)⟩)))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-61439)+(15*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*v6.2.2.1),(by change (-8960)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v6.2.1)⟩,⟨(by change 1024+((-1)*z.O7)<=0;linear_combination (1:ℚ)*v6.2.2.2),(by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*v7.2.2.1),⟨(by change 1024+((-1)*z.O7)<=0;linear_combination (1:ℚ)*v7.2.2.2),(by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v7.1)⟩⟩)))))))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v8.1),(by change 9472+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*v8.2.1)⟩⟩))))))))
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-53247)+(13*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v8.1),(by change 10240+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*v8.2.1)⟩⟩))))))))
theorem SE8 (z:KP) (h:ErJ ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.O7):Iny z:=by
 rcases h.1 with v1|v1
 .exact (Or.inl (by change (-7000)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (by change 13568+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*v2)))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl (by change (-20480)+(11*z.joint+((-3)*z.KN+(6*z.KL)))<=0;linear_combination (1:ℚ)*v3))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.O7)<=0;linear_combination (1:ℚ)*v4.2),(by change 8192+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-8448)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v5.1)⟩)))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-61439)+(15*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*v6.2.2.1),(by change (-8960)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v6.2.1)⟩,⟨(by change 1024+((-1)*z.O7)<=0;linear_combination (1:ℚ)*v6.2.2.2),(by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*v7.2.2.1),⟨(by change 1024+((-1)*z.O7)<=0;linear_combination (1:ℚ)*v7.2.2.2),(by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v7.1)⟩⟩)))))))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*v8.2.2),(by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v8.1)⟩))))))))
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-53247)+(13*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.KN+(2*z.KV))<=0;linear_combination (1:ℚ)*v8.1),(by change 10240+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*v8.2.1)⟩⟩))))))))
theorem SE9 (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6E z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Nn z v2.2.1)⟩,⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(Nr z v3.2.1),⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(O0 z v4.2.1),⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v5.1),(O2 z v5.2.1)⟩,⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N0 z v6.2.2),(N1 z v6.1)⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem SFA (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6F z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
     .rcases v5 with v6|v6
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
      .exact (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))
        .exact (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lg z v7.1),(K2 z v3.1)⟩))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lg z v7.1),(K2 z v3.1)⟩))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lg z v7.1),(K2 z v3.1)⟩))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))
theorem M7k (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZU z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(LI z v1.2.2.2.2)⟩⟩)))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),(K3 z v2.2.2.2)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩))
   .rcases v3 with v4|v4
    .exact (Or.inl ⟨(K8 z v4.2.1),(MP z v4.1)⟩)
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inl (K4 z v5.1)))))
     .exact (Or.inr (Or.inr (Or.inl (L8 z v5))))
theorem SFB (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6G z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Md z v2.2.2)⟩,⟨(Q1 z v2.2.1),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(Mo z v3.2.2),(L9 z v3.1)⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Mp z v4.2.2),⟨(Q3 z v4.2.1),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L6 z v5.1),⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N0 z v6.2.2),⟨(Q4 z v6.2.1),(N1 z v6.1)⟩⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L5 z v7.1),⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem SFC (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6H z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LL z v1)))))))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LP z v3))))))))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inl ⟨(L6 z v4.1),(K9 z v4.1)⟩)
     .rcases v5 with v6|v6
      .exact (Or.inl ⟨(L6 z v4.1),(K9 z v4.1)⟩)
      .exact (Or.inl ⟨(L6 z v4.1),(K9 z v4.1)⟩)
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inl ⟨(L5 z v5.1),(K6 z v5.1)⟩))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),(K6 z v5.1)⟩))
       .exact (Or.inr (Or.inl ⟨(L5 z v5.1),(K6 z v5.1)⟩))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inl (Lq z v6.2))))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inl (Lq z v6.2))))
        .exact (Or.inr (Or.inr (Or.inl (Lq z v6.2))))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),(MZ z v7.2)⟩))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),(MZ z v7.2)⟩))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),(MZ z v7.2)⟩))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),(Ls z v7.1)⟩)))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),(Ls z v7.1)⟩)))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),(Ls z v7.1)⟩)))))
theorem SFD (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6I z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (M8 z v1))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Nn z v2.2.1),⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩)))))))
  .rcases v2 with v3|v3
   .exact (Or.inl ⟨(Nr z v3.2.1),⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(O0 z v4.2.1),⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(O2 z v5.2.1),⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩))))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N0 z v6.2.2),(N1 z v6.1)⟩))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N4 z v7.2.2.2),⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩)))))))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inr (Or.inl ⟨(K8 z v9),(LC z v8.2.1)⟩)))
         .exact (Or.inr (Or.inl ⟨(LC z v8.2.1),(M9 z v9)⟩))
        .exact (Or.inr (Or.inr (Or.inr (Or.inl (MM z v8)))))
theorem DUX (z:KP) (LN:ACL 16 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):C64 z:=by
 have h:=LN.EXF rfl
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inl (U6 z v2))
  .exact (Or.inr (U7 z v2))
 .rcases v1.2 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inl (U6 z v3))
   .exact (Or.inr (U7 z v3))
  .rcases h.2 with v3|v3
   .exact (Or.inl (U6 z v3))
   .exact (Or.inr (U7 z v3))
theorem SFE (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Inz z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨⟨(MT z v5.2.1),(SF z v5.2.2.2)⟩,⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩⟩))
     .exact (Or.inl (L8 z v5))
theorem DUV (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Ci8 z:=by
 have h:=LN.GTm rfl
 rcases h with v1|v1
 .exact (Or.inl (MT z v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (by change 8192+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*v2)))
  .exact (Or.inr (Or.inr ⟨(by change 2000+(2*z.joint+((-1)*z.KN+(2*z.KL)))<=0;linear_combination (1:ℚ)*v2.2),(L8 z v2.1)⟩))
theorem E1t (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):CW9 z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inr (Or.inr (K8 z v2)))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl (Qv z v3)))
   .exact (Or.inl (RK z v3))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (K8 z v3)))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inl (Qv z v4)))
    .exact (Or.inl (RK z v4))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inr (K8 z v4)))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (Qv z v5)))
     .exact (Or.inl (RK z v5))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inr (Or.inr (K8 z v5)))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inl (Qv z v6)))
      .exact (Or.inl (RK z v6))
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inr (K8 z v6)))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inl (Qv z v7)))
       .exact (Or.inl (RK z v7))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (K8 z v7)))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inl (Qv z v8)))
        .exact (Or.inl (RK z v8))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (K8 z v8)))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inl (Qv z v9)))
         .exact (Or.inl (RK z v9))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (K8 z v8)))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inl (Qv z v9)))
         .exact (Or.inl (RK z v9))
theorem GBl (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):DoE z:=by
 have h:=LN.FG8 rfl
 rcases h with v1|v1
 .exact (Or.inl (MT z v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-176)*z.KN+(352*z.KL)))<=0;linear_combination (1:ℚ)*v2)))
  .exact (Or.inr (Or.inr (by change 8448+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*v2)))
theorem MyW (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6J z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨(K7 z v1.2.1),(Ln z v1.1)⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K5 z v2.2.1),(L7 z v2.1)⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (N6 z v5.2.2.1)))
     .exact (Or.inl (L8 z v5))
theorem SFF (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZV z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨(K7 z v1.2.1),⟨(Ln z v1.1),(K3 z v1.2.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K5 z v2.2.1),⟨(L7 z v2.1),(K3 z v2.2.2.2)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),⟨(Lw z v4.2.2),(MP z v4.1)⟩⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (K4 z v5.1)))
     .exact (Or.inl (L8 z v5))
theorem MyX (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6K z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨(K7 z v1.2.1),⟨(Ln z v1.1),(K3 z v1.2.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K5 z v2.2.1),⟨(L7 z v2.1),(K3 z v2.2.2.2)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(MT z v5.2.1),(K4 z v5.1)⟩))
     .exact (Or.inl (L8 z v5))
theorem DUU (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):DbM z:=by
 rcases h with v1|v1
 .exact (Or.inl (Pn z v1.1))
 .rcases v1 with v2|v2
  .exact (Or.inl (Po z v2.2))
  .exact (Or.inr (SW z v2.1))
theorem SFG (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZW z:=by
 have h:=LN.Ctp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(L7 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inl ⟨⟨(On z v2.2.1),(L9 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(P8 z v3.2),(K9 z v3.1)⟩))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P9 z v4.2.2),(PL z v4.1)⟩))))))
    .rcases v4 with v5|v5
     .exact (Or.inl ⟨(N2 z v5.2.2),(PR z v5.1)⟩)
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N2 z v6.2.2),(K4 z v6.1)⟩)))))
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v6)))))))
theorem DUT (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):B5H z:=by
 have h:5120<(z.KN-2*z.KL)\/((z.KV-z.KL)/2)=0\/1024*z.joint<=30783+139*(z.KN-2*z.KL):=by
  rcases lt_or_ge 5120 (z.KN-2*z.KL) with h|h
  .exact .inl h
  .exact .inr (LN.GTB rfl h)
 rcases h with v1|v1
 .exact (Or.inr (Or.inl (by change 5120+((-1)*z.KN+(2*z.KL))<0;linear_combination (1:ℚ)*v1)))
 .rcases v1 with v2|v2
  .exact (Or.inl (by change z.KV+((-1)*z.KL)<=0;linear_combination (2:ℚ)*v2))
  .exact (Or.inr (Or.inr (by change (-30783)+(1024*z.joint+((-139)*z.KN+(278*z.KL)))<=0;linear_combination (1:ℚ)*v2)))
theorem JnP (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)/\(2*(z.Ku-z.KL))<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(2*(z.Ku-z.KL))/\(z.KN-2*z.KL+4*z.La)<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))/\(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))<=(z.KN-2*z.KL+4*z.La)):GZu z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Q9 z v1.2),(S3 z v1.1)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inl ⟨(QL z v2.1),(S5 z v2.2)⟩)
  .exact (Or.inr (Or.inr ⟨(T7 z v2.1),(Sz z v2.1)⟩))
theorem IBa (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):D2O z:=by
 have h:=LN.EV5 rfl
 rcases h with v1|v1
 .exact (Or.inl (S0 z v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Q6 z v2))))
  .rcases v2.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl (Pe z v2.1))))
   .exact (Or.inr (Or.inl ⟨(T4 z v3),(Pe z v2.1)⟩))
theorem u7N (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):CXA z:=by
 have h:=LN.EV5 rfl
 rcases h with v1|v1
 .exact (Or.inl (S0 z v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Q6 z v2))))
  .rcases v2.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inl ⟨(Su z v3),(Pe z v2.1)⟩)))
   .exact (Or.inr (Or.inl ⟨(T4 z v3),(Pe z v2.1)⟩))
theorem SFH (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6L z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(L9 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(K6 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Lg z v3.1)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Qn z v4.2.2),(N7 z v4.1)⟩))))
    .exact (Or.inr (Or.inr (Or.inl (M5 z v4))))
theorem CBL (z:KP) (LN:ACL 1024 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):B9R z:=by
 have h:=LN.DcC rfl
 rcases h with v1|v1
 .exact (Or.inr ⟨(K7 z v1.2.1),⟨(K6 z v1.1),(K3 z v1.2.2.2.1)⟩⟩)
 .exact (Or.inl (K4 z v1))
theorem SFI (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):HbJ z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),⟨(Lw z v4.2.2),(MP z v4.1)⟩⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (K4 z v5.1)))
     .exact (Or.inl (L8 z v5))
theorem JnQ (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):In0 z:=by
 have h:=LN.EV5 rfl
 rcases h with v1|v1
 .exact (Or.inl (S0 z v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Q6 z v2))))
  .rcases v2.2 with v3|v3
   .exact (Or.inr (Or.inl (Pe z v2.1)))
   .exact (Or.inr (Or.inl (Pe z v2.1)))
theorem SFJ (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):LZX z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Pn z v1.1),⟨(Q7 z v1.2),(Py z v1.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(Po z v2.2),(Q8 z v2.1)⟩))
  .exact (Or.inr (Or.inr ⟨(Q0 z v2.2),(Pq z v2.1)⟩))
theorem SFK (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6M z:=by
 have h:=LN.FHa rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inl (by change (-5504)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v1)))
 .rcases v1 with v2|v2
  .exact (Or.inl (by change 7424+((-1)*z.KN+(2*z.KL))<0;linear_combination (1:ℚ)*v2))
  .exact (Or.inr (Or.inr (by change 5568+((-1)*z.KN+(2*z.KL))<=0;linear_combination (1:ℚ)*v2.1)))
theorem EOn (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):DQA z:=by
 have h:=LN.Fl5 rfl
 rcases h with v1|v1
 .exact (Or.inl (by change (-2432)+(z.KN+((-2)*z.KL))<=0;linear_combination (1:ℚ)*v1))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl (by change 7040+((-1)*z.KN+(2*z.KL))<0;linear_combination (1:ℚ)*v2)))
  .exact (Or.inr (Or.inr ⟨(S0 z v2.2.1),(by change 4*z.joint+((-3)*z.KN+(6*z.KL))<=0;linear_combination (1:ℚ)*v2.2.2)⟩))
theorem SFL (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6N z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩))
     .exact (Or.inl (L8 z v5))
theorem uvs (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):D2P z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Q7 z v1.2),(Py z v1.1)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(Q8 z v2.1),(Rd z v2.1)⟩))
  .exact (Or.inr (Or.inr ⟨(Q0 z v2.2),⟨(Pq z v2.1),(SW z v2.1)⟩⟩))
theorem SFM (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):HbK z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨(K7 z v1.2.1),⟨(Ln z v1.1),(K3 z v1.2.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K5 z v2.2.1),⟨(L7 z v2.1),(K3 z v2.2.2.2)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(MT z v5.2.1),⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩⟩))
     .exact (Or.inl (L8 z v5))
theorem SFN (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6O z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(TH z v1.1),(K7 z v1.2.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K5 z v3.2))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩))
     .exact (Or.inl (L8 z v5))
theorem SFO (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6P z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨(TH z v1.1),⟨(K7 z v1.2.1),(K3 z v1.2.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MN z v2.1),⟨(K5 z v2.2.1),(K3 z v2.2.2.2)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K5 z v3.2))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩))
     .exact (Or.inl (L8 z v5))
theorem SFP (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZY z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(TH z v1.1),(K7 z v1.2.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(MP z v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(MT z v5.2.1),⟨(SF z v5.2.2.2),(K4 z v5.1)⟩⟩))
     .exact (Or.inl (L8 z v5))
theorem SFQ (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):In1 z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (M8 z v1))))))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Nn z v2.2.1)⟩,⟨(Md z v2.2.2),(Kj z v2.1)⟩⟩))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(P5 z v3.1),(Nr z v3.2.1)⟩,⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(P6 z v4.1),(O0 z v4.2.1)⟩,⟨(Mp z v4.2.2),(Mr z v4.1)⟩⟩))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v5.1),(O2 z v5.2.1)⟩,⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩)))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(P7 z v6.1),(Rf z v6.2.1)⟩,⟨(N0 z v6.2.2),(N1 z v6.1)⟩⟩)))))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Rh z v7.2.1),(K6 z v7.1)⟩⟩))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩))
         .exact (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩)
        .exact (Or.inr (Or.inr (Or.inl (MM z v8))))
theorem E18 (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):EYy z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inl (LL z v1))
  .rcases v2 with v3|v3
   .exact (Or.inl (LL z v1))
   .exact (Or.inl (LL z v1))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inl (LP z v3)))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (LP z v3)))
     .exact (Or.inr (Or.inl (LP z v3)))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v4.1),(Sn z v4.2)⟩,⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v4.1),(Sn z v4.2)⟩,⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)))
      .exact (Or.inr (Or.inr (Or.inl ⟨⟨(L6 z v4.1),(Sn z v4.2)⟩,⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)))
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L5 z v5.1),(Sq z v5.2)⟩,⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L5 z v5.1),(Sq z v5.2)⟩,⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))))
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(L5 z v5.1),(Sq z v5.2)⟩,⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))))
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))))
theorem SFR (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZZ z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(TH z v1.1),(K7 z v1.2.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(MP z v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(MT z v5.2.1),(K4 z v5.1)⟩))
     .exact (Or.inl (L8 z v5))
theorem SFS (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZa z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (M8 z v1))))))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(Lo z v2.1),(Md z v2.2.2)⟩,⟨(Q1 z v2.2.1),(Kj z v2.1)⟩⟩))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P5 z v3.1),⟨(Mo z v3.2.2),(L9 z v3.1)⟩⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(P6 z v4.1),(Mp z v4.2.2)⟩,⟨(Q3 z v4.2.1),(Mr z v4.1)⟩⟩))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L6 z v5.1),⟨(Mx z v5.2.2),(K9 z v5.1)⟩⟩)))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(P7 z v6.1),(N0 z v6.2.2)⟩,⟨(Q4 z v6.2.1),(N1 z v6.1)⟩⟩)))))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(N4 z v7.2.2.2),(L5 z v7.1)⟩,⟨(Nt z v7.2.2.1),(K6 z v7.1)⟩⟩))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inl ⟨(K8 z v9),⟨(LC z v8.2.1),(Lx z v8.1)⟩⟩))
         .exact (Or.inl ⟨(LC z v8.2.1),⟨(M9 z v9),(Lx z v8.1)⟩⟩)
        .exact (Or.inr (Or.inr (Or.inl (MM z v8))))
theorem SFT (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZb z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inl (LL z v1))
  .rcases v2 with v3|v3
   .exact (Or.inl (LL z v1))
   .exact (Or.inl (LL z v1))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inl (LP z v3)))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (LP z v3)))
     .exact (Or.inr (Or.inl (LP z v3)))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inr (Or.inr (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)))
      .exact (Or.inr (Or.inr (Or.inl ⟨(L6 z v4.1),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)))
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))))
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L5 z v5.1),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))))
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N5 z v7.1),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))))
theorem SFU (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZc z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(MT z v5.2.1),(K4 z v5.1)⟩))
     .exact (Or.inl (L8 z v5))
theorem SFV (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):GZv z:=by
 have h:=LN.Ctp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K7 z v1.2.1),⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inl ⟨⟨(On z v2.2.1),(L9 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(P8 z v3.2),(K9 z v3.1)⟩))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P9 z v4.2.2),(PL z v4.1)⟩))))))
    .rcases v4 with v5|v5
     .exact (Or.inl ⟨(N2 z v5.2.2),(PR z v5.1)⟩)
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N2 z v6.2.2),(K4 z v6.1)⟩)))))
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v6)))))))
theorem u0M (z:KP) (h:(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(z.KN-2*z.KL+4*z.La)/\(2*(z.Ku-z.KL))<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))=(2*(z.Ku-z.KL))/\(z.KN-2*z.KL+4*z.La)<=(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))\/(z.KN-2*z.KL+4*z.La)=(2*(z.Ku-z.KL))/\(z.x8+z.x9-2*z.KN+4*((z.KV-z.KL)/2))<=(z.KN-2*z.KL+4*z.La)):EII z:=by
 rcases h with v1|v1
 .exact (Or.inl (S3 z v1.1))
 .rcases v1 with v2|v2
  .exact (Or.inl (S5 z v2.2))
  .exact (Or.inr (Or.inr (Sz z v2.1)))
theorem SFW (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):EsW z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(L9 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(N8 z v2.2.1),(K6 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),⟨(Qn z v4.2.2),(N7 z v4.1)⟩⟩))))
    .exact (Or.inr (Or.inr (Or.inl (M5 z v4))))
theorem SFX (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6Q z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨(K7 z v1.2.1),⟨(L9 z v1.1),(K3 z v1.2.2.2.1)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(N8 z v2.2.1),⟨(K6 z v2.1),(K3 z v2.2.2.2)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),(N7 z v4.1)⟩))))
    .exact (Or.inr (Or.inr (Or.inl (M5 z v4))))
theorem FXQ (z:KP) (LN:ACL 1024 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):EsX z:=by
 have h:=LN.DcC rfl
 rcases h with v1|v1
 .exact (Or.inr ⟨(K7 z v1.2.1),⟨(K6 z v1.1),(LI z v1.2.2.2.2)⟩⟩)
 .exact (Or.inl (K4 z v1))
theorem MyY (z:KP) (LN:ACL 1024 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):In2 z:=by
 have h:=LN.DcC rfl
 rcases h with v1|v1
 .exact (Or.inr ⟨(K7 z v1.2.1),⟨(K3 z v1.2.2.2.1),(LI z v1.2.2.2.2)⟩⟩)
 .exact (Or.inl (K4 z v1))
theorem MyZ (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Fpd z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(MT z v5.2.1),⟨(SF z v5.2.2.2),(N6 z v5.2.2.1)⟩⟩))
     .exact (Or.inl (L8 z v5))
theorem SFY (z:KP) (h:z.KW=z.LH/\(2*z.x8+4*z.Kp)<=z.KW\/z.KW=(2*z.x8+4*z.Kp)/\z.LH<=z.KW\/z.LH=(2*z.x8+4*z.Kp)/\z.KW<=z.LH):LZd z:=by
 rcases h with v1|v1
 .exact (Or.inl ⟨(Pn z v1.1),(Py z v1.1)⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨(Po z v2.2),(Rd z v2.1)⟩))
  .exact (Or.inr (Or.inr ⟨(Q0 z v2.2),(SW z v2.1)⟩))
theorem SFZ (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZe z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(MP z v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨⟨(MT z v5.2.1),(SF z v5.2.2.2)⟩,⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩⟩))
     .exact (Or.inl (L8 z v5))
theorem SFa (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZf z:=by
 have h:=(LN.CWP rfl).2
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inl (LL z v1))
  .rcases v2 with v3|v3
   .exact (Or.inl (LL z v1))
   .exact (Or.inl (LL z v1))
 .rcases v1 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (K4 z v2))))))))
  .rcases v2 with v3|v3
   .rcases h.2 with v4|v4
    .exact (Or.inr (Or.inl (LP z v3)))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (LP z v3)))
     .exact (Or.inr (Or.inl (LP z v3)))
   .rcases v3.2 with v4|v4
    .rcases h.2 with v5|v5
     .exact (Or.inr (Or.inr (Or.inl ⟨(Sn z v4.2),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inl ⟨(Sn z v4.2),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)))
      .exact (Or.inr (Or.inr (Or.inl ⟨(Sn z v4.2),⟨(K9 z v4.1),(K2 z v3.1)⟩⟩)))
    .rcases v4 with v5|v5
     .rcases h.2 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Sq z v5.2),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Sq z v5.2),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))))
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Sq z v5.2),⟨(K6 z v5.1),(K2 z v3.1)⟩⟩))))
     .rcases v5 with v6|v6
      .rcases h.2 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))))
       .rcases v7 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))))
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lq z v6.2),⟨(Mc z v6.1),(K2 z v3.1)⟩⟩)))))
      .rcases v6 with v7|v7
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(MZ z v7.2),⟨(Lg z v7.1),(K2 z v3.1)⟩⟩))))))
       .rcases h.2 with v8|v8
        .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))))
        .rcases v8 with v9|v9
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))))
         .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(LR z v7.2),⟨(Ls z v7.1),(K2 z v3.1)⟩⟩)))))))
theorem SFb (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):HbL z:=by
 have h:=LN.EHT rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Re z v1))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inl (Rt z v2))))
  .rcases v2 with v3|v3
   .exact (Or.inl (T2 z v3))
   .exact (Or.inr (Or.inl (Rv z v3.1)))
theorem SFc (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6R z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(MN z v2.1),(K5 z v2.2.1)⟩,⟨(L7 z v2.1),⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Lo z v3.1),⟨(K5 z v3.2),(Kj z v3.1)⟩⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(MP z v4.1)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(MT z v5.2.1),(K4 z v5.1)⟩))
     .exact (Or.inl (L8 z v5))
theorem SFd (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZg z:=by
 have h:=LN.unp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (M8 z v1))))))))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Lo z v2.1),(Kj z v2.1)⟩))))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P5 z v3.1),(L9 z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (P6 z v4.1)))))))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L6 z v5.1),(K9 z v5.1)⟩)))))))
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (P7 z v6.1))))))))))
      .rcases v6 with v7|v7
       .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(L5 z v7.1),(K6 z v7.1)⟩))))
       .rcases v7 with v8|v8
        .rcases v8.2.2 with v9|v9
         .exact (Or.inr (Or.inl (K8 z v9)))
         .exact (Or.inl (M9 z v9))
        .exact (Or.inr (Or.inr (Or.inl (MM z v8))))
theorem SEr (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6S z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (N6 z v5.2.2.1)))
     .exact (Or.inl (L8 z v5))
theorem SEs (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6T z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(K2 z v1.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (K4 z v5.1)))
     .exact (Or.inl (L8 z v5))
theorem SEt (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6U z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(MT z v5.2.1),⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩⟩))
     .exact (Or.inl (L8 z v5))
theorem SEu (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):In3 z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨(K7 z v1.2.1),⟨(Ln z v1.1),(LI z v1.2.2.2.2)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K5 z v2.2.1),(L7 z v2.1)⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (N6 z v5.2.2.1)))
     .exact (Or.inl (L8 z v5))
theorem SEv (z:KP) (LN:ACL 16 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6V z:=by
 have h:=LN.EXF rfl
 rcases h.1 with v1|v1
 .rcases h.2 with v2|v2
  .exact (Or.inl (T9 z v1))
  .exact (Or.inl (T9 z v1))
 .rcases v1.2 with v2|v2
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inr ⟨(Nz z v1.1),(Td z v2)⟩))
   .exact (Or.inr (Or.inr ⟨(Nz z v1.1),(Td z v2)⟩))
  .rcases h.2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(Nz z v1.1),(SS z v2)⟩))
   .exact (Or.inr (Or.inl ⟨(Nz z v1.1),(SS z v2)⟩))
theorem JnR (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Cx8 z:=by
 have h:=LN.Ctp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(L7 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inl ⟨⟨(On z v2.2.1),(L9 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(P8 z v3.2),(K9 z v3.1)⟩))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P9 z v4.2.2),(PL z v4.1)⟩))))))
    .rcases v4 with v5|v5
     .exact (Or.inl ⟨(N2 z v5.2.2),(PR z v5.1)⟩)
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N2 z v6.2.2),(K4 z v6.1)⟩)))))
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v6)))))))
theorem JnS (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):EIJ z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(K3 z v1.2.2.2.1)⟩,⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(N8 z v2.2.1),(K6 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),⟨(Qn z v4.2.2),(N7 z v4.1)⟩⟩))))
    .exact (Or.inr (Or.inr (Or.inl (M5 z v4))))
theorem Mya (z:KP) (LN:ACL 512 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZh z:=by
 have h:=LN.CZx rfl
 rcases h with v1|v1
 .exact (Or.inl ⟨⟨(K7 z v1.2.1),(K3 z v1.2.2.2.1)⟩,⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩)
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inl ⟨⟨(N8 z v2.2.1),(K6 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(N9 z v3.2),(Lg z v3.1)⟩))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(NL z v4.2.1),(N7 z v4.1)⟩))))
    .exact (Or.inr (Or.inr (Or.inl (M5 z v4))))
theorem SEw (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):HbM z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩))
     .exact (Or.inl (L8 z v5))
theorem SEx (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6W z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),⟨(K2 z v1.2.2.1),(LI z v1.2.2.2.2)⟩⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K5 z v2.2.1),(L7 z v2.1)⟩,⟨(K3 z v2.2.2.2),(K2 z v2.2.2.1)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl (Lw z v4.2.2)))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩))
     .exact (Or.inl (L8 z v5))
theorem SEy (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZi z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨(K7 z v1.2.1),⟨(Ln z v1.1),(K3 z v1.2.2.2.1)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K5 z v2.2.1),⟨(L7 z v2.1),(K3 z v2.2.2.2)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl ⟨(N6 z v5.2.2.1),(K4 z v5.1)⟩))
     .exact (Or.inl (L8 z v5))
theorem SEz (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):O6X z:=by
 have h:=LN.BKU rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(Ln z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(LI z v1.2.2.2.2)⟩⟩)))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K5 z v2.2.1),⟨(L7 z v2.1),(K3 z v2.2.2.2)⟩⟩)))))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(K5 z v3.2),(Kj z v3.1)⟩)))))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(K8 z v4.2.1),(Lw z v4.2.2)⟩))))
    .rcases v4 with v5|v5
     .exact (Or.inr (Or.inl (K4 z v5.1)))
     .exact (Or.inl (L8 z v5))
theorem SE0 (z:KP) (LN:ACL 256 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LZj z:=by
 have h:=LN.Ctp rfl
 rcases h with v1|v1
 .exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(K7 z v1.2.1),(L7 z v1.1)⟩,⟨(K3 z v1.2.2.2.1),(LI z v1.2.2.2.2)⟩⟩))))
 .rcases v1 with v2|v2
  .exact (Or.inr (Or.inr (Or.inl ⟨(On z v2.2.1),⟨(L9 z v2.1),(K3 z v2.2.2.2)⟩⟩)))
  .rcases v2 with v3|v3
   .exact (Or.inr (Or.inl ⟨(P8 z v3.2),(K9 z v3.1)⟩))
   .rcases v3 with v4|v4
    .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(P9 z v4.2.2),(PL z v4.1)⟩))))))
    .rcases v4 with v5|v5
     .exact (Or.inl ⟨(N2 z v5.2.2),(PR z v5.1)⟩)
     .rcases v5 with v6|v6
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(N2 z v6.2.2),(K4 z v6.1)⟩)))))
      .exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (M5 z v6)))))))
theorem EVk (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):EHg z:=by
 rcases LN.HTI rfl with h|⟨h,_⟩
 .exact Or.inl (by change ((-7040)+(z.KN+(-2)*z.KL))<=0;linear_combination h)
 .exact Or.inr ((by change ((-36793)+(256*z.joint+((-129)*z.KN+258*z.KL)))<=0;linear_combination h))
theorem Ah4 (z:KP) (h:1000000*z.x1+2282276*z.x4+1140995*z.x5-1098913*z.x6-99221*z.Lr<286427429033):AZT z:=by
 change ((-286427429033)+(1000000*z.x1+((-99221)*z.Lr+(2282276*z.x4+(1140995*z.x5+(-1098913)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem BrY (z:KP) (h:1000000*z.x1+2355321*z.x4+1177491*z.x5-1093916*z.x6-82106*z.Lr<292338000000):BPC z:=by
 change ((-292338000000)+(1000000*z.x1+((-82106)*z.Lr+(2355321*z.x4+(1177491*z.x5+(-1093916)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem C54 (z:KP) (LN:ACL 64 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):CyE z:=by
 rcases (LN.EsA rfl).2.1 with h|⟨d,h|⟨e,h|h⟩⟩|⟨d,h|h⟩
 . exact (.inl (by change ((-6291456)+(3840*z.joint+((-813)*z.KN+1626*z.KL)))<=0;linear_combination (1:ℚ)*h))
 . exact (.inr (.inl ⟨(by change ((-4096)+(z.KN+(-2)*z.KV))<=0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.KN+(-2)*z.KL))<=0;linear_combination (1:ℚ)*h)⟩))
 . exact (.inr (.inr (.inl ⟨(by change ((-4096)+(z.KN+(-2)*z.KV))<=0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*d.symm),(by change (8192+((-1)*z.KN+2*z.KL))<=0;linear_combination (1:ℚ)*e),(by change ((-4194304)+(3072*z.joint+((-786)*z.KN+1572*z.KL)))<=0;linear_combination (1:ℚ)*h)⟩)))
 . exact (.inr (.inr (.inr (.inl ⟨(by change ((-4096)+(z.KN+(-2)*z.KV))<=0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*d.symm),(by change (29184+((-1)*z.KN+2*z.KL))<=0;linear_combination (1:ℚ)*h)⟩))))
 . exact (.inr (.inr (.inr (.inr (.inl ⟨(by change (8192+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*d),(by change ((-4194304)+(2816*z.joint+((-790)*z.KN+1580*z.KL)))<=0;linear_combination (1:ℚ)*h)⟩)))))
 . exact (.inr (.inr (.inr (.inr (.inr ⟨(by change (8192+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*d),(by change (17408+((-1)*z.KN+2*z.KL))<=0;linear_combination (1:ℚ)*h)⟩)))))
theorem FDV (z:KP) (LN:ACL 64 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Esy z:=by
 rcases (LN.IcV rfl).1 with h|h
 .exact (.inl (by change ((-2304)+(z.KN+(-2)*z.KL))<=0;linear_combination (1:ℚ)*h))
 .exact (.inr (by change ((-18237)+(512*z.joint+((-257)*z.KN+514*z.KL)))<=0;linear_combination (1:ℚ)*h))
theorem FD3 (z:KP) (LN:ACL 64 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Esz z:=by
 rcases (LN.EsA rfl).2.2 with h|h|⟨d,h|⟨g,h⟩⟩|⟨d,h|h⟩|⟨d,h|h|⟨e,h|h|h⟩⟩
 .exact (.inl (by change ((-4194304)+(5888*z.joint+((-1838)*z.KN+3676*z.KL)))<=0;linear_combination (1:ℚ)*h))
 .exact (.inr (.inl (by change ((-2048)+(z.KN+(-2)*z.KL))<=0;linear_combination (1:ℚ)*h)))
 .exact (.inr (.inr (.inl ⟨(by change ((-2048)+(z.KN+(-2)*z.KV))<=0;linear_combination (1:ℚ)*d),(by change (2048+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*d.symm),(by change (6400+((-1)*z.KN+2*z.KL))<=0;linear_combination (1:ℚ)*h)⟩)))
 .exact (.inr (.inr (.inr (.inl ⟨(by change ((-2048)+(z.KN+(-2)*z.KV))<=0;linear_combination (1:ℚ)*d),(by change (2048+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*d.symm),(by change (6144+((-1)*z.KN+2*z.KL))<=0;linear_combination (1:ℚ)*g.symm),(by change ((-6144)+(z.KN+(-2)*z.KL))<=0;linear_combination (1:ℚ)*g),(by change ((-2790)+z.joint)<=0;linear_combination (1:ℚ)*h)⟩))))
 .exact (.inr (.inr (.inr (.inr (.inl ⟨(by change (4096+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.KN+(-2)*z.KV))<=0;linear_combination (1:ℚ)*d),(by change ((-5376)+(z.KN+(-2)*z.KL))<=0;linear_combination (1:ℚ)*h)⟩)))))
 .exact (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change (4096+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.KN+(-2)*z.KV))<=0;linear_combination (1:ℚ)*d),(by change (5632+((-1)*z.KN+2*z.KL))<=0;linear_combination (1:ℚ)*h)⟩))))))
 .exact (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change (4352+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*d),(by change ((-6291456)+(3840*z.joint+((-813)*z.KN+1626*z.KL)))<=0;linear_combination (1:ℚ)*h)⟩)))))))
 .exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by change (16384+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*h)))))))))
 .exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change ((-8192)+(z.KN+(-2)*z.KV))<=0;linear_combination (1:ℚ)*e),(by change (8192+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*e.symm),(by change ((-9216)+(z.KN+(-2)*z.KL))<=0;linear_combination (1:ℚ)*h)⟩)))))))))
 .exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change ((-8192)+(z.KN+(-2)*z.KV))<=0;linear_combination (1:ℚ)*e),(by change (8192+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*e.symm),(by change (15872+((-1)*z.KN+2*z.KL))<=0;linear_combination (1:ℚ)*h)⟩))))))))))
 .exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨(by change ((-8192)+(z.KN+(-2)*z.KV))<=0;linear_combination (1:ℚ)*e),(by change (8192+((-1)*z.KN+2*z.KV))<=0;linear_combination (1:ℚ)*e.symm),(by change ((-4088320)+(2816*z.joint+((-790)*z.KN+1580*z.KL)))<=0;linear_combination (1:ℚ)*h)⟩))))))))))
theorem Ooz (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):LTd z:=by
 rcases lt_trichotomy (z.KN-2*z.KL) 512 with h|h|h
 .left;change ((-512)+(z.KN+(-2)*z.KL))<0;linear_combination h
 .right;right;change ((-64)+z.joint)<=0;linear_combination (LN.CWP rfl).1 h
 .right;left;change (512+((-1)*z.KN+2*z.KL))<0;linear_combination h
theorem HTv (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Gaq z:=by
 rcases LN.HTI rfl with h|⟨_,h|h⟩
 .left;change ((-12288)+(z.KN+(-2)*z.KL))<=0;linarith only [h]
 .left;change ((-12288)+(z.KN+(-2)*z.KL))<=0;linear_combination h
 .right;change ((-33826)+(256*z.joint+((-129)*z.KN+258*z.KL)))<=0;linear_combination h
theorem LG0 (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Ijr z:=by
 rcases LN.Ha5 rfl with h|h|h|h
 .left;change ((-18688)+(z.KN+(-2)*z.KL))<=0;linear_combination h
 .right;left;change (23936+((-1)*z.KN+2*z.KL))<=0;linear_combination h
 .right;right;left;change ((-262144)+(64*z.joint+((-17)*z.KN+34*z.KL)))<=0;linear_combination h
 .right;right;right;change ((-8388608)+(1152*z.joint+((-164)*z.KN+328*z.KL)))<=0;linear_combination h
theorem HhA (z:KP) (ht:0<=z.dt) (h:1640000<150*z.db+220*z.dt+90*z.x4+183*z.ix):Gar z:=by
 change 1640000+((-150)*z.db+((-228)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linarith only[h,ht]
theorem AlP (z:KP) (ht:0<=z.dt) (h:1640000<150*z.db+220*z.dt+90*z.x4+183*z.ix):LrU z:=by
 apply ugD z
 linarith only [ht,h]
theorem LXM (z:KP) (LN:ACL 1024 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Iqm z:=by
 rcases LN.HSa rfl with h|⟨h,c⟩
 .left;change 6144+((-1)*z.KN+2*z.KL)<=0;linarith only[h]
 .right;constructor
  .change (-267)+z.joint<=0;linarith only[h]
  .exact c
theorem Ofm (z:KP) (LN:ACL 128 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Lbc z:=by
 rcases LN.HTh rfl with h|h|h
 .left;change -6144+(z.KN+(-2)*z.KL)<=0;linarith only[h]
 .right;left;change 8192+((-1)*z.KN+2*z.KL)<=0;linarith only[h]
 .right;right;change 2480+(2*z.joint+((-1)*z.KN+2*z.KL))<=0;linarith only[h]
theorem OY3 (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Lbd z:=by
 rcases LN.Cw4 rfl with h|h|h|h
 .left;change -16384+(z.KN+(-2)*z.KL)<=0;linarith only[h]
 .right;left;change 28672+((-1)*z.KN+2*z.KL)<=0;linarith only[h]
 .right;right;left;change -262144+(64*z.joint+((-17)*z.KN+34*z.KL))<=0;linarith only[h]
 .right;right;right;change 8192+((-1)*z.KN+2*z.KV)<=0;linarith only[h]
set_option maxHeartbeats 3800000 in
theorem LIP (z:KP) (LN:ACL 32 ((z.KV-z.KL)/2) (z.KN-2*z.KL) z.joint z.cr z.xr):Iqn z:=by
 rcases LN.HSN rfl with h|h|h|⟨j,h⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,i,k⟩|⟨h,i,k⟩
 .left;change ((-16384)+(z.KN+(-2)*z.KL))<=0;linarith only[h]
 .right;left;change (28672+((-1)*z.KN+2*z.KL))<=0;linarith only[h]
 .right;right;left;change ((-262144)+(64*z.joint+((-17)*z.KN+34*z.KL)))<=0;linarith only[h]
 .right;right;right;left;refine ⟨?_,?_,?_⟩
  .change ((-7340032)+(1152*z.joint+((-173)*z.KN+346*z.KL)))<=0;linarith only[h]
  .change ((-16384)+(z.KN+(-2)*z.KV))<=0;linarith only[j]
  .change (16384+((-1)*z.KN+2*z.KV))<=0;linarith only[j]
 .right;right;right;right;left;refine ⟨?_,?_⟩
  .change (23296+((-1)*z.KN+2*z.KL))<=0;linarith only[h]
  .change ((-49151)+(7*z.joint+((-1)*z.KN+2*z.KL)))<=0;linarith only[k]
 .right;right;right;right;right;left;refine ⟨?_,?_,?_⟩
  .change ((-16384)+(z.KN+(-2)*z.KV))<=0;linarith only[h]
  .change (16384+((-1)*z.KN+2*z.KV))<=0;linarith only[h]
  .change (15360+(z.joint+((-1)*z.KN+2*z.KL)))<=0;linarith only[k]
 .right;right;right;right;right;right;left;refine ⟨?_,?_,?_⟩
  .change ((-24576)+(z.KN+(-2)*z.KV))<=0;linarith only[h]
  .change (24576+((-1)*z.KN+2*z.KV))<=0;linarith only[h]
  .change ((-73727)+(9*z.joint+((-1)*z.KN+2*z.KL)))<=0;linarith only[k]
 .right;right;right;right;right;right;right;left;refine ⟨?_,?_,?_,?_⟩
  .change ((-8192)+(z.KN+(-2)*z.KV))<=0;linarith only[h]
  .change (8192+((-1)*z.KN+2*z.KV))<=0;linarith only[h]
  .change ((-23167)+(z.KN+(-2)*z.KL))<=0;linarith only[i]
  .change ((-10260480)+(1408*z.joint+((-183)*z.KN+366*z.KL)))<=0;linarith only[k]
 .right;right;right;right;right;right;right;right;refine ⟨?_,?_,?_,?_⟩
  .change ((-8192)+(z.KN+(-2)*z.KV))<=0;linarith only[h]
  .change (8192+((-1)*z.KN+2*z.KV))<=0;linarith only[h]
  .change (23168+((-1)*z.KN+2*z.KL))<=0;linarith only[i]
  .change ((-8241152)+(1152*z.joint+((-164)*z.KN+328*z.KL)))<=0;linarith only[k]
set_option maxHeartbeats 2000000 in
theorem Oye (z:KP) (d:ℚ)
 (Kw:(z.KN-2*z.KL)=4*((z.KV-z.KL)/2)+8192->16384<(z.KN-2*z.KL)->(z.KN-2*z.KL)<28672->64*z.joint<=262144+17*(z.KN-2*z.KL) \/6144<=d)
 (oI:z.JB<=16*((z.KV-z.KL)/2)+2*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)-d))
 (gs:4*z.sr<=21*(8*((z.KV-z.KL)/2)+((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)-d))+12*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp))
 (ms:2*z.mix<=28*((z.KV-z.KL)/2)+5*((z.KN-2*z.KL)-4*((z.KV-z.KL)/2)-d)+2*max 0 (8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp))
 (neg:(8*((z.KV-z.KL)/2)+2*z.KW-4*(z.Ku+z.KN-z.KL)-4*z.Kp)<0):Lbe z:=by
 rcases le_or_gt (z.KN-2*z.KL) 16384 with h|lo
 .left;change ((-16384)+(z.KN+(-2)*z.KL))<=0;linarith only[h]
 right
 rcases le_or_gt 28672 (z.KN-2*z.KL) with h|hi
 .left;change (28672+((-1)*z.KN+2*z.KL))<=0;linarith only[h]
 right
 rcases lt_trichotomy (z.KN-2*z.KL) (4*((z.KV-z.KL)/2)+8192) with h|he|h
 .right;left;change ((-8192)+(z.KN+(-2)*z.KV))<0;linarith only[h]
 .rcases Kw he lo hi with h|h
  .left;change ((-262144)+(64*z.joint+((-17)*z.KN+34*z.KL)))<=0;linarith only[h]
  rw [max_eq_left neg.le] at gs ms
  right;right;right
  refine ⟨?_,?_,?_⟩
  .change (12288+(z.JB+((-2)*z.KN+((-4)*z.KV+8*z.KL))))<=0;linarith only[oI,h]
  .change (30720+(2*z.mix+((-5)*z.KN+((-4)*z.KV+14*z.KL))))<=0;linarith only[ms,h]
  .change (129024+(4*z.sr+((-21)*z.KN+((-42)*z.KV+84*z.KL))))<=0;linarith only[gs,h]
 .right;right;left;change (8192+((-1)*z.KN+2*z.KV))<0;linarith only[h]
end ProximityPrize.SubmissionBinaryLower.uga.Frame
