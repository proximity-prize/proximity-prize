import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
private theorem _a0 (z:Site74) (h:((z.x18-z.x19)/2)=0):F343 z:=by change z.x18+((-1)*z.x19)≤0;linear_combination (2:ℚ)*h
private theorem _a1 (z:Site74) (h:z.cr≤0):F292 z:=h
private theorem _a2 (z:Site74) (h:4096≤(z.x15-2*z.x19)):F206 z:=by change 4096+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a3 (z:Site74) (h:z.joint≤278):F101 z:=by change (-278)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a4 (z:Site74) (h:(z.x15-2*z.x19)=2048):F191 z:=by change 2048+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a5 (z:Site74) (h:z.joint≤1):F113 z:=by change (-1)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a6 (z:Site74) (h:(z.x15-2*z.x19)≤3840):F70 z:=by change (-3840)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a7 (z:Site74) (h:(z.x15-2*z.x19)=1536):F186 z:=by change 1536+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a8 (z:Site74) (h:(z.x15-2*z.x19)=768):F171 z:=by change 768+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a9 (z:Site74) (h:(z.x15-2*z.x19)=1536):F81 z:=by change (-1536)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a10 (z:Site74) (h:(z.x15-2*z.x19)=2048):F77 z:=by change (-2048)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a11 (z:Site74) (h:(z.x15-2*z.x19)=512):F162 z:=by change 512+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a12 (z:Site74) (h:6400≤(z.x15-2*z.x19)):F216 z:=by change 6400+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a13 (z:Site74) (h:(z.x15-2*z.x19)=1024):F176 z:=by change 1024+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a14 (z:Site74) (h:2*z.joint+1370≤(z.x15-2*z.x19)):F183 z:=by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a15 (z:Site74) (h:z.xr≤0):F351 z:=h
private theorem _a16 (z:Site74) (h:(z.x15-2*z.x19)≤768):F88 z:=by change (-768)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a17 (z:Site74) (h:512*z.joint≤28735+148*(z.x15-2*z.x19)):F40 z:=by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a18 (z:Site74) (h:z.joint≤596):F91 z:=by change (-596)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a19 (z:Site74) (h:(z.x15-2*z.x19)=3072):F201 z:=by change 3072+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a20 (z:Site74) (h:(z.x15-2*z.x19)=256):F153 z:=by change 256+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a21 (z:Site74) (h:(z.x15-2*z.x19)=768):F88 z:=by change (-768)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a22 (z:Site74) (h:z.joint≤560):F92 z:=by change (-560)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a23 (z:Site74) (h:(z.x15-2*z.x19)=3584):F202 z:=by change 3584+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a24 (z:Site74) (h:2*z.joint+160≤(z.x15-2*z.x19)):F145 z:=by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a25 (z:Site74) (h:2304≤(z.x15-2*z.x19)):F193 z:=by change 2304+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a26 (z:Site74) (h:5120≤(z.x15-2*z.x19)):F210 z:=by change 5120+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a27 (z:Site74) (h:(z.x15-2*z.x19)≤512):F95 z:=by change (-512)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a28 (z:Site74) (h:2*z.joint+1460≤(z.x15-2*z.x19)):F184 z:=by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a29 (z:Site74) (h:7936≤(z.x15-2*z.x19)):F220 z:=by change 7936+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a30 (z:Site74) (h:(z.x15-2*z.x19)=512):F95 z:=by change (-512)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a31 (z:Site74) (h:1024≤(z.x15-2*z.x19)):F176 z:=by change 1024+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a32 (z:Site74) (h:(z.x15-2*z.x19)≤6144):F61 z:=by change (-6144)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a33 (z:Site74) (h:z.joint≤1048):F84 z:=by change (-1048)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a34 (z:Site74) (h:(z.x15-2*z.x19)=2560):F197 z:=by change 2560+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a35 (z:Site74) (h:z.joint≤161):F110 z:=by change (-161)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a36 (z:Site74) (h:z.joint≤210):F107 z:=by change (-210)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a37 (z:Site74) (h:z.joint≤249):F105 z:=by change (-249)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a38 (z:Site74) (h:(z.x15-2*z.x19)=1280):F180 z:=by change 1280+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a39 (z:Site74) (h:z.joint≤316):F100 z:=by change (-316)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a40 (z:Site74) (h:z.joint≤350):F99 z:=by change (-350)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a41 (z:Site74) (h:(z.x15-2*z.x19)=1792):F187 z:=by change 1792+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a42 (z:Site74) (h:z.joint≤698):F90 z:=by change (-698)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a43 (z:Site74) (h:4*z.joint+((z.x18-z.x19)/2)≤2200):F66 z:=by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))≤0;linear_combination (2:ℚ)*h
private theorem _a44 (z:Site74) (h:(z.x15-2*z.x19)=3072):F72 z:=by change (-3072)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a45 (z:Site74) (h:2*z.joint+((z.x18-z.x19)/2)≤(z.x15-2*z.x19)+120):F106 z:=by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))≤0;linear_combination (2:ℚ)*h
private theorem _a46 (z:Site74) (h:(z.x15-2*z.x19)=4096):F206 z:=by change 4096+((-1)*z.x15+(2*z.x19))≤0;linear_combination (-1:ℚ)*h
private theorem _a47 (z:Site74) (h:z.joint≤128):F111 z:=by change (-128)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a48 (z:Site74) (h:z.joint≤205):F108 z:=by change (-205)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a49 (z:Site74) (h:2*z.joint+((z.x18-z.x19)/2)≤2048):F68 z:=by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))≤0;linear_combination (2:ℚ)*h
private theorem _a50 (z:Site74) (h:((z.x18-z.x19)/2)=128):F104 z:=by change (-256)+(z.x18+((-1)*z.x19))≤0;linear_combination (2:ℚ)*h
private theorem _a51 (z:Site74) (h:((z.x18-z.x19)/2)≤128):F104 z:=by change (-256)+(z.x18+((-1)*z.x19))≤0;linear_combination (2:ℚ)*h
private theorem _a52 (z:Site74) (h:z.joint≤550):F93 z:=by change (-550)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a53 (z:Site74) (h:320*z.joint≤2097152+133*(z.x15-2*z.x19)):F22 z:=by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a54 (z:Site74) (h:((z.x18-z.x19)/2)=256):F97 z:=by change (-512)+(z.x18+((-1)*z.x19))≤0;linear_combination (2:ℚ)*h
private theorem _a55 (z:Site74) (h:((z.x18-z.x19)/2)≤256):F97 z:=by change (-512)+(z.x18+((-1)*z.x19))≤0;linear_combination (2:ℚ)*h
private theorem _a56 (z:Site74) (h:z.joint≤64):F112 z:=by change (-64)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a57 (z:Site74) (h:(z.x15-2*z.x19)=1024):F85 z:=by change (-1024)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a58 (z:Site74) (h:(z.x15-2*z.x19)=1280):F83 z:=by change (-1280)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a59 (z:Site74) (h:(z.x15-2*z.x19)=1792):F80 z:=by change (-1792)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a60 (z:Site74) (h:z.joint≤172):F109 z:=by change (-172)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a61 (z:Site74) (h:z.joint≤266):F102 z:=by change (-266)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a62 (z:Site74) (h:2048≤(z.x15-2*z.x19)):F191 z:=by change 2048+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a63 (z:Site74) (h:3072≤(z.x15-2*z.x19)):F201 z:=by change 3072+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a64 (z:Site74) (h:20*z.joint≤11*(z.x15-2*z.x19)):F309 z:=by change 20*z.joint+((-11)*z.x15+(22*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a65 (z:Site74) (h:z.x10=z.x11):F321 z:=by change (-1)*z.x10+(z.x11)≤0;linear_combination (-1:ℚ)*h
private theorem _a66 (z:Site74) (h:z.x11≤z.x10):F321 z:=by change (-1)*z.x10+(z.x11)≤0;linear_combination (1:ℚ)*h
private theorem _a67 (z:Site74) (h:z.x11=(2*z.x8+4*z.x14)):F328 z:=by change (-1)*z.x11+(4*z.x14+(2*z.x8))≤0;linear_combination (-1:ℚ)*h
private theorem _a69 (z:Site74) (h:z.x10=z.x11):F324 z:=by change z.x10+((-1)*z.x11)≤0;linear_combination (1:ℚ)*h
private theorem _a70 (z:Site74) (h:z.x10≤z.x11):F324 z:=by change z.x10+((-1)*z.x11)≤0;linear_combination (1:ℚ)*h
private theorem _a71 (z:Site74) (h:((z.x18-z.x19)/2)=128):F154 z:=by change 256+((-1)*z.x18+(z.x19))≤0;linear_combination (-2:ℚ)*h
private theorem _a72 (z:Site74) (h:((z.x18-z.x19)/2)=256):F164 z:=by change 512+((-1)*z.x18+(z.x19))≤0;linear_combination (-2:ℚ)*h
private theorem _a73 (z:Site74) (h:((z.x18-z.x19)/2)=384):F172 z:=by change 768+((-1)*z.x18+(z.x19))≤0;linear_combination (-2:ℚ)*h
private theorem _a74 (z:Site74) (h:32768≤(z.x15-2*z.x19)):F254 z:=by change 32768+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a75 (z:Site74) (h:(2*z.x8+4*z.x14)≤z.x10):F323 z:=by change (-1)*z.x10+(4*z.x14+(2*z.x8))≤0;linear_combination (1:ℚ)*h
private theorem _a76 (z:Site74) (h:z.x10=(2*z.x8+4*z.x14)):F323 z:=by change (-1)*z.x10+(4*z.x14+(2*z.x8))≤0;linear_combination (-1:ℚ)*h
private theorem _a77 (z:Site74) (h:(2*(z.x17-z.x19))≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))):F339 z:=by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))≤0;linear_combination (1:ℚ)*h
private theorem _a78 (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))):F339 z:=by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))≤0;linear_combination (-1:ℚ)*h
private theorem _a79 (z:Site74) (h:((z.x18-z.x19)/2)≤512):F86 z:=by change (-1024)+(z.x18+((-1)*z.x19))≤0;linear_combination (2:ℚ)*h
private theorem _a80 (z:Site74) (h:5*z.joint≤2*(z.x15-2*z.x19)+400):F98 z:=by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a81 (z:Site74) (h:8704≤(z.x15-2*z.x19)):F224 z:=by change 8704+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a82 (z:Site74) (h:z.x10=(2*z.x8+4*z.x14)):F325 z:=by change z.x10+((-4)*z.x14+((-2)*z.x8))≤0;linear_combination (1:ℚ)*h
private theorem _a83 (z:Site74) (h:(z.x15-2*z.x19)≤4608):F64 z:=by change (-4608)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a84 (z:Site74) (h:((z.x18-z.x19)/2)=384):F89 z:=by change (-768)+(z.x18+((-1)*z.x19))≤0;linear_combination (2:ℚ)*h
private theorem _a85 (z:Site74) (h:((z.x18-z.x19)/2)≤384):F89 z:=by change (-768)+(z.x18+((-1)*z.x19))≤0;linear_combination (2:ℚ)*h
private theorem _a86 (z:Site74) (h:12032≤(z.x15-2*z.x19)):F233 z:=by change 12032+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a87 (z:Site74) (h:10240≤(z.x15-2*z.x19)):F229 z:=by change 10240+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a88 (z:Site74) (h:(z.x15-2*z.x19)≤7040):F59 z:=by change (-7040)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a89 (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)):F340 z:=by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))≤0;linear_combination (-1:ℚ)*h
private theorem _a90 (z:Site74) (h:(z.x15-2*z.x19+4*z.x16)≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))):F340 z:=by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))≤0;linear_combination (1:ℚ)*h
private theorem _a91 (z:Site74) (h:7552*z.joint≤2097152+3771*(z.x15-2*z.x19)):F26 z:=by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a92 (z:Site74) (h:((z.x18-z.x19)/2)≤1408):F73 z:=by change (-2816)+(z.x18+((-1)*z.x19))≤0;linear_combination (2:ℚ)*h
private theorem _a93 (z:Site74) (h:576*z.joint≤2097152+265*(z.x15-2*z.x19)):F25 z:=by change (-2097152)+(576*z.joint+((-265)*z.x15+(530*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a94 (z:Site74) (h:z.x11=(2*z.x8+4*z.x14)):F329 z:=by change z.x11+((-4)*z.x14+((-2)*z.x8))≤0;linear_combination (1:ℚ)*h
private theorem _a95 (z:Site74) (h:7*z.joint≤25794+(z.x15-2*z.x19)):F41 z:=by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a96 (z:Site74) (h:z.joint≤532):F94 z:=by change (-532)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a97 (z:Site74) (h:z.joint≤834):F87 z:=by change (-834)+(z.joint)≤0;linear_combination (1:ℚ)*h
private theorem _a98 (z:Site74) (h:(z.x15-2*z.x19)≤15744):F48 z:=by change (-15744)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a99 (z:Site74) (h:(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))):F338 z:=by change z.x15+(4*z.x16+((-2)*z.x17))≤0;linear_combination (1:ℚ)*h
private theorem _a100 (z:Site74) (h:1000*z.joint≤899376+246*(z.x15-2*z.x19)-276*((z.x18-z.x19)/2)):F33 z:=by change (-449688)+(500*z.joint+((-123)*z.x15+(69*z.x18+(177*z.x19))))≤0;linear_combination (1/2:ℚ)*h
private theorem _a101 (z:Site74) (h:128*z.joint≤24576+65*(z.x15-2*z.x19)):F42 z:=by change (-24576)+(128*z.joint+((-65)*z.x15+(130*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a102 (z:Site74) (h:(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))):F336 z:=by change (-1)*z.x15+((-4)*z.x16+(2*z.x17))≤0;linear_combination (-1:ℚ)*h
private theorem _a103 (z:Site74) (h:4096≤z.cash):F203 z:=by change 4096+((-1)*z.cash)≤0;linear_combination (1:ℚ)*h
private theorem _a104 (z:Site74) (h:32767≤(z.x15-2*z.x19)):F253 z:=by change 32767+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a105 (z:Site74) (h:(z.x15-2*z.x19)=256):F103 z:=by change (-256)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a107 (z:Site74) (h:(z.x15-2*z.x19)≤20928):F44 z:=by change (-20928)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a108 (z:Site74) (h:25088≤(z.x15-2*z.x19)):F251 z:=by change 25088+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a109 (z:Site74) (h:(z.x15-2*z.x19)≤17248):F47 z:=by change (-17248)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a110 (z:Site74) (h:640*z.joint≤4194304+138*(z.x15-2*z.x19)):F23 z:=by change (-2097152)+(320*z.joint+((-69)*z.x15+(138*z.x19)))≤0;linear_combination (1/2:ℚ)*h
private theorem _a111 (z:Site74) (h:(z.x15-2*z.x19)≤12416):F52 z:=by change (-12416)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a112 (z:Site74) (h:14976≤(z.x15-2*z.x19)):F237 z:=by change 14976+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a113 (z:Site74) (h:8*z.joint≤17312+2*(z.x15-2*z.x19)):F55 z:=by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1/2:ℚ)*h
private theorem _a114 (z:Site74) (h:(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+2048):F190 z:=by change 2048+((-1)*z.x15+(2*z.x18))≤0;linear_combination (-1:ℚ)*h
private theorem _a115 (z:Site74) (h:(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+4096):F205 z:=by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (-1:ℚ)*h
private theorem _a116 (z:Site74) (h:(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192):F221 z:=by change 8192+((-1)*z.x15+(2*z.x18))≤0;linear_combination (-1:ℚ)*h
private theorem _a117 (z:Site74) (h:13520≤(z.x15-2*z.x19)):F235 z:=by change 13520+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a118 (z:Site74) (h:448*z.joint≤2097152+199*(z.x15-2*z.x19)):F24 z:=by change (-2097152)+(448*z.joint+((-199)*z.x15+(398*z.x19)))≤0;linear_combination (1:ℚ)*h
private theorem _a122 (z:Site74) (h:4*((z.x18-z.x19)/2)+4096≤(z.x15-2*z.x19)):F205 z:=by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*h
private theorem _a123 (z:Site74) (h:(z.x15-2*z.x19)≤1408):F82 z:=by change (-1408)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a124 (z:Site74) (h:7104≤(z.x15-2*z.x19)):F218 z:=by change 7104+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a125 (z:Site74) (h:128*z.joint≤17408+68*(z.x15-2*z.x19)):F67 z:=by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))≤0;linear_combination (1/4:ℚ)*h
private theorem _a126 (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)):F334 z:=by change (-3)*z.x15+((-4)*z.x16+(2*z.x18+(z.x8+(z.x9))))≤0;linear_combination (1:ℚ)*h
private theorem _a127 (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))≤(z.x15-2*z.x19+4*z.x16)):F334 z:=by change (-3)*z.x15+((-4)*z.x16+(2*z.x18+(z.x8+(z.x9))))≤0;linear_combination (1:ℚ)*h
private theorem _a129 (z:Site74) (h:1000*z.joint≤899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash):F32 z:=by change (-449688)+((-26)*z.cash+(500*z.joint+((-97)*z.x15+(17*z.x18+(177*z.x19)))))≤0;linear_combination (1/2:ℚ)*h
private theorem _a130 (z:Site74) (h:10752≤(z.x15-2*z.x19)):F232 z:=by change 10752+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a131 (z:Site74) (h:(z.x15-2*z.x19)≤12736):F51 z:=by change (-12736)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a132 (z:Site74) (h:(z.x15-2*z.x19)≤14016):F50 z:=by change (-14016)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a133 (z:Site74) (h:(z.x15-2*z.x19)≤15104):F49 z:=by change (-15104)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a134 (z:Site74) (h:((z.x18-z.x19)/2)≤3744):F58 z:=by change (-7488)+(z.x18+((-1)*z.x19))≤0;linear_combination (2:ℚ)*h
private theorem _a135 (z:Site74) (h:((z.x18-z.x19)/2)≤3904):F57 z:=by change (-7808)+(z.x18+((-1)*z.x19))≤0;linear_combination (2:ℚ)*h
private theorem _a136 (z:Site74) (h:15808≤(z.x15-2*z.x19)):F239 z:=by change 15808+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a137 (z:Site74) (h:18624≤(z.x15-2*z.x19)):F241 z:=by change 18624+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*h
private theorem _a138 (z:Site74) (h:256*z.joint≤9258+132*(z.x15-2*z.x19)):F63 z:=by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))≤0;linear_combination (1/2:ℚ)*h
theorem atom0 (z:Site74) (h:0≤1330971969190016-4178553200*z.x1-84921040*z.back-2717975113*z.x4-4976208520*z.x5+5074039447*z.x6-7665929200*z.db-1850840640*z.dt+4263474240*z.du-6793683200*z.ix-18059411353*z.j-12200000000*z.l+20840000000*z.g):F0 z:=by
 change (-1330971969190016)+(84921040*z.back+(7665929200*z.db+(1850840640*z.dt+((-4263474240)*z.du+((-20840000000)*z.g+(6793683200*z.ix+(18059411353*z.j+(12200000000*z.l+(4178553200*z.x1+(2717975113*z.x4+(4976208520*z.x5+((-5074039447)*z.x6))))))))))))≤0
 linear_combination (1:ℚ)*h
theorem atom1 (z:Site74) (h:0≤1299644809476992-4080424400*z.x1-87101680*z.back-2577184851*z.x4-2789394400*z.x5+4978354149*z.x6-7862777960*z.db-2103794880*z.dt+4167526080*z.du-6968134400*z.ix-19906763251*z.j-12200000000*z.l+20840000000*z.g):F1 z:=by
 change (-1299644809476992)+(87101680*z.back+(7862777960*z.db+(2103794880*z.dt+((-4167526080)*z.du+((-20840000000)*z.g+(6968134400*z.ix+(19906763251*z.j+(12200000000*z.l+(4080424400*z.x1+(2577184851*z.x4+(2789394400*z.x5+((-4978354149)*z.x6))))))))))))≤0
 linear_combination (1:ℚ)*h
theorem atom2 (z:Site74) (h:0≤1214520589236608-3807119600*z.x1-93175120*z.back-2173094689*z.x4-3814346440*z.x5+4687838271*z.x6-8411034840*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-17745870769*z.j-12200000000*z.l+20840000000*z.g):F2 z:=by
 change (-1214520589236608)+(93175120*z.back+(8411034840*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-20840000000)*z.g+(7454009600*z.ix+(17745870769*z.j+(12200000000*z.l+(3807119600*z.x1+(2173094689*z.x4+(3814346440*z.x5+((-4687838271)*z.x6))))))))))))≤0
 linear_combination (1:ℚ)*h
theorem atom3 (z:Site74) (h:0≤1123069326107264-3503538800*z.x1-99921360*z.back-1729438377*z.x4-2868127840*z.x5+4375527543*z.x6-9020027000*z.db-3590877760*z.dt+3603460160*z.du-7993708800*z.ix-17109353017*z.j-12200000000*z.l+20840000000*z.g):F3 z:=by
 change (-1123069326107264)+(99921360*z.back+(9020027000*z.db+(3590877760*z.dt+((-3603460160)*z.du+((-20840000000)*z.g+(7993708800*z.ix+(17109353017*z.j+(12200000000*z.l+(3503538800*z.x1+(1729438377*z.x4+(2868127840*z.x5+((-4375527543)*z.x6))))))))))))≤0
 linear_combination (1:ℚ)*h
theorem atom4 (z:Site74) (h:0≤1402757366649856-4398279200*z.x1-80038240*z.back-5478925358*z.x4-5673928600*z.x5+5315231162*z.x6-7225152160*z.db-1284435840*z.dt+4478317440*z.du-6403059200*z.ix-17925546518*z.j-7600000000*z.l+20840000000*z.g):F4 z:=by
 change (-701378683324928)+(40019120*z.back+(3612576080*z.db+(642217920*z.dt+((-2239158720)*z.du+((-10420000000)*z.g+(3201529600*z.ix+(8962773259*z.j+(3800000000*z.l+(2199139600*z.x1+(2739462679*z.x4+(2836964300*z.x5+((-2657615581)*z.x6))))))))))))≤0
 linear_combination (1/2:ℚ)*h
theorem atom5 (z:Site74) (h:0≤1402756070649856-4398279200*z.x1-80038240*z.back-3046649318*z.x4-5673928600*z.x5+5315231162*z.x6-7225152160*z.db-1284435840*z.dt+4478317440*z.du-6403059200*z.ix-17925441118*z.j-12200000000*z.l+20840000000*z.g):F5 z:=by
 change (-701378035324928)+(40019120*z.back+(3612576080*z.db+(642217920*z.dt+((-2239158720)*z.du+((-10420000000)*z.g+(3201529600*z.ix+(8962720559*z.j+(6100000000*z.l+(2199139600*z.x1+(1523324659*z.x4+(2836964300*z.x5+((-2657615581)*z.x6))))))))))))≤0
 linear_combination (1/2:ℚ)*h
theorem atom6 (z:Site74) (h:0≤1140157628699520-3561182000*z.x1-98640400*(z.back+z.boost)-1813420525*z.x4-3047282880*z.x5+4434357795*z.x6-8904392360*z.db-3442286400*z.dt+3659822400*z.du-7891232000*z.ix-17253281205*z.j-12200000000*z.l+20840000000*z.g):F6 z:=by
 change (-228031525739904)+(19728080*z.back+(19728080*z.boost+(1780878472*z.db+(688457280*z.dt+((-731964480)*z.du+((-4168000000)*z.g+(1578246400*z.ix+(3450656241*z.j+(2440000000*z.l+(712236400*z.x1+(362684105*z.x4+(609456576*z.x5+((-886871559)*z.x6)))))))))))))≤0
 linear_combination (1/5:ℚ)*h
theorem atom7 (z:Site74) (h:0≤1160455312809984-3629052800*z.x1-97132160*(z.back+z.boost)+1369518808*z.x4-3259896440*z.x5+4505231208*z.x6-9538319880*z.db-3267330560*z.dt+3726184960*z.du-7770572800*z.ix-17407055312*z.j-17968000000*z.l+27200000000*z.g):F7 z:=by
 change (-145056914101248)+(12141520*z.back+(12141520*z.boost+(1192289985*z.db+(408416320*z.dt+((-465773120)*z.du+((-3400000000)*z.g+(971321600*z.ix+(2175881914*z.j+(2246000000*z.l+(453631600*z.x1+((-171189851)*z.x4+(407487055*z.x5+((-563153901)*z.x6)))))))))))))≤0
 linear_combination (1/8:ℚ)*h
theorem atom8 (z:Site74) (h:1000000*z.x1+2350477*z.x4+1175133*z.x5-1103560*z.x6-85519*z.x27<291457000000):F8 z:=by
 change (-291457000000)+(1000000*z.x1+((-85519)*z.x27+(2350477*z.x4+(1175133*z.x5+((-1103560)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom9 (z:Site74) (h:1000000*z.x1+2308008*z.x4+1153875*z.x5-1087569*z.x6-89769*z.x27<290057471477):F9 z:=by
 change (-290057471477)+(1000000*z.x1+((-89769)*z.x27+(2308008*z.x4+(1153875*z.x5+((-1087569)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom10 (z:Site74) (h:1000000*z.x1+2294668*z.x4+1147192*z.x5-1103801*z.x6-96674*z.x27<287670000000):F10 z:=by
 change (-287670000000)+(1000000*z.x1+((-96674)*z.x27+(2294668*z.x4+(1147192*z.x5+((-1103801)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom11 (z:Site74) (h:1000000*z.x1+2277384*z.x4+1138549*z.x5-1095446*z.x6-99008*z.x27<286947758296):F11 z:=by
 change (-286947758296)+(1000000*z.x1+((-99008)*z.x27+(2277384*z.x4+(1138549*z.x5+((-1095446)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom12 (z:Site74) (h:1000000*z.x1+2244772*z.x4+1122289*z.x5-1101832*z.x6-109671*z.x27<284235000000):F12 z:=by
 change (-284235000000)+(1000000*z.x1+((-109671)*z.x27+(2244772*z.x4+(1122289*z.x5+((-1101832)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom13 (z:Site74) (h:1000000*z.x1+2143824*z.x4+1071734*z.x5-1075335*z.x6-123822*z.x27<280759961601):F13 z:=by
 change (-280759961601)+(1000000*z.x1+((-123822)*z.x27+(2143824*z.x4+(1071734*z.x5+((-1075335)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom11130 (z:Site74) (h:1000000*z.x1+2149203*z.x4+1074423*z.x5-1080019*z.x6-124132*z.x27<280660626091):F11130 z:=by
 change (-280660626091)+(1000000*z.x1+((-124132)*z.x27+(2149203*z.x4+(1074423*z.x5+((-1080019)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom145002 (z:Site74) (h:623725748+(-2366)*z.x4+(-2366)*z.x5+5992*z.x6+(-2694)*z.x27<0):F145002 z:=by
 change (623725748+(((-2694)*z.x27)+(((-2366)*z.x4)+(((-2366)*z.x5)+(5992*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom145003 (z:Site74) (h:(-2826222384142)+10000000*z.x1+21859579*z.x4+10928086*z.x5+(-10671644)*z.x6+(-1152919)*z.x27<0):F145003 z:=by
 change ((-2826222384142)+((10000000*z.x1)+(((-1152919)*z.x27)+((21859579*z.x4)+((10928086*z.x5)+((-10671644)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem split145002 (z:Site74) (h:623725748+(-2366)*z.x4+(-2366)*z.x5+5992*z.x6+(-2694)*z.x27<0 ∨ (-2826222384142)+10000000*z.x1+21859579*z.x4+10928086*z.x5+(-10671644)*z.x6+(-1152919)*z.x27<0):F145002 z ∨ F145003 z:=Or.imp (atom145002 z) (atom145003 z) h
theorem atom145030 (z:Site74) (h:669037496+(-2342)*z.x4+(-2342)*z.x5+4696*z.x6+(-2646)*z.x27<0):F145030 z:=by
 change (669037496+(((-2646)*z.x27)+(((-2342)*z.x4)+(((-2342)*z.x5)+(4696*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom145031 (z:Site74) (h:(-2850505477404)+10000000*z.x1+22452546*z.x4+11224681*z.x5+(-11215955)*z.x6+(-1057454)*z.x27<0):F145031 z:=by
 change ((-2850505477404)+((10000000*z.x1)+(((-1057454)*z.x27)+((22452546*z.x4)+((11224681*z.x5)+((-11215955)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem split145030 (z:Site74) (h:669037496+(-2342)*z.x4+(-2342)*z.x5+4696*z.x6+(-2646)*z.x27<0 ∨ (-2850505477404)+10000000*z.x1+22452546*z.x4+11224681*z.x5+(-11215955)*z.x6+(-1057454)*z.x27<0):F145030 z ∨ F145031 z:=Or.imp (atom145030 z) (atom145031 z) h
theorem atom145014 (z:Site74) (h:658482590+(-2620)*z.x4+(-2620)*z.x5+6508*z.x6+(-2992)*z.x27<0):F145014 z:=by
 change (658482590+(((-2992)*z.x27)+(((-2620)*z.x4)+(((-2620)*z.x5)+(6508*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom145015 (z:Site74) (h:(-2815587077206)+10000000*z.x1+21552439*z.x4+10774626*z.x5+(-10555341)*z.x6+(-1199167)*z.x27<0):F145015 z:=by
 change ((-2815587077206)+((10000000*z.x1)+(((-1199167)*z.x27)+((21552439*z.x4)+((10774626*z.x5)+((-10555341)*z.x6))))))<0
 linear_combination (1:ℚ)*h
theorem split145014 (z:Site74) (h:658482590+(-2620)*z.x4+(-2620)*z.x5+6508*z.x6+(-2992)*z.x27<0 ∨ (-2815587077206)+10000000*z.x1+21552439*z.x4+10774626*z.x5+(-10555341)*z.x6+(-1199167)*z.x27<0):F145014 z ∨ F145015 z:=Or.imp (atom145014 z) (atom145015 z) h
theorem atom140972 (z:Site74) (h:1000000*z.x1+2170494*z.x4+1085083*z.x5-1059403*z.x6-116374*z.x27<282397204273):F140972 z:=by
 change (-282397204273)+(1000000*z.x1+((-116374)*z.x27+(2170494*z.x4+(1085083*z.x5+((-1059403)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem atom17 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F17 z:=by
 change ((-1381616512)+(80*z.back+(80*z.boost+((-32000)*z.db+((-38720)*z.dt+((-4480)*z.du+(48000*z.g+((-33600)*z.ix+((-22079)*z.j+((-32400)*z.l+(4400*z.x1+(15453*z.x4+(5652*z.x5+(-5347)*z.x6)))))))))))))≤0
 have hn:0≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=le_max_left _ _
 linarith only[h,hn]
theorem pay78x11 (z:Site74):-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6-415800*z.db+318472*z.dt-15752*z.du+371360*z.ix-38236*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;exact le_max_left _ _
theorem pay78x22 (z:Site74):-1167524160+440*z.x1+9768*z.back-537240*z.x4-441804*z.x5-43001*z.x6-783200*z.db+693088*z.dt-10208*z.du+781440*z.ix-31944*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;exact le_max_left _ _
theorem pay78x26 (z:Site74):801261760-8840*z.x1+11752*z.back-646360*z.x4-551356*z.x5-41149*z.x6-904800*z.db+843232*z.dt-2912*z.du+904800*z.ix-18616*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;exact le_max_left _ _
theorem pay78x31 (z:Site74):4205973360-24490*z.x1+14322*z.back-787710*z.x4-700941*z.x5-34652*z.x6-1047800*z.db+1041352*z.dt+10168*z.du+1047800*z.ix+6324*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;exact le_max_left _ _
theorem pay79x19 (z:Site74):-2203706640+5510*z.x1+8322*z.back-457710*z.x4-365541*z.x5-42437*z.x6-687800*z.db+585352*z.dt-13832*z.du+665760*z.ix-38076*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_right;exact le_max_left _ _
theorem pay79x29 (z:Site74):2718258160-17690*z.x1+13282*z.back-730510*z.x4-639421*z.x5-37809*z.x6-991800*z.db+960712*z.dt+4408*z.du+991800*z.ix-4756*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_right;exact le_max_right _ _
theorem pay78x16 (z:Site74):-2862397440+8960*z.x1+6912*z.back-380160*z.x4-294336*z.x5-40199*z.x6-588800*z.db+481792*z.dt-15872*z.du+552960*z.ix-40896*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;exact le_max_right _ _
theorem atom4817 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F4817 z:=by
 change ((-348475473040)+(24642*z.back+(20000*z.boost+((-8415800)*z.db+((-9361528)*z.dt+((-1135752)*z.du+(12000000*z.g+((-8028640)*z.ix+((-5557986)*z.j+((-8100000)*z.l+(1111110*z.x1+(3607940*z.x4+(1226099*z.x5+(-1369501)*z.x6)))))))))))))≤0
 linarith only[h,pay78x11 z]
theorem pivotPay79x11 (z:Site74):-30698540749+99039*z.x1+6592*z.back+30210*z.x4-89872*z.x5-141128*z.x6-132159*z.db-422369*z.dt-105632*z.du-264000*z.ix+162930*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;exact le_max_left _ _
theorem atom792411 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F792411 z:=by
 change ((-376052668749)+(26592*z.back+(20000*z.boost+((-8132159)*z.db+((-10102369)*z.dt+((-1225632)*z.du+(12000000*z.g+((-8664000)*z.ix+((-5356820)*z.j+((-8100000)*z.l+(1199039*z.x1+(3893460*z.x4+(1323128*z.x5+(-1477878)*z.x6)))))))))))))≤0
 linarith only[h,pivotPay79x11 z]
theorem pivotPay79x22 (z:Site74):-60725933125+189578*z.x1+14884*z.back+34417*z.x4-274880*z.x5-280145*z.x6-230313*z.db-851538*z.dt-204463*z.du-528000*z.ix+406046*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;exact le_max_left _ _
theorem atom792422 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F792422 z:=by
 change ((-406080061125)+(34884*z.back+(20000*z.boost+((-8230313)*z.db+((-10531538)*z.dt+((-1324463)*z.du+(12000000*z.g+((-8928000)*z.ix+((-5113704)*z.j+((-8100000)*z.l+(1289578*z.x1+(3897667*z.x4+(1138120*z.x5+(-1616895)*z.x6)))))))))))))≤0
 linarith only[h,pivotPay79x22 z]
theorem pivotPay79x26 (z:Site74):-71443694065+219951*z.x1+18409*z.back+28149*z.x4-370689*z.x5-330064*z.x6-255807*z.db-1009639*z.dt-238362*z.du-666775*z.ix+518500*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;exact le_max_left _ _
theorem atom792426 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F792426 z:=by
 change ((-416797822065)+(38409*z.back+(20000*z.boost+((-8255807)*z.db+((-10689639)*z.dt+((-1358362)*z.du+(12000000*z.g+((-9066775)*z.ix+((-5001250)*z.j+((-8100000)*z.l+(1319951*z.x1+(3891399*z.x4+(1042311*z.x5+(-1666814)*z.x6)))))))))))))≤0
 linarith only[h,pivotPay79x26 z]
theorem pivotPay79x31 (z:Site74):-84664554320+255684*z.x1+23263*z.back+13481*z.x4-515447*z.x5-391907*z.x6-278740*z.db-1209053*z.dt-278948*z.du-867479*z.ix+680137*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;exact le_max_left _ _
theorem atom792431 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F792431 z:=by
 change ((-430018682320)+(43263*z.back+(20000*z.boost+((-8278740)*z.db+((-10889053)*z.dt+((-1398948)*z.du+(12000000*z.g+((-9267479)*z.ix+((-4839613)*z.j+((-8100000)*z.l+(1355684*z.x1+(3876731*z.x4+(897553*z.x5+(-1728657)*z.x6)))))))))))))≤0
 linarith only[h,pivotPay79x31 z]
theorem pivotPay79x19 (z:Site74):-52612858230+165851*z.x1+12429*z.back+36223*z.x4-213620*z.x5-242471*z.x6-207405*z.db-733720*z.dt-178281*z.du-456000*z.ix+330636*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_right;exact le_max_left _ _
theorem atom792419 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F792419 z:=by
 change ((-397966986230)+(32429*z.back+(20000*z.boost+((-8207405)*z.db+((-10413720)*z.dt+((-1298281)*z.du+(12000000*z.g+((-8856000)*z.ix+((-5189114)*z.j+((-8100000)*z.l+(1265851*z.x1+(3899473*z.x4+(1199380*z.x5+(-1579221)*z.x6)))))))))))))≤0
 linarith only[h,pivotPay79x19 z]
theorem pivotPay79x29 (z:Site74):-79401082546+241706*z.x1+21258*z.back+20311*z.x4-454018*z.x5-367248*z.x6-270827*z.db-1129035*z.dt-262966*z.du-783720*z.ix+612511*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_right;exact le_max_right _ _
theorem atom792429 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F792429 z:=by
 change ((-424755210546)+(41258*z.back+(20000*z.boost+((-8270827)*z.db+((-10809035)*z.dt+((-1382966)*z.du+(12000000*z.g+((-9183720)*z.ix+((-4907239)*z.j+((-8100000)*z.l+(1341706*z.x1+(3883561*z.x4+(958982*z.x5+(-1703998)*z.x6)))))))))))))≤0
 linarith only[h,pivotPay79x29 z]
theorem pivotPay79x16 (z:Site74):-44440490030+141373*z.x1+10125*z.back+35731*z.x4-160765*z.x5-204611*z.x6-181493*z.db-616502*z.dt-151499*z.du-384000*z.ix+262310*z.j≤ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j:=by apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_left;apply le_max_of_le_left;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;apply le_max_of_le_right;exact le_max_right _ _
theorem atom792416 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F792416 z:=by
 change ((-389794618030)+(30125*z.back+(20000*z.boost+((-8181493)*z.db+((-10296502)*z.dt+((-1271499)*z.du+(12000000*z.g+((-8784000)*z.ix+((-5257440)*z.j+((-8100000)*z.l+(1241373*z.x1+(3898981*z.x4+(1252235*z.x5+(-1541361)*z.x6)))))))))))))≤0
 linarith only[h,pivotPay79x16 z]
theorem atom791719 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F791719 z:=by
 change ((-347557834640)+(28322*z.back+(20000*z.boost+((-8687800)*z.db+((-9094648)*z.dt+((-1133832)*z.du+(12000000*z.g+((-7734240)*z.ix+((-5557826)*z.j+((-8100000)*z.l+(1105510*z.x1+(3405540*z.x4+(1047459*z.x5+(-1379187)*z.x6)))))))))))))≤0
 linarith only[h,pay79x19 z]
theorem atom791729 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F791729 z:=by
 change ((-342635869840)+(33282*z.back+(20000*z.boost+((-8991800)*z.db+((-8719288)*z.dt+((-1115592)*z.du+(12000000*z.g+((-7408200)*z.ix+((-5524506)*z.j+((-8100000)*z.l+(1082310*z.x1+(3132740*z.x4+(773579*z.x5+(-1374559)*z.x6)))))))))))))≤0
 linarith only[h,pay79x29 z]
theorem atom180591 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F180591 z:=by
 change ((-346521652160)+(29768*z.back+(20000*z.boost+((-8783200)*z.db+((-8986912)*z.dt+((-1130208)*z.du+(12000000*z.g+((-7618560)*z.ix+((-5551694)*z.j+((-8100000)*z.l+(1100440*z.x1+(3326010*z.x4+(971196*z.x5+(-1379751)*z.x6)))))))))))))≤0
 linarith only[h,pay78x22 z]
theorem atom180607 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F180607 z:=by
 change ((-344552866240)+(31752*z.back+(20000*z.boost+((-8904800)*z.db+((-8836768)*z.dt+((-1122912)*z.du+(12000000*z.g+((-7495200)*z.ix+((-5538366)*z.j+((-8100000)*z.l+(1091160*z.x1+(3216890*z.x4+(861644*z.x5+(-1377899)*z.x6)))))))))))))≤0
 linarith only[h,pay78x26 z]
theorem atom180627 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F180627 z:=by
 change ((-341148154640)+(34322*z.back+(20000*z.boost+((-9047800)*z.db+((-8638648)*z.dt+((-1109832)*z.du+(12000000*z.g+((-7352200)*z.ix+((-5513426)*z.j+((-8100000)*z.l+(1075510*z.x1+(3075540*z.x4+(712059*z.x5+(-1371402)*z.x6)))))))))))))≤0
 linarith only[h,pay78x31 z]
theorem atom180567 (z:Site74) (h:-345354128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j+ucl.work76 z.x1 z.x4 z.x5 z.x6 z.db z.dt z.du z.ix z.back z.j-8100000*z.l+12000000*z.g≤0):F180567 z:=by
 change ((-348216525440)+(26912*z.back+(20000*z.boost+((-8588800)*z.db+((-9198208)*z.dt+((-1135872)*z.du+(12000000*z.g+((-7847040)*z.ix+((-5560646)*z.j+((-8100000)*z.l+(1108960*z.x1+(3483090*z.x4+(1118664*z.x5+(-1376949)*z.x6)))))))))))))≤0
 linarith only[h,pay78x16 z]
theorem atom4818 (z:Site74) (h:0≤1214513666844288-3807119600*z.x1+73710311*z.x4-3814347280*z.x5+4687838871*z.x6-8851636600*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-93175120*z.back-17745886689*z.j-16200000000*z.l+24000000000*z.g-104094928*z.boost):F4818 z:=by
 change ((-1214513666844288)+(93175120*z.back+(104094928*z.boost+(8851636600*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-24000000000)*z.g+(7454009600*z.ix+(17745886689*z.j+(16200000000*z.l+(3807119600*z.x1+((-73710311)*z.x4+(3814347280*z.x5+(-4687838871)*z.x6)))))))))))))≤0
 linarith only[h]
theorem atom4819 (z:Site74) (h:0≤1299628606696832-4080424400*z.x1+2563082469*z.x4-4675690320*z.x5+4978354989*z.x6-8698989720*z.db-2103794880*z.dt+4167526080*z.du-6968134400*z.ix-87101680*z.back-18020494251*z.j-20736000000*z.l+30720000000*z.g-107738992*z.boost):F4819 z:=by
 change ((-1299628606696832)+(87101680*z.back+(107738992*z.boost+(8698989720*z.db+(2103794880*z.dt+((-4167526080)*z.du+((-30720000000)*z.g+(6968134400*z.ix+(18020494251*z.j+(20736000000*z.l+(4080424400*z.x1+((-2563082469)*z.x4+(4675690320*z.x5+(-4978354989)*z.x6)))))))))))))≤0
 linarith only[h]
theorem atom4820 (z:Site74) (h:0≤1214506556110208-3807119600*z.x1+3045495511*z.x4-3814348240*z.x5+4687839791*z.x6-9310778800*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-93175120*z.back-17745903529*z.j-20952000000*z.l+31040000000*z.g-104094928*z.boost):F4820 z:=by
 change ((-1214506556110208)+(93175120*z.back+(104094928*z.boost+(9310778800*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-31040000000)*z.g+(7454009600*z.ix+(17745903529*z.j+(20952000000*z.l+(3807119600*z.x1+((-3045495511)*z.x4+(3814348240*z.x5+(-4687839791)*z.x6)))))))))))))≤0
 linarith only[h]
theorem atom4821 (z:Site74) (h:0≤1249215687820544-3919464800*z.x1-82901202*z.x4-4187967640*z.x5+4826499478*z.x6-8614463200*z.db-2518712960*z.dt+4010143360*z.du-7254284800*z.ix-90678560*z.back-17857749802*z.j-16200000000*z.l+24000000000*z.g-105592864*z.boost):F4821 z:=by
 change ((-624607843910272)+(45339280*z.back+(52796432*z.boost+(4307231600*z.db+(1259356480*z.dt+((-2005071680)*z.du+((-12000000000)*z.g+(3627142400*z.ix+(8928874901*z.j+(8100000000*z.l+(1959732400*z.x1+(41450601*z.x4+(2093983820*z.x5+(-2413249739)*z.x6)))))))))))))≤0
 linarith only[h]
theorem atom18 (z:Site74) (h:1000*z.x1+1266*(2*z.x4+z.x5)≤318825000+1186*z.x6):F18 z:=by
 change (-159412500)+(500*z.x1+(1266*z.x4+(633*z.x5+((-593)*z.x6))))≤0
 linear_combination (1/2:ℚ)*h
theorem atom19 (z:Site74) (h:1000*z.x1+1278*(2*z.x4+z.x5)≤318431000+1210*z.x6):F19 z:=by
 change (-159215500)+(500*z.x1+(1278*z.x4+(639*z.x5+((-605)*z.x6))))≤0
 linear_combination (1/2:ℚ)*h
theorem atom20 (z:Site74) (h:1000*z.x1+1275*(2*z.x4+z.x5)≤318546000+1200*z.x6):F20 z:=by
 change (-12741840)+(40*z.x1+(102*z.x4+(51*z.x5+((-48)*z.x6))))≤0
 linear_combination (1/25:ℚ)*h
theorem atom21 (z:Site74) (h:4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)≤4380000+8*z.x6):F21 z:=by
 change (-2190000)+(6*z.x1+(4*z.x14+(3*z.x15+((-6)*z.x19+((-2)*z.x27+(10*z.x4+(10*z.x5+((-4)*z.x6+(2*z.x8)))))))))≤0
 linear_combination (1/2:ℚ)*h
theorem atom27 (z:Site74) (h:4*z.x1+5*(z.x4+z.x5)≤1048577+z.x27):F27 z:=by
 change (-1048577)+(4*z.x1+((-1)*z.x27+(5*z.x4+(5*z.x5))))≤0
 linear_combination (1:ℚ)*h
theorem atom28 (z:Site74) (h:128*z.joint≤524288+((z.x18-z.x19)/2)):F28 z:=by
 change (-1048576)+(256*z.joint+((-1)*z.x18+(z.x19)))≤0
 linear_combination (2:ℚ)*h
theorem atom29 (z:Site74) (h:256*z.joint≤524288+((z.x18-z.x19)/2)):F29 z:=by
 change (-1048576)+(512*z.joint+((-1)*z.x18+(z.x19)))≤0
 linear_combination (2:ℚ)*h
theorem atom30 (z:Site74) (h:512*z.joint≤524288+((z.x18-z.x19)/2)):F30 z:=by
 change (-1048576)+(1024*z.joint+((-1)*z.x18+(z.x19)))≤0
 linear_combination (2:ℚ)*h
theorem atom31 (z:Site74) (h:2048*z.joint≤524288+((z.x18-z.x19)/2)):F31 z:=by
 change (-1048576)+(4096*z.joint+((-1)*z.x18+(z.x19)))≤0
 linear_combination (2:ℚ)*h
theorem atom34 (z:Site74) (h:z.x27<193329):F34 z:=by
 change (-193329)+(z.x27)<0
 linear_combination (1:ℚ)*h
theorem atom35 (z:Site74) (h:2*z.x14+3*(z.x15-2*z.x19)+2*z.x4+2*z.x5≤150000):F35 z:=by
 change (-150000)+(2*z.x14+(3*z.x15+((-6)*z.x19+(2*z.x4+(2*z.x5)))))≤0
 linear_combination (1:ℚ)*h
theorem atom43 (z:Site74) (h:z.x4+z.x5+z.x6≤24100):F43 z:=by
 change (-24100)+(z.x4+(z.x5+(z.x6)))≤0
 linear_combination (1:ℚ)*h
theorem atom46 (z:Site74) (h:z.x6≤23813):F46 z:=by
 change (-23813)+(z.x6)≤0
 linear_combination (1:ℚ)*h
theorem atom65 (z:Site74) (h:3*z.joint≤4550+(z.x15-2*z.x19)):F65 z:=by
 change (-4550)+(3*z.joint+((-1)*z.x15+(2*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem urv (z:Site74) (h:2*z.x13+1≤z.x8+z.x9):F114 z:=by
 change 1+(2*z.x13+((-1)*z.x8+((-1)*z.x9)))≤0
 linear_combination (1:ℚ)*h
theorem udf (z:Site74) (h:2*z.x17+z.x15+1≤z.x8+z.x9):F115 z:=by
 change 1+(z.x15+(2*z.x17+((-1)*z.x8+((-1)*z.x9))))≤0
 linear_combination (1:ℚ)*h
theorem uADq (z:Site74) (h:z.x9+2*z.ix+z.sl+2≤z.x1):F116 z:=by
 change 2+(2*z.ix+(z.sl+((-1)*z.x1+(z.x9))))≤0
 linear_combination (1:ℚ)*h
theorem ue8 (z:Site74) (h:z.x9+2*z.ix+2≤z.x1):F117 z:=by
 change 2+(2*z.ix+((-1)*z.x1+(z.x9)))≤0
 linear_combination (1:ℚ)*h
theorem udr (z:Site74) (h:z.x9+2≤z.x1):F118 z:=by
 change 2+((-1)*z.x1+(z.x9))≤0
 linear_combination (1:ℚ)*h
theorem uADr (z:Site74) (h:2*z.x13+z.x12+5*z.ix+3≤2*z.x1):F120 z:=by
 change 3+(5*z.ix+((-2)*z.x1+(z.x12+(2*z.x13))))≤0
 linear_combination (1:ℚ)*h
theorem uz4 (z:Site74) (h:2*z.x13+7*z.ix+3≤2*z.x1):F121 z:=by
 change 3+(7*z.ix+((-2)*z.x1+(2*z.x13)))≤0
 linear_combination (1:ℚ)*h
theorem ug9 (z:Site74) (h:2*z.x13+z.x12+3≤2*z.x1):F122 z:=by
 change 3+((-2)*z.x1+(z.x12+(2*z.x13)))≤0
 linear_combination (1:ℚ)*h
theorem ud8 (z:Site74) (h:z.x10+z.x12+3*z.ix+5≤2*z.x1):F125 z:=by
 change 5+(3*z.ix+((-2)*z.x1+(z.x10+(z.x12))))≤0
 linear_combination (1:ℚ)*h
theorem uen (z:Site74) (h:z.x10+5*z.ix+5≤2*z.x1):F126 z:=by
 change 5+(5*z.ix+((-2)*z.x1+(z.x10)))≤0
 linear_combination (1:ℚ)*h
theorem ueo (z:Site74) (h:z.x10+z.x12+5≤2*z.x1):F127 z:=by
 change 5+((-2)*z.x1+(z.x10+(z.x12)))≤0
 linear_combination (1:ℚ)*h
theorem uwd (z:Site74) (h:9+2*z.x11+z.x17+z.x18≤3*z.x1+z.x12+2*z.x13):F129 z:=by
 change 9+((-3)*z.x1+(2*z.x11+((-1)*z.x12+((-2)*z.x13+(z.x17+(z.x18))))))≤0
 linear_combination (1:ℚ)*h
theorem ueR (z:Site74) (h:z.x8+(z.x15-2*z.x19)+4*(z.x10+z.x14-(524288+(z.x18-z.x19)/2))+2097176≤9*z.x1):F130 z:=by
 change 24+((-9)*z.x1+(4*z.x10+(4*z.x14+(z.x15+((-2)*z.x18+(z.x8))))))≤0
 linear_combination (1:ℚ)*h
theorem up9 (z:Site74) (h:2*z.cr+32≤(z.x15-2*z.x19)):F131 z:=by
 change 32+(2*z.cr+((-1)*z.x15+(2*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem uuD (z:Site74) (h:4*((z.x18-z.x19)/2)+32≤(z.x15-2*z.x19)):F132 z:=by
 change 32+((-1)*z.x15+(2*z.x18))≤0
 linear_combination (1:ℚ)*h
theorem ueE (z:Site74) (h:52+8*z.x11+16*z.x17+28*z.ix≤17*z.x1+7*z.x8+4*z.x12+16*z.x16):F133 z:=by
 change 52+(28*z.ix+((-17)*z.x1+(8*z.x11+((-4)*z.x12+((-16)*z.x16+(16*z.x17+((-7)*z.x8)))))))≤0
 linear_combination (1:ℚ)*h
theorem uiy (z:Site74) (h:52+8*z.x11+16*z.x17≤17*z.x1+7*z.x8+4*z.x12+16*z.x16):F134 z:=by
 change 52+((-17)*z.x1+(8*z.x11+((-4)*z.x12+((-16)*z.x16+(16*z.x17+((-7)*z.x8))))))≤0
 linear_combination (1:ℚ)*h
theorem uApO (z:Site74) (h:z.JB+64≤4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):F135 z:=by
 change 64+(z.JB+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem umC (z:Site74) (h:2*z.cr+64≤(z.x15-2*z.x19)):F136 z:=by
 change 64+(2*z.cr+((-1)*z.x15+(2*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem uon (z:Site74) (h:4*((z.x18-z.x19)/2)+64≤(z.x15-2*z.x19)):F137 z:=by
 change 64+((-1)*z.x15+(2*z.x18))≤0
 linear_combination (1:ℚ)*h
theorem uk5 (z:Site74) (h:70+16*z.x11+9*z.x17+3*z.x18+25*z.ix≤22*z.x1+3*z.x8+15*z.x12+13*z.x13+6*z.x16):F138 z:=by
 change 70+(25*z.ix+((-22)*z.x1+(16*z.x11+((-15)*z.x12+((-13)*z.x13+((-6)*z.x16+(9*z.x17+(3*z.x18+((-3)*z.x8)))))))))≤0
 linear_combination (1:ℚ)*h
theorem uoP (z:Site74) (h:70+16*z.x11+9*z.x17+3*z.x18≤22*z.x1+3*z.x8+15*z.x12+13*z.x13+6*z.x16):F139 z:=by
 change 70+((-22)*z.x1+(16*z.x11+((-15)*z.x12+((-13)*z.x13+((-6)*z.x16+(9*z.x17+(3*z.x18+((-3)*z.x8))))))))≤0
 linear_combination (1:ℚ)*h
theorem uiz (z:Site74) (h:108+2*z.x8+8*z.x10+14*z.x11+4*z.x14+7*z.x17+7*z.x18≤39*z.x1+14*z.x13):F140 z:=by
 change 108+((-39)*z.x1+(8*z.x10+(14*z.x11+((-14)*z.x13+(4*z.x14+(7*z.x17+(7*z.x18+(2*z.x8))))))))≤0
 linear_combination (1:ℚ)*h
theorem uBUB (z:Site74) (h:z.JB+2*64≤8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):F141 z:=by
 change 128+(z.JB+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uApP (z:Site74) (h:128≤z.cash):F142 z:=by
 change 128+((-1)*z.cash)≤0
 linear_combination (1:ℚ)*h
theorem ume (z:Site74) (h:2*z.cr+128≤(z.x15-2*z.x19)):F143 z:=by
 change 128+(2*z.cr+((-1)*z.x15+(2*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem uph (z:Site74) (h:4*((z.x18-z.x19)/2)+128≤(z.x15-2*z.x19)):F144 z:=by
 change 128+((-1)*z.x15+(2*z.x18))≤0
 linear_combination (1:ℚ)*h
theorem urw (z:Site74) (h:2*z.mix+160≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F146 z:=by
 rw[max_eq_right e] at h
 change 160+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uARm (z:Site74) (h:2*z.mix+160≤36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F147 z:=by
 change 160+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem urx (z:Site74) (h:2*z.mix+160≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F148 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 160+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem upJ (z:Site74) (h:4*z.xr+192≤3*(z.x15-2*z.x19)):F149 z:=by
 change 192+((-3)*z.x15+(6*z.x19+(4*z.xr)))≤0
 linear_combination (1:ℚ)*h
theorem uApQ (z:Site74) (h:256≤z.cash):F150 z:=by
 change 256+((-1)*z.cash)≤0
 linear_combination (1:ℚ)*h
theorem umS (z:Site74) (h:2*z.cr+256≤(z.x15-2*z.x19)):F151 z:=by
 change 256+(2*z.cr+((-1)*z.x15+(2*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem uoQ (z:Site74) (h:4*((z.x18-z.x19)/2)+256≤(z.x15-2*z.x19)):F152 z:=by
 change 256+((-1)*z.x15+(2*z.x18))≤0
 linear_combination (1:ℚ)*h
theorem u3q (z:Site74) (h:2*z.mix+320≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F155 z:=by
 rw[max_eq_right e] at h
 change 320+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uARn (z:Site74) (h:2*z.mix+320≤36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F156 z:=by
 change 320+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem u6H (z:Site74) (h:2*z.mix+320≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F157 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 320+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uARo (z:Site74) (h:4*z.sr+1536≤24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F158 z:=by
 change 384+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))≤0
 linear_combination (1/4:ℚ)*h
theorem usm (z:Site74) (h:4*z.xr+384≤3*(z.x15-2*z.x19)):F159 z:=by
 change 384+((-3)*z.x15+(6*z.x19+(4*z.xr)))≤0
 linear_combination (1:ℚ)*h
theorem um2 (z:Site74) (h:2*z.cr+512≤(z.x15-2*z.x19)):F160 z:=by
 change 512+(2*z.cr+((-1)*z.x15+(2*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem upi (z:Site74) (h:4*((z.x18-z.x19)/2)+512≤(z.x15-2*z.x19)):F161 z:=by
 change 512+((-1)*z.x15+(2*z.x18))≤0
 linear_combination (1:ℚ)*h
theorem uxe (z:Site74) (h:2*z.mix+640≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F165 z:=by
 rw[max_eq_right e] at h
 change 640+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uARp (z:Site74) (h:2*z.mix+640≤36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F166 z:=by
 change 640+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uxf (z:Site74) (h:2*z.mix+640≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F167 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 640+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem ujJ (z:Site74) (h:4*z.sr+672≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F168 z:=by
 rw[max_eq_right e] at h
 change 672+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem ujK (z:Site74) (h:4*z.sr+672≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F169 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 672+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uARq (z:Site74) (h:4*z.sr+3072≤24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F170 z:=by
 change 768+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))≤0
 linear_combination (1/4:ℚ)*h
theorem um3 (z:Site74) (h:2*z.cr+1024≤(z.x15-2*z.x19)):F174 z:=by
 change 1024+(2*z.cr+((-1)*z.x15+(2*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem un3 (z:Site74) (h:4*((z.x18-z.x19)/2)+1024≤(z.x15-2*z.x19)):F175 z:=by
 change 1024+((-1)*z.x15+(2*z.x18))≤0
 linear_combination (1:ℚ)*h
theorem u1g (z:Site74) (h:2*z.mix+1280≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F177 z:=by
 rw[max_eq_right e] at h
 change 1280+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uARr (z:Site74) (h:2*z.mix+1280≤36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F178 z:=by
 change 1280+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uz5 (z:Site74) (h:2*z.mix+1280≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F179 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 1280+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uim (z:Site74) (h:4*z.sr+1344≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F181 z:=by
 rw[max_eq_right e] at h
 change 1344+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uin (z:Site74) (h:4*z.sr+1344≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F182 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 1344+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uARs (z:Site74) (h:4*z.sr+6144≤24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F185 z:=by
 change 1536+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))≤0
 linear_combination (1/4:ℚ)*h
theorem um4 (z:Site74) (h:2*z.cr+2048≤(z.x15-2*z.x19)):F189 z:=by
 change 2048+(2*z.cr+((-1)*z.x15+(2*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem unM (z:Site74) (h:4*((z.x18-z.x19)/2)+2048≤(z.x15-2*z.x19)):F190 z:=by
 change 2048+((-1)*z.x15+(2*z.x18))≤0
 linear_combination (1:ℚ)*h
theorem uARt (z:Site74) (h:2*z.mix+2560≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F194 z:=by
 rw[max_eq_right e] at h
 change 2560+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uARu (z:Site74) (h:2*z.mix+2560≤36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F195 z:=by
 change 2560+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uARv (z:Site74) (h:2*z.mix+2560≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F196 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2560+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem ui2 (z:Site74) (h:4*z.sr+2688≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F198 z:=by
 rw[max_eq_right e] at h
 change 2688+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem ui3 (z:Site74) (h:4*z.sr+2688≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F199 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2688+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uARw (z:Site74) (h:4*z.sr+12288≤24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F200 z:=by
 change 3072+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))≤0
 linear_combination (1/4:ℚ)*h
theorem um5 (z:Site74) (h:2*z.cr+4096≤(z.x15-2*z.x19)):F204 z:=by
 change 4096+(2*z.cr+((-1)*z.x15+(2*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem unN (z:Site74) (h:4*((z.x18-z.x19)/2)+4096≤(z.x15-2*z.x19)):F205 z:=by
 change 4096+((-1)*z.x15+(2*z.x18))≤0
 linear_combination (1:ℚ)*h
theorem uAZi (z:Site74) (h:2*z.mix+5120≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F207 z:=by
 rw[max_eq_right e] at h
 change 5120+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uARx (z:Site74) (h:2*z.mix+5120≤36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F208 z:=by
 change 5120+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uAZj (z:Site74) (h:2*z.mix+5120≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F209 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5120+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem ui4 (z:Site74) (h:4*z.sr+5376≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F212 z:=by
 rw[max_eq_right e] at h
 change 5376+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem ui5 (z:Site74) (h:4*z.sr+5376≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F213 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5376+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uARy (z:Site74) (h:4*z.sr+24576≤24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F215 z:=by
 change 6144+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))≤0
 linear_combination (1/4:ℚ)*h
theorem uAZk (z:Site74) (h:2*z.mix+10240≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F226 z:=by
 rw[max_eq_right e] at h
 change 10240+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uARz (z:Site74) (h:2*z.mix+10240≤36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F227 z:=by
 change 10240+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uAR0 (z:Site74) (h:2*z.mix+10240≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F228 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 10240+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem ujL (z:Site74) (h:4*z.sr+10752≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F230 z:=by
 rw[max_eq_right e] at h
 change 10752+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem ujM (z:Site74) (h:4*z.sr+10752≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F231 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 10752+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uAR1 (z:Site74) (h:4*z.sr+49152≤24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F234 z:=by
 change 12288+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))≤0
 linear_combination (1/4:ℚ)*h
theorem ugb (z:Site74) (h:15000<z.x4):F238 z:=by
 change 15000+((-1)*z.x4)<0
 linear_combination (1:ℚ)*h
theorem ugS (z:Site74) (h:20272<z.x4+z.x5):F242 z:=by
 change 20272+((-1)*z.x4+((-1)*z.x5))<0
 linear_combination (1:ℚ)*h
theorem uf9 (z:Site74) (h:23813<z.x6):F243 z:=by
 change 23813+((-1)*z.x6)<0
 linear_combination (1:ℚ)*h
theorem uAZl (z:Site74) (h:2*z.mix+20480≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F244 z:=by
 rw[max_eq_right e] at h
 change 20480+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uAR2 (z:Site74) (h:2*z.mix+20480≤36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F245 z:=by
 change 20480+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uAZm (z:Site74) (h:2*z.mix+20480≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F246 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 20480+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem ujN (z:Site74) (h:4*z.sr+21504≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F247 z:=by
 rw[max_eq_right e] at h
 change 21504+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem ujO (z:Site74) (h:4*z.sr+21504≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F248 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 21504+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem ugA (z:Site74) (h:24100<z.x4+z.x5+z.x6):F249 z:=by
 change 24100+((-1)*z.x4+((-1)*z.x5+((-1)*z.x6)))<0
 linear_combination (1:ℚ)*h
theorem uAR3 (z:Site74) (h:4*z.sr+98304≤24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):F250 z:=by
 change 24576+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))≤0
 linear_combination (1/4:ℚ)*h
theorem ugJ (z:Site74) (h:3*z.x27+32500≤2*z.x1+4*(z.x4+z.x5)):F252 z:=by
 change 32500+((-2)*z.x1+(3*z.x27+((-4)*z.x4+((-4)*z.x5))))≤0
 linear_combination (1:ℚ)*h
theorem ujP (z:Site74) (h:4*z.sr+43008≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F256 z:=by
 rw[max_eq_right e] at h
 change 43008+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem ujQ (z:Site74) (h:4*z.sr+43008≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F257 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 43008+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem ujR (z:Site74) (h:4*z.sr+86016≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F258 z:=by
 rw[max_eq_right e] at h
 change 86016+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem ujS (z:Site74) (h:4*z.sr+86016≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F259 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 86016+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem ugK (z:Site74) (h:108829+z.x27<z.x1+(z.x4+z.x5)):F260 z:=by
 change 108829+((-1)*z.x1+(z.x27+((-1)*z.x4+((-1)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem ugB (z:Site74) (h:150000<2*z.x14+3*(z.x15-2*z.x19)+2*z.x4+2*z.x5):F261 z:=by
 change 150000+((-2)*z.x14+((-3)*z.x15+(6*z.x19+((-2)*z.x4+((-2)*z.x5)))))<0
 linear_combination (1:ℚ)*h
theorem ugC (z:Site74) (h:348200<z.x1+3*(z.x4+z.x5)):F262 z:=by
 change 348200+((-1)*z.x1+((-3)*z.x4+((-3)*z.x5)))<0
 linear_combination (1:ℚ)*h
theorem uAZn (z:Site74) (h:4*z.x6-2*z.x5-3*z.x4≤z.x10+z.x14-(524288+(z.x18-z.x19)/2)):F263 z:=by
 change 1048576+((-2)*z.x10+((-2)*z.x14+(z.x18+((-1)*z.x19+((-6)*z.x4+((-4)*z.x5+(8*z.x6)))))))≤0
 linear_combination (2:ℚ)*h
theorem u1h (z:Site74) (h:524288+(z.x18-z.x19)/2+2*(z.x15-2*z.x19)≤z.x10/2+(z.x17+z.x15-z.x19)+z.x14+2*z.x6+2*(z.x4+z.x5)):F264 z:=by
 change 1048576+((-1)*z.x10+((-2)*z.x14+(2*z.x15+((-2)*z.x17+(z.x18+((-7)*z.x19+((-4)*z.x4+((-4)*z.x5+((-4)*z.x6)))))))))≤0
 linear_combination (2:ℚ)*h
theorem ugL (z:Site74) (h:1048577+z.x27<4*z.x1+5*(z.x4+z.x5)):F265 z:=by
 change 1048577+((-4)*z.x1+(z.x27+((-5)*z.x4+((-5)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem ugD (z:Site74) (h:1640000<150*z.db+230*z.dt+90*z.x4+183*z.ix):F266 z:=by
 change 1640000+((-150)*z.db+((-230)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem ugE (z:Site74) (h:4380000+8*z.x6<4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)):F267 z:=by
 change 2190000+((-6)*z.x1+((-4)*z.x14+((-3)*z.x15+(6*z.x19+(2*z.x27+((-10)*z.x4+((-10)*z.x5+(4*z.x6+((-2)*z.x8)))))))))<0
 linear_combination (1/2:ℚ)*h
theorem umf (z:Site74) (h:3145727+6*z.x6<8*(z.x1+z.x4+z.x5)+6*(z.x8-z.x27)+6*(z.x4+z.x5)+6*z.x14+8*(z.x15-2*z.x19)):F268 z:=by
 change 3145727+((-8)*z.x1+((-6)*z.x14+((-8)*z.x15+(16*z.x19+(6*z.x27+((-14)*z.x4+((-14)*z.x5+(6*z.x6+((-6)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem ugj (z:Site74) (h:4194303+8*z.x6<4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)):F269 z:=by
 change 4194303+((-12)*z.x1+((-8)*z.x14+((-6)*z.x15+(12*z.x19+(4*z.x27+((-20)*z.x4+((-20)*z.x5+(8*z.x6+((-4)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem ulD (z:Site74) (h:4*z.x6+z.x23≤2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):F270 z:=by
 change 5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+(2*z.x23+((-20)*z.x4+((-20)*z.x5+(8*z.x6))))))))))≤0
 linear_combination (2:ℚ)*h
theorem atom4822 (z:Site74) (h:6*z.x6+z.x23≤2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):F4822 z:=by
 change (5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+(2*z.x23+((-20)*z.x4+((-20)*z.x5+12*z.x6))))))))))≤0
 linarith only [h]
theorem ulDWide (z:Site74) (hx:0≤z.x6) (h:6*z.x6+z.x23≤2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):F270 z:=by
 exact ulD z (by linarith only [hx,h])
theorem uhR (z:Site74) (h:4*z.x6+z.x6≤2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):F271 z:=by
 change 5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+((-20)*z.x4+((-20)*z.x5+(10*z.x6)))))))))≤0
 linear_combination (2:ℚ)*h
theorem atom4824 (z:Site74) (h:6*z.x6+(z.x6+z.x23-(z.x15-2*z.x19))≤2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):F4824 z:=by
 change (5242880+((-4)*z.x10+((-2)*z.x14+((-10)*z.x15+((-8)*z.x17+(z.x18+(11*z.x19+(2*z.x23+((-20)*z.x4+((-20)*z.x5+14*z.x6))))))))))≤0
 linarith only [h]
theorem atom4823 (z:Site74) (h:6*z.x6+z.x6≤2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):F4823 z:=by
 change (5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+((-20)*z.x4+((-20)*z.x5+14*z.x6)))))))))≤0
 linarith only [h]
theorem uhRWide (z:Site74) (hx:0≤z.x6) (h:6*z.x6+z.x6≤2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):F271 z:=by
 exact uhR z (by linarith only [hx,h])
theorem uAZo (z:Site74) (h: 40*524288-40*z.x14+28*((524288+(z.x18-z.x19)/2)-524288)-12*z.x10-50*(z.x17+z.x15-z.x19)+  15*(z.x15-2*z.x19)-72*(z.x4+z.x5)+120*z.x6≤0):F272 z:=by
 change 20971520+((-12)*z.x10+((-40)*z.x14+((-35)*z.x15+((-50)*z.x17+(14*z.x18+(6*z.x19+((-72)*z.x4+((-72)*z.x5+(120*z.x6)))))))))≤0
 linear_combination (1:ℚ)*h
theorem uApR (z:Site74) (h: 44*(524288-z.x14)+16*z.x18-22*z.x19 ≤  12*z.x10+60*z.x17+27*z.x15+4*(-13*z.x6+28*z.x5+30*z.x4)):F273 z:=by
 change 23068672+((-12)*z.x10+((-44)*z.x14+((-27)*z.x15+((-60)*z.x17+(16*z.x18+((-22)*z.x19+((-120)*z.x4+((-112)*z.x5+(52*z.x6)))))))))≤0
 linear_combination (1:ℚ)*h
theorem u3r (z:Site74) (h: 80*524288-80*z.x14+60*((524288+(z.x18-z.x19)/2)-524288)-40*z.x10-60*(z.x17+z.x15-z.x19)+  15*(z.x15-2*z.x19)-200*(z.x4+z.x5)+176*z.x6+16*z.x5≤0):F274 z:=by
 change 41943040+((-40)*z.x10+((-80)*z.x14+((-45)*z.x15+((-60)*z.x17+(30*z.x18+((-200)*z.x4+((-184)*z.x5+(176*z.x6))))))))≤0
 linear_combination (1:ℚ)*h
theorem ury (z:Site74) (h: 4*(111*524288-57*z.x14+66*((524288+(z.x18-z.x19)/2)-524288)-52*z.x10-95*(z.x17+z.x15-z.x19)-  260*(z.x4+z.x5)+260*z.x6)+127*(z.x15-2*z.x19)≤0):F275 z:=by
 change 232783872+((-208)*z.x10+((-228)*z.x14+((-253)*z.x15+((-380)*z.x17+(132*z.x18+((-6)*z.x19+((-1040)*z.x4+((-1040)*z.x5+(1040*z.x6)))))))))≤0
 linear_combination (1:ℚ)*h
theorem ugM (z:Site74) (h:0< -1698485929350144+3601720800*z.x1-80038240*z.back+8753350682*z.x4+34526071400*z.x5+12915231162*z.x6-7225152160*z.db-6883288640*z.dt-3521682560*z.du+8003824000*z.ix-10525441118*z.j):F279 z:=by
 change 849242964675072+(40019120*z.back+(3612576080*z.db+(3441644320*z.dt+(1760841280*z.du+((-4001912000)*z.ix+(5262720559*z.j+((-1800860400)*z.x1+((-4376675341)*z.x4+((-17263035700)*z.x5+((-6457615581)*z.x6))))))))))<0
 linear_combination (1/2:ℚ)*h
theorem uApS (z:Site74) (h:z.JB+z.cash≤4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):F281 z:=by
 change z.JB+(z.cash+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uApT (z:Site74) (h:z.JB+2*z.cash≤8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):F282 z:=by
 change z.JB+(2*z.cash+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem unh (z:Site74) (h:0≤z.back):F284 z:=by
 change (-1)*z.back≤0
 linear_combination (1:ℚ)*h
theorem uft (z:Site74) (h:0≤z.boost):F285 z:=by
 change (-1)*z.boost≤0
 linear_combination (1:ℚ)*h
theorem u3s (z:Site74) (h:z.boost≤50*z.dt):F286 z:=by
 change z.boost+((-50)*z.dt)≤0
 linear_combination (1:ℚ)*h
theorem uBUC (z:Site74) (h:4*((z.x18-z.x19)/2)+z.cash≤(z.x15-2*z.x19)):F287 z:=by
 change z.cash+((-1)*z.x15+(2*z.x18))≤0
 linear_combination (1:ℚ)*h
theorem uAZp (z:Site74) (h:2*z.mix+5*z.cash≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F288 z:=by
 rw[max_eq_right e] at h
 change 5*z.cash+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uBUD (z:Site74) (h:2*z.mix+5*z.cash≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F289 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5*z.cash+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uAZq (z:Site74) (h:4*z.sr+21*z.cash≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F290 z:=by
 rw[max_eq_right e] at h
 change 21*z.cash+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))≤0
 linear_combination (1:ℚ)*h
theorem uApU (z:Site74) (h:4*z.sr+21*z.cash≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F291 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 21*z.cash+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))≤0
 linear_combination (1:ℚ)*h
theorem uej (z:Site74) (h:4*z.cr≤4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):F293 z:=by
 change 4*z.cr+((-1)*z.x15+((-2)*z.x18+(4*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem udW (z:Site74) (h:0≤z.db):F294 z:=by
 change (-1)*z.db≤0
 linear_combination (1:ℚ)*h
theorem uiY (z:Site74) (h:z.du≤z.db):F295 z:=by
 change (-1)*z.db+(z.du)≤0
 linear_combination (1:ℚ)*h
theorem uid (z:Site74) (h:z.g≤z.db):F296 z:=by
 change (-1)*z.db+(z.g)≤0
 linear_combination (1:ℚ)*h
theorem ujr (z:Site74) (h:z.x8-z.x27-(2*z.dt+z.du)≤z.x20):F297 z:=by
 change (-2)*z.dt+((-1)*z.du+((-1)*z.x20+((-1)*z.x27+(z.x8))))≤0
 linear_combination (1:ℚ)*h
theorem uf5 (z:Site74) (h:0≤z.dt):F298 z:=by
 change (-1)*z.dt≤0
 linear_combination (1:ℚ)*h
theorem ulq (z:Site74) (h:z.j≤z.dt):F299 z:=by
 change (-1)*z.dt+(z.j)≤0
 linear_combination (1:ℚ)*h
theorem ui6 (z:Site74) (h:z.dt=0):F300 z:=by
 change z.dt≤0
 linear_combination (1:ℚ)*h
theorem ugu (z:Site74) (h:z.x27+4*z.dt≤z.x8):F301 z:=by
 change 4*z.dt+(z.x27+((-1)*z.x8))≤0
 linear_combination (1:ℚ)*h
theorem udy (z:Site74) (h:0≤z.du):F302 z:=by
 change (-1)*z.du≤0
 linear_combination (1:ℚ)*h
theorem uiE (z:Site74) (h:0≤z.g):F303 z:=by
 change (-1)*z.g≤0
 linear_combination (1:ℚ)*h
theorem ujs (z:Site74) (h:0≤ z.ix):F304 z:=by
 change (-1)*z.ix≤0
 linear_combination (1:ℚ)*h
theorem ufd (z:Site74) (h:z.x8+4*z.ix+z.sl≤z.x1):F305 z:=by
 change 4*z.ix+(z.sl+((-1)*z.x1+(z.x8)))≤0
 linear_combination (1:ℚ)*h
theorem ug3 (z:Site74) (h:0≤z.j):F306 z:=by
 change (-1)*z.j≤0
 linear_combination (1:ℚ)*h
theorem ueb (z:Site74) (h:z.joint≤(z.x15-2*z.x19)):F307 z:=by
 change z.joint+((-1)*z.x15+(2*z.x19))≤0
 linear_combination (1:ℚ)*h
theorem umJ (z:Site74) (h:0≤z.l):F311 z:=by
 change (-1)*z.l≤0
 linear_combination (1:ℚ)*h
theorem uge (z:Site74) (h:z.l≤z.x4):F312 z:=by
 change z.l+((-1)*z.x4)≤0
 linear_combination (1:ℚ)*h
theorem ufe (z:Site74) (h:0≤z.sl):F313 z:=by
 change (-1)*z.sl≤0
 linear_combination (1:ℚ)*h
theorem ukz (z:Site74) (h:4*z.sr≤24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+8*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F314 z:=by
 rw[max_eq_right e] at h
 change z.sr+((-4)*z.x10+(8*z.x14+(2*z.x15+(8*z.x17+((-20)*z.x18+(24*z.x19))))))≤0
 linear_combination (1/4:ℚ)*h
theorem urz (z:Site74) (h:4*z.sr≤24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+8*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F315 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19)))≤0
 linear_combination (1/4:ℚ)*h
theorem uer (z:Site74) (h:2*z.sr≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F316 z:=by
 rw[max_eq_right e] at h
 change 2*z.sr+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19))))))≤0
 linear_combination (1:ℚ)*h
theorem um6 (z:Site74) (h:2*z.sr≤36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):F317 z:=by
 change 2*z.sr+((-5)*z.x15+((-8)*z.x18+(18*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem ues (z:Site74) (h:2*z.sr≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F318 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2*z.sr+((-5)*z.x15+((-4)*z.x18+(14*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem uBUE (z:Site74) (h:4*z.trial≤3*(4*((z.x18-z.x19)/2)+(z.x15-2*z.x19))):F319 z:=by
 change 4*z.trial+((-3)*z.x15+((-6)*z.x18+(12*z.x19)))≤0
 linear_combination (1:ℚ)*h
theorem udX (z:Site74) (h:z.x8≤z.x1):F320 z:=by
 change (-1)*z.x1+(z.x8)≤0
 linear_combination (1:ℚ)*h
theorem ubz (z:Site74) (h:0≤(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):F322 z:=by
 change (-1)*z.x10+(2*z.x14+(2*z.x15+(2*z.x17+((-2)*z.x18))))≤0
 linear_combination (1/2:ℚ)*h
theorem u6I (z:Site74) (h:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F326 z:=by
 change z.x10+((-2)*z.x14+((-2)*z.x15+((-2)*z.x17+(2*z.x18))))<0
 linear_combination (1/2:ℚ)*h
theorem udY (z:Site74) (h:z.x11=2*z.x15+2*z.x16+z.x17-z.x18+2*z.x14):F327 z:=by
 change (-1)*z.x11+(2*z.x14+(2*z.x15+(2*z.x16+(z.x17+((-1)*z.x18)))))≤0
 linear_combination (-1:ℚ)*h
theorem uiN (z:Site74) (h:z.x11=2*z.x15+2*z.x16+z.x17-z.x18+2*z.x14):F330 z:=by
 change z.x11+((-2)*z.x14+((-2)*z.x15+((-2)*z.x16+((-1)*z.x17+(z.x18)))))≤0
 linear_combination (1:ℚ)*h
theorem ud3 (z:Site74) (h:0≤z.x12):F331 z:=by
 change (-1)*z.x12≤0
 linear_combination (1:ℚ)*h
theorem ujf (z:Site74) (h:z.x13=z.x15+2*z.x16):F332 z:=by
 change (-1)*z.x13+(z.x15+(2*z.x16))≤0
 linear_combination (-1:ℚ)*h
theorem uhS (z:Site74) (h:z.x13=z.x15+2*z.x16):F333 z:=by
 change z.x13+((-1)*z.x15+((-2)*z.x16))≤0
 linear_combination (1:ℚ)*h
theorem ueI (z:Site74) (h:4*z.xr≤8*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):F337 z:=by
 change (-1)*z.x15+((-4)*z.x18+(6*z.x19+(4*z.xr)))≤0
 linear_combination (1:ℚ)*h
theorem ueC (z:Site74) (h:z.x19≤z.x18):F341 z:=by
 change (-1)*z.x18+(z.x19)≤0
 linear_combination (1:ℚ)*h
theorem uuE (z:Site74) (h:z.x20=z.x8-z.x27):F345 z:=by
 change (-1)*z.x20+((-1)*z.x27+(z.x8))≤0
 linear_combination (-1:ℚ)*h
theorem ug5 (z:Site74) (h:z.x20=z.x8-z.x27):F346 z:=by
 change z.x20+(z.x27+((-1)*z.x8))≤0
 linear_combination (1:ℚ)*h
theorem uqA (z:Site74) (h:z.x27≤z.x8):F347 z:=by
 change z.x27+((-1)*z.x8)≤0
 linear_combination (1:ℚ)*h
theorem udh (z:Site74) (h:0≤z.x4):F348 z:=by
 change (-1)*z.x4≤0
 linear_combination (1:ℚ)*h
theorem ueh (z:Site74) (h:0≤z.x5):F349 z:=by
 change (-1)*z.x5≤0
 linear_combination (1:ℚ)*h
theorem udt (z:Site74) (h:0≤z.x6):F350 z:=by
 change (-1)*z.x6≤0
 linear_combination (1:ℚ)*h
theorem uhm (z:Site74) (h:z.dt=0∧0<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back∧(16500<z.x4+z.x5+z.x6∨237000000+90*z.back<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6)∨283000000<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6))) : F965 z:=by
 unfold ucl.unit76 at h
 rcases h with ⟨d,h,b|b|b⟩
 ·left;exact ⟨(by change ((-1384816512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),⟨(by change (16500+((-1)*z.x4+((-1)*z.x5+(-1)*z.x6)))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),(by change ((-43622189920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)])⟩⟩
 ·right;left;exact ⟨⟨(by change ((-34596712800)+(2009*z.back+(110000*z.x1+(142500*z.x4+(139500*z.x5+(-135475)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),(by change ((-1384816512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))])⟩,⟨(by change ((-174370259680)+(11709*z.back+(555120*z.x1+(620980*z.x4+(632908*z.x5+(-690400)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)]),(by change ((-43622189920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)])⟩⟩
 ·right;right;exact ⟨⟨(by change ((-1384816512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),(by change ((-1383684512)+(80*z.back+(4400*z.x1+(5700*z.x4+(5580*z.x5+(-5419)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))])⟩,⟨(by change ((-43622189920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)]),(by change ((-43586814920)+(2916*z.back+(138780*z.x1+(155245*z.x4+(158227*z.x5+(-172600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)])⟩⟩
theorem uml (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F966 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (_a69 z v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (_a82 z v2.1)))
  ·exact (Or.inl (_a70 z v2.2))
theorem uCGA (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F967 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),⟨(_a24 z v4.2.2),(_a31 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a32 z v5.2.1),(_a2 z v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uAez (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F968 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a35 z v2.2.2)⟩,⟨(_a71 z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a57 z v3.1),⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a58 z v4.1),(_a37 z v4.2.2)⟩,⟨(_a72 z v4.2.1),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v5.1),⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a59 z v6.1),(_a40 z v6.2.2)⟩,⟨(_a73 z v6.2.1),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uAFF (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F969 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),(_a0 z v3.1)⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),(_a0 z v3.1)⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),(_a0 z v3.1)⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),⟨(_a33 z v7.2),(_a0 z v3.1)⟩⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),⟨(_a33 z v7.2),(_a0 z v3.1)⟩⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),⟨(_a33 z v7.2),(_a0 z v3.1)⟩⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
theorem u0O (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F970 z:=by
 have h := band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (_a83 z v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a86 z v2))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (_a100 z v3))))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a122 z v3.2),(_a87 z v3.1)⟩)))
theorem uCGB (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F971 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uAvi (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F972 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a35 z v2.2.2),⟨(_a71 z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a37 z v4.2.2),⟨(_a72 z v4.2.1),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a40 z v6.2.2),⟨(_a73 z v6.2.1),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a43 z v7.2.2.2),⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(_a14 z v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),(_a28 z v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uAFG (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F973 z:=by
 have h := band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a5 z v1.2.1),(_a11 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a56 z v2.2.1),⟨(_a13 z v2.1),(_a1 z v2.2.2.2)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a60 z v3.2),(_a7 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a61 z v4.2.2),(_a62 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(_a42 z v5.2.2),(_a63 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a42 z v6.2.2),(_a2 z v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (_a26 z v6))))
theorem uwt (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F974 z:=by
 have h := band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (_a88 z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (_a74 z v2)))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr ⟨(_a98 z v3),(_a64 z v2.1)⟩)))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a101 z v3),(_a64 z v2.1)⟩)))
theorem u4R (z:Site74) (h:(z.x15-2*z.x19)<2048∨2048<(z.x15-2*z.x19)∨((z.x18-z.x19)/2)<0∨0<((z.x18-z.x19)/2)∨z.joint≤1800∨z.cr≤0) : F975 z:=by
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-2048)+(z.x15+((-2)*z.x19))<0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 2048+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change z.x18+((-1)*z.x19)<0;linear_combination (2:ℚ)*v3)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl (by change (-1)*z.x18+(z.x19)<0;linear_combination (2:ℚ)*v4))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl (by change (-1800)+(z.joint)≤0;linear_combination (1:ℚ)*v5))
     ·exact (Or.inr (Or.inl (_a1 z v5)))
theorem u4S (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F976 z:=by
 have h := band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (_a123 z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (_a124 z v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a10 z v3.1),⟨(_a4 z v3.1),(_a0 z v3.2)⟩⟩))
   ·exact (Or.inl (_a125 z v3))
theorem uATb (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F977 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a13 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),(_a46 z v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v4)))))
theorem uAvj (z:Site74):F978 z:=Or.inl (show F964 z from le_refl 0)
theorem utf (z:Site74) (h:z.dt=0∧0<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back∧(16500<z.x4+z.x5+z.x6∨237000000+90*z.back<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6)∨283000000<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6))) : F979 z:=by
 unfold ucl.unit76 at h
 rcases h with ⟨d,h,b|b|b⟩
 ·left;exact ⟨⟨(by change ((-1384816512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),(by change (16500+((-1)*z.x4+((-1)*z.x5+(-1)*z.x6)))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))])⟩,⟨(by change z.dt≤0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),(by change ((-43622189920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)])⟩⟩
 ·right;left;exact ⟨⟨(by change ((-34596712800)+(2009*z.back+(110000*z.x1+(142500*z.x4+(139500*z.x5+(-135475)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),(by change ((-1384816512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))])⟩,⟨(by change z.dt≤0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),⟨(by change ((-174370259680)+(11709*z.back+(555120*z.x1+(620980*z.x4+(632908*z.x5+(-690400)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)]),(by change ((-43622189920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)])⟩⟩⟩
 ·right;right;exact ⟨⟨(by change ((-1384816512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),(by change ((-1383684512)+(80*z.back+(4400*z.x1+(5700*z.x4+(5580*z.x5+(-5419)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))])⟩,⟨(by change z.dt≤0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),⟨(by change ((-43622189920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)]),(by change ((-43586814920)+(2916*z.back+(138780*z.x1+(155245*z.x4+(158227*z.x5+(-172600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)])⟩⟩⟩
theorem uwu (z:Site74) (h:2*(z.x17+z.x14)≤2*z.x16+z.x1-4∨4*(z.x17+z.x14)≤4*z.x16+2*(z.x9+z.x1-z.x13)-z.x12-7) : F980 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change 4+((-1)*z.x1+(2*z.x14+((-2)*z.x16+(2*z.x17))))≤0;linear_combination (1:ℚ)*v1))
 ·exact (Or.inr (by change 7+((-2)*z.x1+(z.x12+(2*z.x13+(4*z.x14+((-4)*z.x16+(4*z.x17+((-2)*z.x9)))))))≤0;linear_combination (1:ℚ)*v1))
theorem uwv (z:Site74) (h:z.x11+4≤z.x1+z.x13∨z.x11+2≤2*z.x12+2*z.x13) : F981 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change 4+((-1)*z.x1+(z.x11+((-1)*z.x13)))≤0;linear_combination (1:ℚ)*v1))
 ·exact (Or.inr (by change 2+(z.x11+((-2)*z.x12+((-2)*z.x13)))≤0;linear_combination (1:ℚ)*v1))
theorem uCGC (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F982 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (_a65 z v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a66 z v2.2))
  ·exact (Or.inr (Or.inr (_a67 z v2.1)))
theorem uCGD (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F983 z:=by
 have h := band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩)
 ·exact (Or.inl (_a2 z v1))
theorem uCGE (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F984 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(_a20 z v1.1),(_a0 z v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),⟨(_a24 z v4.2.2),(_a31 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a32 z v5.2.1),(_a2 z v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uCGF (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F985 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),⟨(_a33 z v7.2),(_a0 z v3.1)⟩⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),⟨(_a33 z v7.2),(_a0 z v3.1)⟩⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),⟨(_a33 z v7.2),(_a0 z v3.1)⟩⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
theorem u4T (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F986 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a65 z v1.1),(_a75 z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(_a66 z v2.2),(_a76 z v2.1)⟩)
  ·exact (Or.inr (Or.inr (_a67 z v2.1)))
theorem uAAn (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)∧(2*(z.x17-z.x19))≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))∧(z.x15-2*z.x19+4*z.x16)≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))∧(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))≤(z.x15-2*z.x19+4*z.x16)) : F987 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a126 z v1.1),⟨(_a77 z v1.2),(_a89 z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a78 z v2.1),(_a90 z v2.2)⟩))
  ·exact (Or.inr (Or.inr ⟨(_a127 z v2.2),(_a102 z v2.1)⟩))
theorem uAvk (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F988 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uAvl (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F989 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a35 z v2.2.2)⟩,⟨(_a71 z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a37 z v4.2.2),⟨(_a72 z v4.2.1),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v5.1),⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a40 z v6.2.2),⟨(_a73 z v6.2.1),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCGG (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F990 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),(_a0 z v3.1)⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),(_a0 z v3.1)⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),(_a0 z v3.1)⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),(_a0 z v3.1)⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),(_a0 z v3.1)⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),(_a0 z v3.1)⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
theorem uyj (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F991 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (_a75 z v1.2))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a76 z v2.1))
  ·exact (Or.inr (Or.inr (_a67 z v2.1)))
theorem uAe0 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F992 z:=by
 have h := band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a5 z v1.2.1),⟨(_a11 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a56 z v2.2.1),⟨(_a13 z v2.1),(_a1 z v2.2.2.2)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a60 z v3.2),(_a7 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a61 z v4.2.2),(_a62 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(_a42 z v5.2.2),(_a63 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a42 z v6.2.2),(_a2 z v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (_a26 z v6))))
theorem uCGH (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F993 z:=by
 have h := band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (_a107 z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a74 z v2))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a91 z v2.1),(_a108 z v3)⟩))
   ·exact (Or.inr (Or.inr (Or.inl (_a91 z v2.1))))
theorem uww (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)∧(2*(z.x17-z.x19))≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))∧(z.x15-2*z.x19+4*z.x16)≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))∧(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))≤(z.x15-2*z.x19+4*z.x16)) : F994 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a77 z v1.2),(_a89 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(_a78 z v2.1),(_a90 z v2.2)⟩)
  ·exact (Or.inr (Or.inr (_a102 z v2.1)))
theorem uAvm (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F995 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a65 z v1.1),(_a75 z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(_a66 z v2.2),(_a76 z v2.1)⟩)
  ·exact (Or.inr (Or.inr (_a67 z v2.1)))
theorem uCGI (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F996 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a13 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),(_a46 z v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v4)))))
theorem uATc (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)∧(2*(z.x17-z.x19))≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))∧(z.x15-2*z.x19+4*z.x16)≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))∧(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))≤(z.x15-2*z.x19+4*z.x16)) : F997 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (_a77 z v1.2))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a78 z v2.1))
  ·exact (Or.inr (Or.inr (_a102 z v2.1)))
theorem uAvn (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F998 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a5 z v1.2.1),⟨(_a13 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a47 z v2.2.1),⟨(_a4 z v2.1),(_a1 z v2.2.2.2)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),(_a46 z v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v4)))))
theorem uCGJ (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F999 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a32 z v5.2.1),(_a2 z v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uAep (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1000 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
theorem uqG (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F1001 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (_a69 z v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (_a82 z v2.1)))
  ·exact (Or.inl (_a70 z v2.2))
theorem uCEf (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1002 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a32 z v5.2.1),⟨(_a92 z v5.2.2.2),(_a2 z v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uCEg (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1003 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a21 z v2.1),(_a8 z v2.1)⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (_a57 z v3.1))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a58 z v4.1))))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a9 z v5.1)))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a59 z v6.1)))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a10 z v7.1))))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl (_a6 z v9))))
         ·exact (Or.inr (Or.inl (_a28 z v9)))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCEh (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1004 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a35 z v2.2.2),⟨(_a71 z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a37 z v4.2.2),⟨(_a72 z v4.2.1),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a40 z v6.2.2),⟨(_a73 z v6.2.1),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(_a14 z v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),(_a28 z v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uyi (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1005 z:=by
 have h := band.upper16x74 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change 34368+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·exact (Or.inr (Or.inr (_a53 z v1.1)))
  ·exact (Or.inr (Or.inl ⟨(_a53 z v1.1),(_a93 z v2)⟩))
theorem u18 (z:Site74) (h:z.dt=0∧0<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back∧(16500<z.x4+z.x5+z.x6∨237000000+90*z.back<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6)∨283000000<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6))) : F1006 z:=by
 unfold ucl.unit76 at h
 rcases h with ⟨d,h,b|b|b⟩
 ·left;exact ⟨(by change ((-1384816512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),(by change ((-43622189920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)])⟩
 ·right;left;exact ⟨(by change ((-1384816512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),(by change ((-43622189920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)])⟩
 ·right;right;exact ⟨(by change ((-1384816512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+(-5387)*z.x6)))))<0;linarith only [d,h,b,le_max_left (0:ℚ) (max (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6))]),(by change ((-43622189920)+(2916*z.back+(138780*z.x1+(156245*z.x4+(159227*z.x5+(-171600)*z.x6)))))<0;linarith only [d,h,b,le_trans (le_max_left (-2773391360+10240*z.x1+3328*z.back-183040*z.x4-129184*z.x5-26050*z.x6) (-3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6)) (le_max_right (0:ℚ) _)])⟩
theorem uCEi (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1007 z:=by
 have h := band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a5 z v1.2.1),(_a11 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a56 z v2.2.1),(_a13 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a60 z v3.2),(_a7 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a61 z v4.2.2),(_a62 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(_a42 z v5.2.2),(_a63 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a42 z v6.2.2),(_a2 z v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (_a26 z v6))))
theorem uAvQ (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)∧(2*(z.x17-z.x19))≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))∧(z.x15-2*z.x19+4*z.x16)≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))∧(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))≤(z.x15-2*z.x19+4*z.x16)) : F1008 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (_a77 z v1.2))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a78 z v2.1))
  ·exact (Or.inr (Or.inr (_a99 z v2.1)))
theorem uCEj (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1009 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a13 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),⟨(_a79 z v4.2.2),(_a46 z v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v4)))))
theorem uws (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F1010 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a75 z v1.2),(_a69 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a76 z v2.1),(_a82 z v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(_a70 z v2.2),(_a67 z v2.1)⟩))
theorem usA (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)∧(2*(z.x17-z.x19))≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))∧(z.x15-2*z.x19+4*z.x16)≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))∧(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))≤(z.x15-2*z.x19+4*z.x16)) : F1011 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a77 z v1.2),(_a89 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(_a78 z v2.1),(_a90 z v2.2)⟩)
  ·exact (Or.inr (Or.inr (_a99 z v2.1)))
theorem uCEk (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1012 z:=by
 have h := band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(_a5 z v1.2.1),(_a4 z v1.1)⟩)
 ·exact (Or.inl (_a2 z v1))
theorem u2A (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F1013 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a65 z v1.1),⟨(_a75 z v1.2),(_a69 z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a66 z v2.2),⟨(_a76 z v2.1),(_a82 z v2.1)⟩⟩))
  ·exact (Or.inr (Or.inr ⟨(_a70 z v2.2),⟨(_a67 z v2.1),(_a94 z v2.1)⟩⟩))
theorem uATZ (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F1014 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a65 z v1.1),(_a75 z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(_a66 z v2.2),(_a76 z v2.1)⟩)
  ·exact (Or.inr (Or.inr ⟨(_a67 z v2.1),(_a94 z v2.1)⟩))
theorem uCEl (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1015 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),⟨(_a24 z v4.2.2),(_a31 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a32 z v5.2.1),⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uCEm (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1016 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a50 z v2.2.1)⟩,⟨(_a35 z v2.2.2),⟨(_a71 z v2.2.1),(_a8 z v2.1)⟩⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨⟨(_a57 z v3.1),(_a51 z v3.2.1)⟩,⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a58 z v4.1),(_a54 z v4.2.1)⟩,⟨(_a37 z v4.2.2),⟨(_a72 z v4.2.1),(_a38 z v4.1)⟩⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(_a55 z v5.2.1)⟩,⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a59 z v6.1),(_a40 z v6.2.2)⟩,⟨(_a73 z v6.2.1),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a43 z v7.2.2.2),⟨(_a10 z v7.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCEn (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1017 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),(_a0 z v3.1)⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),(_a0 z v3.1)⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),(_a0 z v3.1)⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),(_a0 z v3.1)⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),(_a0 z v3.1)⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),(_a0 z v3.1)⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),(_a0 z v3.1)⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),(_a0 z v3.1)⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),(_a0 z v3.1)⟩)))))
theorem uCEo (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1018 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uCEp (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1019 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a50 z v2.2.1),(_a35 z v2.2.2)⟩,⟨(_a71 z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a51 z v3.2.1),⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a37 z v4.2.2),⟨(_a72 z v4.2.1),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a84 z v6.2.1),(_a40 z v6.2.2)⟩,⟨(_a73 z v6.2.1),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a43 z v7.2.2.2),⟨(_a85 z v7.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(_a14 z v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),(_a28 z v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCEq (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1020 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v2.2.1),⟨(_a11 z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a45 z v5.2.2.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uAvR (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1021 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),⟨(_a24 z v4.2.2),(_a31 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a32 z v5.2.1),(_a2 z v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uCEr (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1022 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a50 z v2.2.1)⟩,⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨⟨(_a57 z v3.1),(_a51 z v3.2.1)⟩,⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a58 z v4.1),(_a54 z v4.2.1)⟩,⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(_a55 z v5.2.1)⟩,⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a59 z v6.1),(_a84 z v6.2.1)⟩,⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a85 z v7.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCEs (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1023 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),⟨(_a24 z v4.2.2),(_a31 z v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a32 z v5.2.1),⟨(_a92 z v5.2.2.2),(_a2 z v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uCEt (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1024 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a50 z v2.2.1)⟩,⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨⟨(_a57 z v3.1),(_a51 z v3.2.1)⟩,⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a58 z v4.1),(_a54 z v4.2.1)⟩,⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(_a55 z v5.2.1)⟩,⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a59 z v6.1),(_a84 z v6.2.1)⟩,⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a85 z v7.2.1),⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCEu (z:Site74) (h:(z.x15-2*z.x19)<512∨512<(z.x15-2*z.x19)∨z.joint≤64) : F1025 z:=by
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 512+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inr (_a56 z v2)))
theorem uAeq (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1026 z:=by
 have h := band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (_a83 z v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a86 z v2))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (_a100 z v3))))
   ·exact (Or.inr (Or.inr (Or.inl (_a87 z v3.1))))
theorem uCEv (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1027 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a12 z v5))))))
theorem uCEw (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1028 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a21 z v2.1),(_a50 z v2.2.1)⟩,⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a51 z v3.2.1),⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨(_a54 z v4.2.1),⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(_a55 z v5.2.1)⟩,⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a84 z v6.2.1),⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a85 z v7.2.1),(_a4 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8))))))))))
theorem uAvS (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1029 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a16 z v1))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a16 z v1))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a16 z v1))))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (_a2 z v2))
   ·rcases v3 with v4|v4
    ·exact (Or.inl (_a2 z v2))
    ·exact (Or.inl (_a2 z v2))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩))
      ·exact (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩)))
       ·exact (Or.inr (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩)))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a34 z v6.1),(_a0 z v3.1)⟩))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a34 z v6.1),(_a0 z v3.1)⟩))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a34 z v6.1),(_a0 z v3.1)⟩))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a19 z v7.1),(_a0 z v3.1)⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a19 z v7.1),(_a0 z v3.1)⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a19 z v7.1),(_a0 z v3.1)⟩)))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩))))))
theorem uAer (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1030 z:=by
 have h := band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (_a83 z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl (_a86 z v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (_a100 z v3))
   ·exact (Or.inr (Or.inl ⟨(_a122 z v3.2),(_a87 z v3.1)⟩))
theorem uAvT (z:Site74) (h:(z.x15-2*z.x19)≤4608∨12032≤(z.x15-2*z.x19)∨1000*z.joint≤899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash∨(4096≤z.cash∧10752≤(z.x15-2*z.x19))∨(4096≤z.cash∧10240≤(z.x15-2*z.x19)∧4*((z.x18-z.x19)/2)+8192≤(z.x15-2*z.x19))) : F1031 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (_a83 z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (_a86 z v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (_a129 z v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a103 z v4.1),(_a130 z v4.2)⟩))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a103 z v4.1),⟨(by change 8192+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v4.2.2),(_a87 z v4.2.1)⟩⟩))))
theorem uCEx (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1032 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),(_a1 z v2.2.2.2)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a12 z v5))))))
theorem uCEy (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1033 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a35 z v2.2.2),⟨(_a71 z v2.2.1),(_a8 z v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨(_a37 z v4.2.2),⟨(_a72 z v4.2.1),(_a38 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a40 z v6.2.2),⟨(_a73 z v6.2.1),(_a41 z v6.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨(_a43 z v7.2.2.2),⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(_a14 z v8.2.1)⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a14 z v8.2.1),(_a28 z v9)⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8))))))))))
theorem uCEz (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1034 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a5 z v1.2.1),⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a32 z v5.2.1),(_a2 z v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a12 z v5))))))
theorem uCE0 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1035 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a21 z v2.1),(_a50 z v2.2.1)⟩,⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a57 z v3.1),(_a51 z v3.2.1)⟩,⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨⟨(_a58 z v4.1),(_a54 z v4.2.1)⟩,⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(_a55 z v5.2.1)⟩,⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a59 z v6.1),(_a84 z v6.2.1)⟩,⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a85 z v7.2.1),(_a4 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8))))))))))
theorem uCE1 (z:Site74):F1036 z:=Or.inr (Or.inl (show F964 z from le_refl 0))
theorem uCE2 (z:Site74) (h:(z.x15-2*z.x19)≤4608∨12032≤(z.x15-2*z.x19)∨1000*z.joint≤899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash∨(4096≤z.cash∧10752≤(z.x15-2*z.x19))∨(4096≤z.cash∧10240≤(z.x15-2*z.x19)∧4*((z.x18-z.x19)/2)+8192≤(z.x15-2*z.x19))) : F1037 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (_a83 z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (_a86 z v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (_a129 z v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a103 z v4.1),(_a130 z v4.2)⟩))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a103 z v4.1),(_a87 z v4.2.1)⟩))))
theorem uCE3 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1038 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a5 z v1.2.1),⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a12 z v5))))))
theorem uCE4 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1039 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a50 z v2.2.1),⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a51 z v3.2.1),⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨(_a54 z v4.2.1),⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a55 z v5.2.1),⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨(_a43 z v7.2.2.2),⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(_a14 z v8.2.1)⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a14 z v8.2.1),(_a28 z v9)⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8))))))))))
theorem uAvU (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1040 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uCE5 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1041 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a50 z v2.2.1)⟩,⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a51 z v3.2.1),⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a54 z v4.2.1),⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(_a55 z v5.2.1)⟩,⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a84 z v6.2.1),⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a85 z v7.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCE6 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1042 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a50 z v2.2.1)⟩,⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨⟨(_a57 z v3.1),(_a51 z v3.2.1)⟩,⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a58 z v4.1),(_a54 z v4.2.1)⟩,⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(_a55 z v5.2.1)⟩,⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a59 z v6.1),⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCE7 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1043 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a3 z v3.2),(_a8 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a32 z v5.2.1),(_a45 z v5.2.2.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uCE8 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1044 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a50 z v2.2.1),⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a51 z v3.2.1),⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a54 z v4.2.1),⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a55 z v5.2.1),⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a43 z v7.2.2.2),(_a4 z v7.1)⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(_a14 z v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),(_a28 z v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uAvV (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1045 z:=by
 have h := band.upper16x74 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change 34368+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·exact (Or.inr (Or.inr ⟨(_a53 z v1.1),(_a109 z v2)⟩))
  ·exact (Or.inr (Or.inl ⟨(_a53 z v1.1),(_a93 z v2)⟩))
theorem uAvW (z:Site74):F1046 z:=Or.inr (Or.inl (show F964 z from le_refl 0))
theorem uCE9 (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)∧(2*(z.x17-z.x19))≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))∧(z.x15-2*z.x19+4*z.x16)≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))∧(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))≤(z.x15-2*z.x19+4*z.x16)) : F1047 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a126 z v1.1),(_a77 z v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (_a78 z v2.1)))
  ·exact (Or.inr (Or.inr (_a127 z v2.2)))
theorem uAvX (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1048 z:=by
 have h := band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (_a104 z v1))
  ·exact (Or.inl (_a104 z v1))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (_a53 z v1.1)))
   ·exact (Or.inr (Or.inr (_a53 z v1.1)))
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a53 z v1.1),(_a93 z v2)⟩))
   ·exact (Or.inr (Or.inl ⟨(_a53 z v1.1),(_a93 z v2)⟩))
theorem uCFA (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F1049 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a65 z v1.1),(_a69 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a66 z v2.2),(_a82 z v2.1)⟩))
  ·exact (Or.inr (Or.inr (_a70 z v2.2)))
theorem uAes (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1050 z:=by
 have h := band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a5 z v1.2.1),(_a11 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a56 z v2.2.1),(_a13 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a60 z v3.2),(_a7 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a61 z v4.2.2),(_a62 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(_a42 z v5.2.2),(_a63 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a42 z v6.2.2),(_a2 z v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (_a26 z v6))))
theorem uCFB (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)∧(2*(z.x17-z.x19))≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))∧(z.x15-2*z.x19+4*z.x16)≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))∧(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))≤(z.x15-2*z.x19+4*z.x16)) : F1051 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a77 z v1.2),(_a89 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(_a78 z v2.1),(_a90 z v2.2)⟩)
  ·exact (Or.inr (Or.inr (_a99 z v2.1)))
theorem uCFC (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1052 z:=by
 have h := band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a5 z v1.2.1),(_a11 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a56 z v2.2.1),(_a13 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v3.1),(_a60 z v3.2)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-2560)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v4.2.1),⟨(_a61 z v4.2.2),(_a62 z v4.1)⟩⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(_a42 z v5.2.2),(_a63 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a42 z v6.2.2),(_a2 z v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (_a26 z v6))))
theorem uCFD (z:Site74):F1053 z:=Or.inr (Or.inr ((show F964 z from le_refl 0)))
theorem uCFE (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1054 z:=by
 have h := band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a5 z v1.2.1),(_a11 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a56 z v2.2.1),(_a13 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v3.1),(_a60 z v3.2)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a61 z v4.2.2),(_a62 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-3584)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v5.2.1),⟨(_a42 z v5.2.2),(_a63 z v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a83 z v6.2.1),⟨(_a42 z v6.2.2),(_a2 z v6.1)⟩⟩))
      ·exact (Or.inr (Or.inr (Or.inl (_a26 z v6))))
theorem uCFF (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1055 z:=by
 have h := band.p32 rfl
 rcases h with v1|v1
 ·exact (Or.inl (_a131 z v1.2.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a132 z v2.2.1))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a110 z v3.2.2.1),⟨(_a133 z v3.2.1),(_a134 z v3.2.2.2)⟩⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a98 z v4.2.1),(_a135 z v4.2.2.2)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a136 z v5.1)))))
     ·exact (Or.inr (Or.inl (_a137 z v5)))
theorem uCFG (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1056 z:=by
 have h := band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (_a107 z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a74 z v2))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a91 z v2.1),(_a108 z v3)⟩))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a110 z v3),(_a91 z v2.1)⟩)))
theorem uAFC (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1057 z:=by
 have h := band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (_a88 z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (_a74 z v2)))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a98 z v3),(_a64 z v2.1)⟩)))
   ·exact (Or.inr (Or.inr (Or.inr ⟨(_a101 z v3),(_a64 z v2.1)⟩)))
theorem uAvY (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1058 z:=by
 have h := band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (_a123 z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (_a124 z v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a10 z v3.1),(_a0 z v3.2)⟩)
   ·exact (Or.inr (Or.inl (_a125 z v3)))
theorem uAvZ (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1059 z:=by
 have h := band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (_a107 z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a74 z v2))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a91 z v2.1),(_a108 z v3)⟩)))
   ·exact (Or.inr (Or.inl ⟨(_a110 z v3),(_a91 z v2.1)⟩))
theorem uCFH (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1060 z:=by
 have h := band.p32 rfl
 rcases h with v1|v1
 ·exact (Or.inl (_a131 z v1.2.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a132 z v2.2.1))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a133 z v3.2.1),(_a134 z v3.2.2.2)⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a98 z v4.2.1),(_a135 z v4.2.2.2)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a136 z v5.1)))))
     ·exact (Or.inr (Or.inl (_a137 z v5)))
theorem uCFI (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1061 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a13 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v3.1),⟨(_a48 z v3.2),(_a19 z v3.1)⟩⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),⟨(_a79 z v4.2.2),(_a46 z v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v4)))))
theorem uAFD (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1062 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a13 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),⟨(_a79 z v4.2.2),(_a46 z v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v4)))))
theorem uCFJ (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1063 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),⟨(_a79 z v4.2.2),(_a46 z v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v4)))))
theorem uCFK (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1064 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a5 z v1.2.1),⟨(_a13 z v1.1),(_a15 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),(_a46 z v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v4)))))
theorem uCFL (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1065 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a13 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v3.1),⟨(_a48 z v3.2),(_a19 z v3.1)⟩⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a49 z v4.2.1),(by change (-4096)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v4.1)⟩,⟨(_a79 z v4.2.2),(_a46 z v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v4)))))
theorem uAva (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F1066 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a65 z v1.1),⟨(_a75 z v1.2),(_a69 z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a66 z v2.2),(_a76 z v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(_a70 z v2.2),⟨(_a67 z v2.1),(_a94 z v2.1)⟩⟩))
theorem uCFM (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1067 z:=by
 have h := band.price64 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-2304)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a74 z v2))
  ·rcases v2.2.1 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr ⟨(by change (-9344)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v3),(_a138 z v2.2.2.2)⟩)))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a138 z v2.2.2.2),(by change 25*z.joint+((-13)*z.x15+(26*z.x19))≤0;linear_combination (1:ℚ)*v3)⟩)))
theorem uCFN (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1068 z:=by
 have h := band.narrow64x74 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inl (_a111 z v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (_a112 z v3))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a113 z v4))))))
    ·rcases v4 with v5|v5
     ·rcases v5.1 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a95 z v5.2),(_a114 z v6)⟩)))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a95 z v5.2),(_a115 z v6)⟩))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a116 z v5))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl (_a111 z v3)))
   ·rcases v3 with v4|v4
    ·exact (Or.inl (_a112 z v4))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a113 z v5))))))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(_a95 z v6.2),(_a114 z v7)⟩)))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a95 z v6.2),(_a115 z v7)⟩))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a116 z v6))))))
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl (_a111 z v3)))
   ·rcases v3 with v4|v4
    ·exact (Or.inl (_a112 z v4))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a113 z v5))))))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(_a95 z v6.2),(_a114 z v7)⟩)))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a95 z v6.2),(_a115 z v7)⟩))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a116 z v6))))))
theorem uCFO (z:Site74) (h:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash) : F1069 z:=by
 rcases h.1 with v1|v1
 ·exact (Or.inl (by change (-7000)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 13568+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-20480)+(11*z.joint+((-3)*z.x15+(6*z.x19)))≤0;linear_combination (1:ℚ)*v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.cash)≤0;linear_combination (1:ℚ)*v4.2),(by change 8192+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-8448)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v5.1)⟩)))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*v6.2.2.1),(by change (-8960)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v6.2.1)⟩,⟨(by change 1024+((-1)*z.cash)≤0;linear_combination (1:ℚ)*v6.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*v7.2.2.1),⟨(by change 1024+((-1)*z.cash)≤0;linear_combination (1:ℚ)*v7.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v7.1)⟩⟩)))))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v8.1),(by change 9472+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*v8.2.1)⟩⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-53247)+(13*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v8.1),(by change 10240+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*v8.2.1)⟩⟩))))))))
theorem uCFP (z:Site74) (h:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash) : F1070 z:=by
 rcases h.1 with v1|v1
 ·exact (Or.inl (by change (-7000)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 13568+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-20480)+(11*z.joint+((-3)*z.x15+(6*z.x19)))≤0;linear_combination (1:ℚ)*v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.cash)≤0;linear_combination (1:ℚ)*v4.2),(by change 8192+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-8448)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v5.1)⟩)))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*v6.2.2.1),(by change (-8960)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v6.2.1)⟩,⟨(by change 1024+((-1)*z.cash)≤0;linear_combination (1:ℚ)*v6.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*v7.2.2.1),⟨(by change 1024+((-1)*z.cash)≤0;linear_combination (1:ℚ)*v7.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v7.1)⟩⟩)))))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*v8.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v8.1)⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-53247)+(13*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x18))≤0;linear_combination (1:ℚ)*v8.1),(by change 10240+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*v8.2.1)⟩⟩))))))))
theorem uCFQ (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1071 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a50 z v2.2.1)⟩,⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a51 z v3.2.1),⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a54 z v4.2.1),⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(_a55 z v5.2.1)⟩,⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCFR (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1072 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a19 z v7.1),(_a0 z v3.1)⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a19 z v7.1),(_a0 z v3.1)⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a19 z v7.1),(_a0 z v3.1)⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))
theorem uCFS (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1073 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a2 z v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (_a12 z v5))))
theorem uCFT (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1074 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a35 z v2.2.2)⟩,⟨(_a71 z v2.2.1),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a37 z v4.2.2),⟨(_a72 z v4.2.1),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v5.1),⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a40 z v6.2.2),⟨(_a73 z v6.2.1),(_a41 z v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a10 z v7.1),⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCFU (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1075 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a16 z v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a17 z v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(_a9 z v4.1),(_a7 z v4.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(_a9 z v4.1),(_a7 z v4.1)⟩)
      ·exact (Or.inl ⟨(_a9 z v4.1),(_a7 z v4.1)⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),(_a4 z v5.1)⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),(_a4 z v5.1)⟩))
       ·exact (Or.inr (Or.inl ⟨(_a10 z v5.1),(_a4 z v5.1)⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl (_a22 z v6.2))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl (_a22 z v6.2))))
        ·exact (Or.inr (Or.inr (Or.inl (_a22 z v6.2))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),(_a33 z v7.2)⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),(_a33 z v7.2)⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),(_a33 z v7.2)⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),(_a23 z v7.1)⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),(_a23 z v7.1)⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),(_a23 z v7.1)⟩)))))
theorem uCFV (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1076 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a27 z v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a50 z v2.2.1),⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(_a51 z v3.2.1),⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a54 z v4.2.1),⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a55 z v5.2.1),⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a43 z v7.2.2.2),⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(_a6 z v9),(_a14 z v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(_a14 z v8.2.1),(_a28 z v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a29 z v8)))))
theorem uCFW (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1077 z:=by
 have h := band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (_a117 z v2))
  ·exact (Or.inr (_a118 z v2))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (_a117 z v3))
   ·exact (Or.inr (_a118 z v3))
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (_a117 z v3))
   ·exact (Or.inr (_a118 z v3))
theorem uCFX (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1078 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨⟨(_a32 z v5.2.1),(_a92 z v5.2.2.2)⟩,⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uAvb (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1079 z:=by
 have h := band.middle128 rfl
 rcases h with v1|v1
 ·exact (Or.inl (_a32 z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 8192+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr ⟨(by change 2000+(2*z.joint+((-1)*z.x15+(2*z.x19)))≤0;linear_combination (1:ℚ)*v2.2),(_a12 z v2.1)⟩))
theorem uAAm (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1080 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (_a6 z v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl (_a80 z v3)))
   ·exact (Or.inl (_a81 z v3))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (_a6 z v3)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl (_a80 z v4)))
    ·exact (Or.inl (_a81 z v4))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (_a6 z v4)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a80 z v5)))
     ·exact (Or.inl (_a81 z v5))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (_a6 z v5)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl (_a80 z v6)))
      ·exact (Or.inl (_a81 z v6))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (_a6 z v6)))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl (_a80 z v7)))
       ·exact (Or.inl (_a81 z v7))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (_a6 z v7)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inl (_a80 z v8)))
        ·exact (Or.inl (_a81 z v8))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (_a6 z v8)))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inl (_a80 z v9)))
         ·exact (Or.inl (_a81 z v9))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (_a6 z v8)))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inl (_a80 z v9)))
         ·exact (Or.inl (_a81 z v9))
theorem uAet (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1081 z:=by
 have h := band.wedge73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (_a32 z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-176)*z.x15+(352*z.x19)))≤0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr (by change 8448+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*v2)))
theorem uAvc (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1082 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a45 z v5.2.2.1)))
     ·exact (Or.inl (_a12 z v5))
theorem uCFY (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1083 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(_a20 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),⟨(_a11 z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),⟨(_a24 z v4.2.2),(_a31 z v4.1)⟩⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a2 z v5.1)))
     ·exact (Or.inl (_a12 z v5))
theorem uAvd (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1084 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(_a20 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),⟨(_a11 z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a32 z v5.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uAeu (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F1085 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (_a65 z v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a66 z v2.2))
  ·exact (Or.inr (_a94 z v2.1))
theorem uCFZ (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1086 z:=by
 have h := band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a11 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a56 z v2.2.1),(_a13 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a60 z v3.2),(_a7 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a61 z v4.2.2),(_a62 z v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(_a42 z v5.2.2),(_a63 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a42 z v6.2.2),(_a2 z v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v6)))))))
theorem uAFE (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1087 z:=by
 have h : 5120<(z.x15-2*z.x19)∨((z.x18-z.x19)/2)=0∨1024*z.joint≤30783+139*(z.x15-2*z.x19) := by
  rcases lt_or_ge 5120 (z.x15-2*z.x19) with h|h
  ·exact .inl h
  ·exact .inr (band.pole256x73 rfl h)
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change z.x18+((-1)*z.x19)≤0;linear_combination (2:ℚ)*v2))
  ·exact (Or.inr (Or.inr (by change (-30783)+(1024*z.joint+((-139)*z.x15+(278*z.x19)))≤0;linear_combination (1:ℚ)*v2)))
theorem uAev (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)∧(2*(z.x17-z.x19))≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))∧(z.x15-2*z.x19+4*z.x16)≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))∧(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))≤(z.x15-2*z.x19+4*z.x16)) : F1088 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a77 z v1.2),(_a89 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(_a78 z v2.1),(_a90 z v2.2)⟩)
  ·exact (Or.inr (Or.inr ⟨(_a102 z v2.1),(_a99 z v2.1)⟩))
theorem uATa (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1089 z:=by
 have h := band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (_a88 z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (_a74 z v2))))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (_a64 z v2.1))))
   ·exact (Or.inr (Or.inl ⟨(_a101 z v3),(_a64 z v2.1)⟩))
theorem u7N (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1090 z:=by
 have h := band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (_a88 z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (_a74 z v2))))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(_a98 z v3),(_a64 z v2.1)⟩)))
   ·exact (Or.inr (Or.inl ⟨(_a101 z v3),(_a64 z v2.1)⟩))
theorem uCFa (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1091 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a13 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a4 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (_a19 z v3.1)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a79 z v4.2.2),(_a46 z v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (_a26 z v4))))
theorem uCFb (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1092 z:=by
 have h := band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(_a5 z v1.2.1),⟨(_a4 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)
 ·exact (Or.inl (_a2 z v1))
theorem uCFc (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1093 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),⟨(_a24 z v4.2.2),(_a31 z v4.1)⟩⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a2 z v5.1)))
     ·exact (Or.inl (_a12 z v5))
theorem uAew (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1094 z:=by
 have h := band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (_a88 z v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (_a74 z v2))))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl (_a64 z v2.1)))
   ·exact (Or.inr (Or.inl (_a64 z v2.1)))
theorem uCFd (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F1095 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a65 z v1.1),⟨(_a75 z v1.2),(_a69 z v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a66 z v2.2),(_a76 z v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(_a70 z v2.2),(_a67 z v2.1)⟩))
theorem uCFe (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1096 z:=by
 have h := band.band66 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-5504)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 7424+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inr (by change 5568+((-1)*z.x15+(2*z.x19))≤0;linear_combination (1:ℚ)*v2.1)))
theorem uCFf (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1097 z:=by
 have h := band.medium68 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-2432)+(z.x15+((-2)*z.x19))≤0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 7040+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr ⟨(_a88 z v2.2.1),(by change 4*z.joint+((-3)*z.x15+(6*z.x19))≤0;linear_combination (1:ℚ)*v2.2.2)⟩))
theorem uCFg (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1098 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uvs (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F1099 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a75 z v1.2),(_a69 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a76 z v2.1),(_a82 z v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(_a70 z v2.2),⟨(_a67 z v2.1),(_a94 z v2.1)⟩⟩))
theorem uCFh (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1100 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(_a20 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),⟨(_a11 z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a32 z v5.2.1),⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCFi (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1101 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a105 z v1.1),(_a5 z v1.2.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a3 z v3.2))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCFj (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1102 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a105 z v1.1),⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a30 z v2.1),⟨(_a3 z v2.2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a3 z v3.2))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCFk (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1103 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a105 z v1.1),(_a5 z v1.2.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a32 z v5.2.1),⟨(_a92 z v5.2.2.2),(_a2 z v5.1)⟩⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCFl (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1104 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a27 z v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a50 z v2.2.1)⟩,⟨(_a35 z v2.2.2),(_a8 z v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a57 z v3.1),(_a51 z v3.2.1)⟩,⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a58 z v4.1),(_a54 z v4.2.1)⟩,⟨(_a37 z v4.2.2),(_a38 z v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v5.1),(_a55 z v5.2.1)⟩,⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a59 z v6.1),(_a84 z v6.2.1)⟩,⟨(_a40 z v6.2.2),(_a41 z v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a85 z v7.2.1),(_a4 z v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩))
         ·exact (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩)
        ·exact (Or.inr (Or.inr (Or.inl (_a29 z v8))))
theorem uAve (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1105 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (_a16 z v1))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (_a16 z v1))
   ·exact (Or.inl (_a16 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inl (_a17 z v3)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a17 z v3)))
     ·exact (Or.inr (Or.inl (_a17 z v3)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v4.1),(_a96 z v4.2)⟩,⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v4.1),(_a96 z v4.2)⟩,⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a9 z v4.1),(_a96 z v4.2)⟩,⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a10 z v5.1),(_a97 z v5.2)⟩,⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a10 z v5.1),(_a97 z v5.2)⟩,⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a10 z v5.1),(_a97 z v5.2)⟩,⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))))
theorem uCFm (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1106 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a105 z v1.1),(_a5 z v1.2.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a32 z v5.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCFn (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1107 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a27 z v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a21 z v2.1),(_a35 z v2.2.2)⟩,⟨(_a71 z v2.2.1),(_a8 z v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a57 z v3.1),⟨(_a36 z v3.2.2),(_a13 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a58 z v4.1),(_a37 z v4.2.2)⟩,⟨(_a72 z v4.2.1),(_a38 z v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v5.1),⟨(_a39 z v5.2.2),(_a7 z v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a59 z v6.1),(_a40 z v6.2.2)⟩,⟨(_a73 z v6.2.1),(_a41 z v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a43 z v7.2.2.2),(_a10 z v7.1)⟩,⟨(_a52 z v7.2.2.1),(_a4 z v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(_a6 z v9),⟨(_a14 z v8.2.1),(_a25 z v8.1)⟩⟩))
         ·exact (Or.inl ⟨(_a14 z v8.2.1),⟨(_a28 z v9),(_a25 z v8.1)⟩⟩)
        ·exact (Or.inr (Or.inr (Or.inl (_a29 z v8))))
theorem uCFo (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1108 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (_a16 z v1))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (_a16 z v1))
   ·exact (Or.inl (_a16 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inl (_a17 z v3)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a17 z v3)))
     ·exact (Or.inr (Or.inl (_a17 z v3)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a9 z v4.1),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a10 z v5.1),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a44 z v7.1),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))))
theorem uCFp (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1109 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a32 z v5.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCFq (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1110 z:=by
 have h := band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a56 z v2.2.1),(_a13 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a60 z v3.2),(_a7 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a61 z v4.2.2),(_a62 z v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(_a42 z v5.2.2),(_a63 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a42 z v6.2.2),(_a2 z v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v6)))))))
theorem u0M (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)∧(2*(z.x17-z.x19))≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))∧(z.x15-2*z.x19+4*z.x16)≤(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))∨(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))∧(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))≤(z.x15-2*z.x19+4*z.x16)) : F1111 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (_a89 z v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (_a90 z v2.2))
  ·exact (Or.inr (Or.inr (_a99 z v2.1)))
theorem uCFr (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1112 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a13 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),⟨(_a79 z v4.2.2),(_a46 z v4.1)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (_a26 z v4))))
theorem uCFs (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1113 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a5 z v1.2.1),⟨(_a13 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a47 z v2.2.1),⟨(_a4 z v2.1),(_a1 z v2.2.2.2)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),(_a46 z v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (_a26 z v4))))
theorem uCFt (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1114 z:=by
 have h := band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(_a5 z v1.2.1),⟨(_a4 z v1.1),(_a15 z v1.2.2.2.2)⟩⟩)
 ·exact (Or.inl (_a2 z v1))
theorem uAvf (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1115 z:=by
 have h := band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(_a5 z v1.2.1),⟨(_a1 z v1.2.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)
 ·exact (Or.inl (_a2 z v1))
theorem uAvg (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1116 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a32 z v5.2.1),⟨(_a92 z v5.2.2.2),(_a45 z v5.2.2.1)⟩⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCFu (z:Site74) (h:z.x10=z.x11∧(2*z.x8+4*z.x14)≤z.x10∨z.x10=(2*z.x8+4*z.x14)∧z.x11≤z.x10∨z.x11=(2*z.x8+4*z.x14)∧z.x10≤z.x11) : F1117 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(_a65 z v1.1),(_a69 z v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(_a66 z v2.2),(_a82 z v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(_a70 z v2.2),(_a94 z v2.1)⟩))
theorem uCFv (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1118 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨⟨(_a32 z v5.2.1),(_a92 z v5.2.2.2)⟩,⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCFw (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1119 z:=by
 have h := (band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (_a16 z v1))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (_a16 z v1))
   ·exact (Or.inl (_a16 z v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a2 z v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inl (_a17 z v3)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a17 z v3)))
     ·exact (Or.inr (Or.inl (_a17 z v3)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inl ⟨(_a96 z v4.2),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a96 z v4.2),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
      ·exact (Or.inr (Or.inr (Or.inl ⟨(_a96 z v4.2),⟨(_a7 z v4.1),(_a0 z v3.1)⟩⟩)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a97 z v5.2),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a97 z v5.2),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a97 z v5.2),⟨(_a4 z v5.1),(_a0 z v3.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a22 z v6.2),⟨(_a34 z v6.1),(_a0 z v3.1)⟩⟩)))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a33 z v7.2),⟨(_a19 z v7.1),(_a0 z v3.1)⟩⟩))))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a18 z v7.2),⟨(_a23 z v7.1),(_a0 z v3.1)⟩⟩)))))))
theorem uCFx (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1120 z:=by
 have h := band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (_a83 z v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl (_a86 z v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (_a100 z v3))
   ·exact (Or.inr (Or.inl (_a87 z v3.1)))
theorem uCFy (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1121 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a30 z v2.1),(_a3 z v2.2.1)⟩,⟨(_a11 z v2.1),⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a21 z v3.1),⟨(_a3 z v3.2),(_a8 z v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a31 z v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a32 z v5.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCFz (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1122 z:=by
 have h := band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a27 z v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a21 z v2.1),(_a8 z v2.1)⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a57 z v3.1),(_a13 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a58 z v4.1)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a9 z v5.1),(_a7 z v5.1)⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (_a59 z v6.1))))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a10 z v7.1),(_a4 z v7.1)⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl (_a6 z v9)))
         ·exact (Or.inl (_a28 z v9))
        ·exact (Or.inr (Or.inr (Or.inl (_a29 z v8))))
theorem uCF0 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1123 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a45 z v5.2.2.1)))
     ·exact (Or.inl (_a12 z v5))
theorem uCF1 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1124 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a0 z v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a2 z v5.1)))
     ·exact (Or.inl (_a12 z v5))
theorem uCF2 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1125 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a32 z v5.2.1),⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCF3 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1126 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(_a20 z v1.1),(_a15 z v1.2.2.2.2)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a45 z v5.2.2.1)))
     ·exact (Or.inl (_a12 z v5))
theorem uCF4 (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1127 z:=by
 have h := band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (_a104 z v1))
  ·exact (Or.inl (_a104 z v1))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr ⟨(_a53 z v1.1),(_a109 z v2)⟩))
   ·exact (Or.inr (Or.inr ⟨(_a53 z v1.1),(_a109 z v2)⟩))
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a53 z v1.1),(_a93 z v2)⟩))
   ·exact (Or.inr (Or.inl ⟨(_a53 z v1.1),(_a93 z v2)⟩))
theorem uAex (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1128 z:=by
 have h := band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a11 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a56 z v2.2.1),(_a13 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a60 z v3.2),(_a7 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a61 z v4.2.2),(_a62 z v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(_a42 z v5.2.2),(_a63 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a42 z v6.2.2),(_a2 z v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v6)))))))
theorem uAey (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1129 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),⟨(_a79 z v4.2.2),(_a46 z v4.1)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (_a26 z v4))))
theorem uAvh (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1130 z:=by
 have h := band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(_a5 z v1.2.1),(_a1 z v1.2.2.2.1)⟩,⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(_a47 z v2.2.1),(_a4 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a48 z v3.2),(_a19 z v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a49 z v4.2.1),(_a46 z v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (_a26 z v4))))
theorem uCF5 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1131 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCF6 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1132 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),⟨(_a0 z v1.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a3 z v2.2.1),(_a11 z v2.1)⟩,⟨(_a1 z v2.2.2.2),(_a0 z v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl (_a24 z v4.2.2)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCF7 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1133 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(_a5 z v1.2.1),⟨(_a20 z v1.1),(_a1 z v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),⟨(_a11 z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(_a45 z v5.2.2.1),(_a2 z v5.1)⟩))
     ·exact (Or.inl (_a12 z v5))
theorem uCF8 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1134 z:=by
 have h := band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a20 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a3 z v2.2.1),⟨(_a11 z v2.1),(_a1 z v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(_a3 z v3.2),(_a8 z v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a6 z v4.2.1),(_a24 z v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (_a2 z v5.1)))
     ·exact (Or.inl (_a12 z v5))
theorem uCF9 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F1135 z:=by
 have h := band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(_a5 z v1.2.1),(_a11 z v1.1)⟩,⟨(_a1 z v1.2.2.2.1),(_a15 z v1.2.2.2.2)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨(_a56 z v2.2.1),⟨(_a13 z v2.1),(_a1 z v2.2.2.2)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(_a60 z v3.2),(_a7 z v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a61 z v4.2.2),(_a62 z v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(_a42 z v5.2.2),(_a63 z v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(_a42 z v6.2.2),(_a2 z v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (_a26 z v6)))))))
theorem stairPrice77x32 (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F68920 z:=by
 rcases band.stair32x77 rfl with h|⟨h,_⟩
 ·exact Or.inl (by change ((-7040)+(z.x15+(-2)*z.x19))≤0;linear_combination h)
 ·exact Or.inr ((by change ((-36793)+(256*z.joint+((-129)*z.x15+258*z.x19)))≤0;linear_combination h))
theorem guard77x9640 (z:Site74) (h:1000000*z.x1+2282276*z.x4+1140995*z.x5-1098913*z.x6-99221*z.x27<286901244288):F9640 z:=by
 change ((-286901244288)+(1000000*z.x1+((-99221)*z.x27+(2282276*z.x4+(1140995*z.x5+(-1098913)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem guard77x9642 (z:Site74) (h:1000000*z.x1+2355321*z.x4+1177491*z.x5-1093916*z.x6-82106*z.x27<292968000000):F9642 z:=by
 change ((-292968000000)+(1000000*z.x1+((-82106)*z.x27+(2355321*z.x4+(1177491*z.x5+(-1093916)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem quadPrice76 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F9308 z:=by
 rcases (band.quad76 rfl).2.1 with h|⟨d,h|⟨e,h|h⟩⟩|⟨d,h|h⟩
 · exact (.inl (by change ((-6291456)+(3840*z.joint+((-813)*z.x15+1626*z.x19)))≤0;linear_combination (1:ℚ)*h))
 · exact (.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.x15+(-2)*z.x19))≤0;linear_combination (1:ℚ)*h)⟩))
 · exact (.inr (.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d.symm),(by change (8192+((-1)*z.x15+2*z.x19))≤0;linear_combination (1:ℚ)*e),(by change ((-4194304)+(3072*z.joint+((-786)*z.x15+1572*z.x19)))≤0;linear_combination (1:ℚ)*h)⟩)))
 · exact (.inr (.inr (.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d.symm),(by change (29184+((-1)*z.x15+2*z.x19))≤0;linear_combination (1:ℚ)*h)⟩))))
 · exact (.inr (.inr (.inr (.inr (.inl ⟨(by change (8192+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d),(by change ((-4194304)+(2816*z.joint+((-790)*z.x15+1580*z.x19)))≤0;linear_combination (1:ℚ)*h)⟩)))))
 · have h:=h.1
   exact (.inr (.inr (.inr (.inr (.inr ⟨(by change (8192+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d),(by change (17408+((-1)*z.x15+2*z.x19))≤0;linear_combination (1:ℚ)*h)⟩)))))
set_option maxHeartbeats 2000000 in
theorem fourGrid78 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F173070 z:=by
 rcases (band.quad76 rfl).2.1 with h|⟨d,h|⟨e,h|h⟩⟩|⟨d,h|h⟩
 · exact (.inl (by change ((-6291456)+(3840*z.joint+((-813)*z.x15+1626*z.x19)))≤0;linear_combination (1:ℚ)*h))
 · exact (.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.x15+(-2)*z.x19))≤0;linear_combination (1:ℚ)*h)⟩))
 · exact (.inr (.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d.symm),(by change (8192+((-1)*z.x15+2*z.x19))≤0;linear_combination (1:ℚ)*e),(by change ((-4194304)+(3072*z.joint+((-786)*z.x15+1572*z.x19)))≤0;linear_combination (1:ℚ)*h)⟩)))
 · exact (.inr (.inr (.inr (.inl ⟨(by change ((-4096)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*d),(by change (4096+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d.symm),(by change (29184+((-1)*z.x15+2*z.x19))≤0;linear_combination (1:ℚ)*h)⟩))))
 · exact (.inr (.inr (.inr (.inr (.inl ⟨(by change (8192+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d),(by change ((-4194304)+(2816*z.joint+((-790)*z.x15+1580*z.x19)))≤0;linear_combination (1:ℚ)*h)⟩)))))
 · right;right;right;right;right
   rcases h with ⟨h,hx|hx⟩
   ·left;refine ⟨?_,?_,?_⟩
    ·change (8192+((-1)*z.x15+2*z.x18))≤0;linarith only[d]
    ·change (17408+((-1)*z.x15+2*z.x19))≤0;linarith only[h]
    ·change (22016+((-1)*z.x15+2*z.x19))≤0;linarith only[hx]
   ·right;refine ⟨?_,?_,?_⟩
    ·change (8192+((-1)*z.x15+2*z.x18))≤0;linarith only[d]
    ·change (17408+((-1)*z.x15+2*z.x19))≤0;linarith only[h]
    ·change (16384+((-1)*z.x15+2*z.x18))≤0;linarith only[hx]
theorem stairPrice77 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F9330 z:=by
 rcases (band.stair64x76 rfl).1 with h|h
 ·exact (.inl (by change ((-2304)+(z.x15+(-2)*z.x19))≤0;linear_combination (1:ℚ)*h))
 ·exact (.inr (by change ((-18237)+(512*z.joint+((-257)*z.x15+514*z.x19)))≤0;linear_combination (1:ℚ)*h))
theorem octPrice77 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F9630 z:=by
 rcases (band.quad76 rfl).2.2 with h|h|⟨d,h|⟨g,h⟩⟩|⟨d,h|h⟩|⟨d,h|h|⟨e,h|h|h⟩⟩
 ·exact (.inl (by change ((-4194304)+(5888*z.joint+((-1838)*z.x15+3676*z.x19)))≤0;linear_combination (1:ℚ)*h))
 ·exact (.inr (.inl (by change ((-2048)+(z.x15+(-2)*z.x19))≤0;linear_combination (1:ℚ)*h)))
 ·exact (.inr (.inr (.inl ⟨(by change ((-2048)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*d),(by change (2048+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d.symm),(by change (6400+((-1)*z.x15+2*z.x19))≤0;linear_combination (1:ℚ)*h)⟩)))
 ·exact (.inr (.inr (.inr (.inl ⟨(by change ((-2048)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*d),(by change (2048+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d.symm),(by change (6144+((-1)*z.x15+2*z.x19))≤0;linear_combination (1:ℚ)*g.symm),(by change ((-6144)+(z.x15+(-2)*z.x19))≤0;linear_combination (1:ℚ)*g),(by change ((-2790)+z.joint)≤0;linear_combination (1:ℚ)*h)⟩))))
 ·exact (.inr (.inr (.inr (.inr (.inl ⟨(by change (4096+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*d),(by change ((-5376)+(z.x15+(-2)*z.x19))≤0;linear_combination (1:ℚ)*h)⟩)))))
 ·exact (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change (4096+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d.symm),(by change ((-4096)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*d),(by change (5632+((-1)*z.x15+2*z.x19))≤0;linear_combination (1:ℚ)*h)⟩))))))
 ·exact (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change (4352+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*d),(by change ((-6291456)+(3840*z.joint+((-813)*z.x15+1626*z.x19)))≤0;linear_combination (1:ℚ)*h)⟩)))))))
 ·exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by change (16384+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*h)))))))))
 ·exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change ((-8192)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*e),(by change (8192+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*e.symm),(by change ((-9216)+(z.x15+(-2)*z.x19))≤0;linear_combination (1:ℚ)*h)⟩)))))))))
 ·exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(by change ((-8192)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*e),(by change (8192+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*e.symm),(by change (15872+((-1)*z.x15+2*z.x19))≤0;linear_combination (1:ℚ)*h)⟩))))))))))
 ·exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨(by change ((-8192)+(z.x15+(-2)*z.x18))≤0;linear_combination (1:ℚ)*e),(by change (8192+((-1)*z.x15+2*z.x18))≤0;linear_combination (1:ℚ)*e.symm),(by change ((-4088320)+(2816*z.joint+((-790)*z.x15+1580*z.x19)))≤0;linear_combination (1:ℚ)*h)⟩))))))))))
theorem row68950 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F68950 z:=by
 rcases lt_trichotomy (z.x15-2*z.x19) 512 with h|h|h
 ·left;change ((-512)+(z.x15+(-2)*z.x19))<0;linear_combination h
 ·right;right;change ((-64)+z.joint)≤0;linear_combination (band.envelope128 rfl).1 h
 ·right;left;change (512+((-1)*z.x15+2*z.x19))<0;linear_combination h
theorem step77x32 (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F9652 z:=by
 rcases band.stair32x77 rfl with h|⟨_,h|h⟩
 ·left;change ((-12288)+(z.x15+(-2)*z.x19))≤0;linarith only [h]
 ·left;change ((-12288)+(z.x15+(-2)*z.x19))≤0;linear_combination h
 ·right;change ((-33826)+(256*z.joint+((-129)*z.x15+258*z.x19)))≤0;linear_combination h
theorem twinPrice77 (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F70254 z:=by
 rcases band.twin32 rfl with h|h|h|h
 ·left;change ((-18688)+(z.x15+(-2)*z.x19))≤0;linear_combination h
 ·right;left;change (23936+((-1)*z.x15+2*z.x19))≤0;linear_combination h
 ·right;right;left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))≤0;linear_combination h
 ·right;right;right;change ((-8388608)+(1152*z.joint+((-164)*z.x15+328*z.x19)))≤0;linear_combination h
theorem ugD78 (z:Site74) (h:1640000<150*z.db+209*z.dt+90*z.x4+183*z.ix):F231501 z:=by
 change 1640000+((-150)*z.db+((-209)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem ugD187 (z:Site74) (h:1640000<150*z.db+187*z.dt+90*z.x4+183*z.ix):F231701 z:=by
 change 1640000+((-150)*z.db+((-187)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem ugD147 (z:Site74) (h:1640000<147*z.db+187*z.dt+90*z.x4+183*z.ix):F231702 z:=by
 change 1640000+((-147)*z.db+((-187)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem ugD187a (z:Site74) (hd:0≤z.db) (h:1640000<147*z.db+187*z.dt+90*z.x4+183*z.ix):F231701 z:=by
 apply ugD187 z
 linarith only [hd,h]
theorem ugD78a (z:Site74) (hd:0≤z.db) (ht:0≤z.dt) (h:1640000<147*z.db+187*z.dt+90*z.x4+183*z.ix):F231501 z:=by
 apply ugD78 z
 linarith only [hd,ht,h]
theorem ugDOld77 (z:Site74) (hd:0≤z.db) (ht:0≤z.dt) (h:1640000<147*z.db+187*z.dt+90*z.x4+183*z.ix):F266 z:=by
 apply ugD z
 linarith only [hd,ht,h]
theorem ugD77a (z:Site74) (hd:0≤z.db) (ht:0≤z.dt) (h:1640000<147*z.db+187*z.dt+90*z.x4+183*z.ix):F9766 z:=by
 change 1640000+((-150)*z.db+((-228)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linarith only [hd,ht,h]
theorem half77 (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F9790 z:=by
 rcases band.half1024x77 rfl with h|⟨h,c⟩
 ·left;change 6144+((-1)*z.x15+2*z.x19)≤0;linarith only[h]
 ·right;constructor
  ·change (-267)+z.joint≤0;linarith only[h]
  ·exact c
theorem span128x77 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F9800 z:=by
 rcases band.mid128x77 rfl with h|h|h
 ·left;change -6144+(z.x15+(-2)*z.x19)≤0;linarith only[h]
 ·right;left;change 8192+((-1)*z.x15+2*z.x19)≤0;linarith only[h]
 ·right;right;change 2480+(2*z.joint+((-1)*z.x15+2*z.x19))≤0;linarith only[h]
theorem rectPrice77 (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F9820 z:=by
 rcases band.rect32x77 rfl with h|h|h|h
 ·left;change -16384+(z.x15+(-2)*z.x19)≤0;linarith only[h]
 ·right;left;change 28672+((-1)*z.x15+2*z.x19)≤0;linarith only[h]
 ·right;right;left;change -262144+(64*z.joint+((-17)*z.x15+34*z.x19))≤0;linarith only[h]
 ·right;right;right;change 8192+((-1)*z.x15+2*z.x18)≤0;linarith only[h]
set_option maxHeartbeats 3800000 in
theorem contour77 (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F9840 z:=by
 rcases band.contour32x77 rfl with h|h|h|h|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,i,k⟩|⟨h,i,k⟩
 ·left;change ((-16384)+(z.x15+(-2)*z.x19))≤0;linarith only[h]
 ·right;left;change (28672+((-1)*z.x15+2*z.x19))≤0;linarith only[h]
 ·right;right;left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))≤0;linarith only[h]
 ·right;right;right;left;change ((-6971392)+(1152*z.joint+((-173)*z.x15+346*z.x19)))≤0;linarith only[h]
 ·right;right;right;right;left;refine ⟨?_,?_⟩
  ·change (23296+((-1)*z.x15+2*z.x19))≤0;linarith only[h]
  ·change ((-49151)+(7*z.joint+((-1)*z.x15+2*z.x19)))≤0;linarith only[k]
 ·right;right;right;right;right;left;refine ⟨?_,?_,?_⟩
  ·change ((-16384)+(z.x15+(-2)*z.x18))≤0;linarith only[h]
  ·change (16384+((-1)*z.x15+2*z.x18))≤0;linarith only[h]
  ·change (15360+(z.joint+((-1)*z.x15+2*z.x19)))≤0;linarith only[k]
 ·right;right;right;right;right;right;left;refine ⟨?_,?_,?_⟩
  ·change ((-24576)+(z.x15+(-2)*z.x18))≤0;linarith only[h]
  ·change (24576+((-1)*z.x15+2*z.x18))≤0;linarith only[h]
  ·change ((-73727)+(9*z.joint+((-1)*z.x15+2*z.x19)))≤0;linarith only[k]
 ·right;right;right;right;right;right;right;left;refine ⟨?_,?_,?_,?_⟩
  ·change ((-8192)+(z.x15+(-2)*z.x18))≤0;linarith only[h]
  ·change (8192+((-1)*z.x15+2*z.x18))≤0;linarith only[h]
  ·change ((-23167)+(z.x15+(-2)*z.x19))≤0;linarith only[i]
  ·change ((-10091520)+(1408*z.joint+((-183)*z.x15+366*z.x19)))≤0;linarith only[k]
 ·right;right;right;right;right;right;right;right;refine ⟨?_,?_,?_,?_⟩
  ·change ((-8192)+(z.x15+(-2)*z.x18))≤0;linarith only[h]
  ·change (8192+((-1)*z.x15+2*z.x18))≤0;linarith only[h]
  ·change (23168+((-1)*z.x15+2*z.x19))≤0;linarith only[i]
  ·change ((-8130560)+(1152*z.joint+((-164)*z.x15+328*z.x19)))≤0;linarith only[k]
set_option maxHeartbeats 2000000 in
theorem cash77 (z:Site74) (d:ℚ)
 (cap:((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192 ∨ ((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384 ∧ 24576<(z.x15-2*z.x19)))→15744<(z.x15-2*z.x19)→(z.x15-2*z.x19)<28672→(704*z.joint≤2097152+203*(z.x15-2*z.x19) ∨ ((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384 ∧ 64*z.joint≤262144+17*(z.x15-2*z.x19))) ∨ 7168≤d)
 (jet:z.JB≤16*((z.x18-z.x19)/2)+2*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))
 (gs:4*z.sr≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (ms:2*z.mix≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d)+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (neg:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F9870 z:=by
 rcases le_or_gt (z.x15-2*z.x19) 16384 with h|lo
 ·left;change ((-16384)+(z.x15+(-2)*z.x19))≤0;linarith only[h]
 right
 rcases le_or_gt 28672 (z.x15-2*z.x19) with h|hi
 ·left;change (28672+((-1)*z.x15+2*z.x19))≤0;linarith only[h]
 right
 rcases lt_trichotomy (z.x15-2*z.x19) (4*((z.x18-z.x19)/2)+8192) with h|he|h
 ·right;left;change ((-8192)+(z.x15+(-2)*z.x18))<0;linarith only[h]
 ·rcases cap (.inl he) (by linarith only[lo]) hi with (h|⟨bad,_⟩)|h
  ·left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))≤0;linarith only[h,hi]
  ·linarith only[he,bad]
  rw [max_eq_left neg.le] at gs ms
  right;right;right
  refine ⟨?_,?_,?_⟩
  ·change (14336+(z.JB+((-2)*z.x15+((-4)*z.x18+8*z.x19))))≤0;linarith only[jet,h]
  ·change (35840+(2*z.mix+((-5)*z.x15+((-4)*z.x18+14*z.x19))))≤0;linarith only[ms,h]
  ·change (150528+(4*z.sr+((-21)*z.x15+((-42)*z.x18+84*z.x19))))≤0;linarith only[gs,h]
 ·right;right;left;change (8192+((-1)*z.x15+2*z.x18))<0;linarith only[h]
theorem cash79x793639 (z:Site74) (d:ℚ)
 (cap:((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192 ∨ ((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384 ∧ 24576<(z.x15-2*z.x19)))→15744<(z.x15-2*z.x19)→(z.x15-2*z.x19)<28672→(704*z.joint≤2097152+203*(z.x15-2*z.x19) ∨ ((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384 ∧ 64*z.joint≤262144+17*(z.x15-2*z.x19))) ∨ 7168≤d)
 (jet:z.JB≤16*((z.x18-z.x19)/2)+2*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))
 (gs:4*z.sr≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (ms:2*z.mix≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d)+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (neg:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F793639 z:=by
 rcases le_or_gt (z.x15-2*z.x19) 15744 with h|lo
 ·left;change ((-15744)+(z.x15+(-2)*z.x19))≤0;linarith only[h]
 right
 rcases le_or_gt 28672 (z.x15-2*z.x19) with h|hi
 ·left;change (28672+((-1)*z.x15+2*z.x19))≤0;linarith only[h]
 right
 rcases lt_trichotomy (z.x15-2*z.x19) (4*((z.x18-z.x19)/2)+8192) with h|he|h
 ·right;left;change ((-8192)+(z.x15+(-2)*z.x18))<0;linarith only[h]
 ·rcases cap (.inl he) lo hi with (h|⟨bad,_⟩)|h
  ·left;change ((-2097152)+(704*z.joint+((-203)*z.x15+406*z.x19)))≤0;linarith only[h]
  ·linarith only[he,bad]
  rw [max_eq_left neg.le] at gs ms
  right;right;right
  refine ⟨?_,?_,?_⟩
  ·change (14336+(z.JB+((-2)*z.x15+((-4)*z.x18+8*z.x19))))≤0;linarith only[jet,h]
  ·change (35840+(2*z.mix+((-5)*z.x15+((-4)*z.x18+14*z.x19))))≤0;linarith only[ms,h]
  ·change (150528+(4*z.sr+((-21)*z.x15+((-42)*z.x18+84*z.x19))))≤0;linarith only[gs,h]
 ·right;right;left;change (8192+((-1)*z.x15+2*z.x18))<0;linarith only[h]
theorem cash79x793669 (z:Site74) (d:ℚ)
 (cap:((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192 ∨ ((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384 ∧ 24576<(z.x15-2*z.x19)))→15744<(z.x15-2*z.x19)→(z.x15-2*z.x19)<28672→(704*z.joint≤2097152+203*(z.x15-2*z.x19) ∨ ((z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+16384 ∧ 64*z.joint≤262144+17*(z.x15-2*z.x19))) ∨ 7168≤d)
 (jet:z.JB≤16*((z.x18-z.x19)/2)+2*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))
 (gs:4*z.sr≤21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (ms:2*z.mix≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)-d)+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14))
 (neg:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F793669 z:=by
 rcases le_or_gt (z.x15-2*z.x19) 24576 with h|lo
 ·left;change ((-24576)+(z.x15+(-2)*z.x19))≤0;linarith only[h]
 right
 rcases le_or_gt 28672 (z.x15-2*z.x19) with h|hi
 ·left;change (28672+((-1)*z.x15+2*z.x19))≤0;linarith only[h]
 right
 rcases lt_trichotomy (z.x15-2*z.x19) (4*((z.x18-z.x19)/2)+16384) with h|he|h
 ·right;left;change ((-16384)+(z.x15+(-2)*z.x18))<0;linarith only[h]
 ·rcases cap (.inr ⟨he,lo⟩) (by linarith only[lo]) hi with h|h
  ·left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))≤0;rcases h with h|⟨_,h⟩ <;> linarith only[h,hi]
  rw [max_eq_left neg.le] at gs ms
  right;right;right
  refine ⟨?_,?_,?_⟩
  ·change (14336+(z.JB+((-2)*z.x15+((-4)*z.x18+8*z.x19))))≤0;linarith only[jet,h]
  ·change (35840+(2*z.mix+((-5)*z.x15+((-4)*z.x18+14*z.x19))))≤0;linarith only[ms,h]
  ·change (150528+(4*z.sr+((-21)*z.x15+((-42)*z.x18+84*z.x19))))≤0;linarith only[gs,h]
 ·right;right;left;change (16384+((-1)*z.x15+2*z.x18))<0;linarith only[h]
set_option maxHeartbeats 2000000 in
theorem refund78 (z:Site74)
 (cap:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0→(z.x15-2*z.x19)=4*((z.x18-z.x19)/2)+8192→16384<(z.x15-2*z.x19)→(z.x15-2*z.x19)<28672→64*z.joint≤262144+17*(z.x15-2*z.x19) ∨ 2*z.sr+20480≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))
 (neg:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F173060 z:=by
 rcases le_or_gt (z.x15-2*z.x19) 16384 with h|lo
 ·left;change ((-16384)+(z.x15+(-2)*z.x19))≤0;linarith only[h]
 right
 rcases le_or_gt 28672 (z.x15-2*z.x19) with h|hi
 ·left;change (28672+((-1)*z.x15+2*z.x19))≤0;linarith only[h]
 right
 rcases lt_trichotomy (z.x15-2*z.x19) (4*((z.x18-z.x19)/2)+8192) with h|he|h
 ·right;left;change ((-8192)+(z.x15+(-2)*z.x18))<0;linarith only[h]
 ·rcases cap neg he lo hi with h|h
  ·left;change ((-262144)+(64*z.joint+((-17)*z.x15+34*z.x19)))≤0;linarith only[h]
  right;right;right
  change (20480+(2*z.sr+((-5)*z.x15+((-4)*z.x18+14*z.x19))))≤0;linarith only[h]
 ·right;right;left;change (8192+((-1)*z.x15+2*z.x18))<0;linarith only[h]
theorem atom790115 (z:Site74) (h:0<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back):F790115 z:=by
 change ((-349325473040)+(24642*z.back+(1111110*z.x1+(1177690*z.x4+(1216099*z.x5+(-1379501)*z.x6)))))<0
 have k: -3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6 ≤ ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back :=
  le_trans (le_max_right _ _) (le_max_right _ _)
 linarith only [h,k]
theorem gridBand791102 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791102 z:=by
 rcases (band.grid79 (by decide) (by decide) 4).1 with h|h
 ·left;change (-512)+(z.x18+(-1)*z.x19)≤0;norm_num at h;linarith only[h]
 right;change (640)+((-1)*z.x18+z.x19)≤0;norm_num at h;linarith only[h]
theorem gridBand791105 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791105 z:=by
 rcases (band.grid79 (by decide) (by decide) 6).1 with h|h
 ·left;change (-768)+(z.x18+(-1)*z.x19)≤0;norm_num at h;linarith only[h]
 right;change (896)+((-1)*z.x18+z.x19)≤0;norm_num at h;linarith only[h]
theorem gridBand791111 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791111 z:=by
 rcases (band.grid79 (by decide) (by decide) 11).2 with h|h
 ·left;change (-2816)+(z.cr)≤0;norm_num at h;linarith only[h]
 right;change (3072)+((-1)*z.cr)≤0;norm_num at h;linarith only[h]
theorem gridBand791120 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791120 z:=by
 rcases (band.grid79 (by decide) (by decide) 10).1 with h|h
 ·left;change (-2560)+(z.x18+(-1)*z.x19)≤0;norm_num at h;linarith only[h]
 right;change (2816)+((-1)*z.x18+z.x19)≤0;norm_num at h;linarith only[h]
theorem gridBand791126 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791126 z:=by
 rcases (band.grid79 (by decide) (by decide) 1).2 with h|h
 ·left;change (-512)+(z.cr)≤0;norm_num at h;linarith only[h]
 right;change (1024)+((-1)*z.cr)≤0;norm_num at h;linarith only[h]
theorem gridBand791129 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791129 z:=by
 rcases (band.grid79 (by decide) (by decide) 2).2 with h|h
 ·left;change (-1024)+(z.cr)≤0;norm_num at h;linarith only[h]
 right;change (1536)+((-1)*z.cr)≤0;norm_num at h;linarith only[h]
theorem gridBand791132 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791132 z:=by
 rcases (band.grid79 (by decide) (by decide) 4).2 with h|h
 ·left;change (-2048)+(z.cr)≤0;norm_num at h;linarith only[h]
 right;change (2560)+((-1)*z.cr)≤0;norm_num at h;linarith only[h]
theorem gridBand791135 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791135 z:=by
 rcases (band.grid79 (by decide) (by decide) 1).1 with h|h
 ·left;change (-512)+(z.x18+(-1)*z.x19)≤0;norm_num at h;linarith only[h]
 right;change (1024)+((-1)*z.x18+z.x19)≤0;norm_num at h;linarith only[h]
theorem gridBand791138 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791138 z:=by
 rcases (band.grid79 (by decide) (by decide) 2).1 with h|h
 ·left;change (-1024)+(z.x18+(-1)*z.x19)≤0;norm_num at h;linarith only[h]
 right;change (1536)+((-1)*z.x18+z.x19)≤0;norm_num at h;linarith only[h]
theorem gridBand791141 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791141 z:=by
 rcases (band.grid79 (by decide) (by decide) 4).1 with h|h
 ·left;change (-2048)+(z.x18+(-1)*z.x19)≤0;norm_num at h;linarith only[h]
 right;change (2560)+((-1)*z.x18+z.x19)≤0;norm_num at h;linarith only[h]
theorem gridBand791144 (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791144 z:=by
 rcases (band.grid79 (by decide) (by decide) 1).2 with h|h
 ·left;change (-1024)+(z.cr)≤0;norm_num at h;linarith only[h]
 right;change (2048)+((-1)*z.cr)≤0;norm_num at h;linarith only[h]
theorem gridBand791147 (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791147 z:=by
 rcases (band.grid79 (by decide) (by decide) 1).1 with h|h
 ·left;change (-1024)+(z.x18+(-1)*z.x19)≤0;norm_num at h;linarith only[h]
 right;change (2048)+((-1)*z.x18+z.x19)≤0;norm_num at h;linarith only[h]
theorem gridBand791150 (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791150 z:=by
 rcases (band.grid79 (by decide) (by decide) 3).1 with h|h
 ·left;change (-3072)+(z.x18+(-1)*z.x19)≤0;norm_num at h;linarith only[h]
 right;change (4096)+((-1)*z.x18+z.x19)≤0;norm_num at h;linarith only[h]
theorem gridBand791153 (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791153 z:=by
 rcases (band.grid79 (by decide) (by decide) 0).1 with h|h
 ·left;change z.x18+(-1)*z.x19≤0;norm_num at h;linarith only[h]
 right;change (2048)+((-1)*z.x18+z.x19)≤0;norm_num at h;linarith only[h]
theorem atom790117 (z:Site74) (hb:0≤z.back) (hn:0≤z.x4) (hm:0≤z.x5) (hv:0≤z.x6) (h:0<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back∧(16500<z.x4+z.x5+z.x6∨237000000+90*z.back<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6)∨283000000<346204128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6-ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back+8000*(z.x4+z.x5+z.x6))):F790117 z:=by
 change ((-349088473040)+(24642*z.back+(1111110*z.x1+(1163326*z.x4+(1201735*z.x5+(-1393865)*z.x6)))))<0
 have k: -3121345040+11110*z.x1+4642*z.back-255310*z.x4-186901*z.x5-32751*z.x6 ≤ ucl.unit76 z.x1 z.x4 z.x5 z.x6 z.back :=
  le_trans (le_max_right _ _) (le_max_right _ _)
 obtain ⟨e,b|b|b⟩:=h <;> linarith only [e,b,k,hb,hn,hm,hv]
theorem bandU791329 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791329 z:=by
 rcases (band.uv79x128 rfl 6 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact ⟨by change z.x18+((-1)*z.x19)≤0;norm_num at h;linarith only[h],by change (-3072)+(z.x15+((-2)*z.x19))≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (3584)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-105)*z.x15+((210)*z.x19)))≤0;norm_num at h;linarith only[h]
theorem bandU791334 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791334 z:=by
 rcases (band.uv79x128 rfl 7 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact ⟨by change z.x18+((-1)*z.x19)≤0;norm_num at h;linarith only[h],by change (-3584)+(z.x15+((-2)*z.x19))≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (4096)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-112)*z.x15+((224)*z.x19)))≤0;norm_num at h;linarith only[h]
theorem bandU791339 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791339 z:=by
 rcases (band.uv79x128 rfl 8 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact ⟨by change z.x18+((-1)*z.x19)≤0;norm_num at h;linarith only[h],by change (-4096)+(z.x15+((-2)*z.x19))≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (4608)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-119)*z.x15+((238)*z.x19)))≤0;norm_num at h;linarith only[h]
theorem bandU791349 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791349 z:=by
 rcases (band.uv79x128 rfl 10 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact ⟨by change z.x18+((-1)*z.x19)≤0;norm_num at h;linarith only[h],by change (-5120)+(z.x15+((-2)*z.x19))≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (5632)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-133)*z.x15+((266)*z.x19)))≤0;norm_num at h;linarith only[h]
theorem bandU791354 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791354 z:=by
 rcases (band.uv79x128 rfl 11 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact ⟨by change z.x18+((-1)*z.x19)≤0;norm_num at h;linarith only[h],by change (-5632)+(z.x15+((-2)*z.x19))≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (6144)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-140)*z.x15+((280)*z.x19)))≤0;norm_num at h;linarith only[h]
theorem bandU791414 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791414 z:=by
 rcases (band.uv79x256 rfl 7 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact ⟨by change z.x18+((-1)*z.x19)≤0;norm_num at h;linarith only[h],by change (-7168)+(z.x15+((-2)*z.x19))≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (8192)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;change (-30783)+((1023)*z.joint+((-168)*z.x15+((336)*z.x19)))≤0;norm_num at h;linarith only[h]
theorem bandU791444 (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791444 z:=by
 rcases (band.uv79x512 rfl 2 (by decide)) with ⟨h,g⟩|h|h
 ·left;exact ⟨by change z.x18+((-1)*z.x19)≤0;norm_num at h;linarith only[h],by change (-4096)+(z.x15+((-2)*z.x19))≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (6144)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;change (-31807)+((2047)*z.joint+((-125)*z.x15+((250)*z.x19)))≤0;norm_num at h;linarith only[h]
theorem shapeU791744 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791744 z:=by
 rcases (band.uv79x128 rfl 5 (by decide)).2 with ⟨h,g⟩|h|⟨h,g,w⟩
 ·left;exact ⟨by change (-2560)+(z.x15+((-2)*z.x19))≤0;norm_num at h;linarith only[h],by change (-1024)+(z.x18+((-1)*z.x19))≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (3072)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;exact ⟨by change (1280)+((-1)*z.x18+(z.x19))≤0;norm_num at h;linarith only[h],by change (2816)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at g;linarith only[g],by change (-2816)+(z.x15+((-2)*z.x19))≤0;norm_num at w;linarith only[w]⟩
theorem shapeU791835 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F791835 z:=by
 rcases (band.uv79x256 rfl 1 (by decide)).2 with ⟨h,g⟩|h|⟨h,g,w⟩
 ·left;exact ⟨by change (-1024)+(z.x15+((-2)*z.x19))≤0;norm_num at h;linarith only[h],by change z.x18+((-1)*z.x19)≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (2048)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;exact ⟨by change (512)+((-1)*z.x18+(z.x19))≤0;norm_num at h;linarith only[h],by change (1536)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at g;linarith only[g],by change (-1536)+(z.x15+((-2)*z.x19))≤0;norm_num at w;linarith only[w]⟩
theorem zero792159 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F792159 z:=by
 rcases band.zero128x79 rfl with h|h|h|⟨h,g,w,t⟩|⟨h,g,w,t⟩|⟨h,g,w,t⟩
 ·left;change (-2816)+(z.x15+((-2)*z.x19))≤0;linarith only[h]
 ·right;left;change (4352)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;left;change (256)+((-1)*z.x18+(z.x19))≤0;linarith only[h]
 ·right;right;right;left;exact ⟨by change (-570)+(z.joint)≤0;linarith only[h],by change (-3072)+(z.x15+((-2)*z.x19))≤0;linarith only[g],by change (3072)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[w],by change z.x18+((-1)*z.x19)≤0;linarith only[t]⟩
 ·right;right;right;right;left;exact ⟨by change (-596)+(z.joint)≤0;linarith only[h],by change (-3584)+(z.x15+((-2)*z.x19))≤0;linarith only[g],by change (3584)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[w],by change z.x18+((-1)*z.x19)≤0;linarith only[t]⟩
 ·right;right;right;right;right;exact ⟨by change (-1084)+(z.joint)≤0;linarith only[h],by change (-4096)+(z.x15+((-2)*z.x19))≤0;linarith only[g],by change (4096)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[w],by change z.x18+((-1)*z.x19)≤0;linarith only[t]⟩
theorem cut128x792629 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F792629 z:=by
 rcases band.cube6144x79 rfl with h|h|h|h
 ·left;change (-5888)+(z.x15+((-2)*z.x19))≤0;linarith only[h]
 ·right;left;change (6400)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;left;change (256)+((-1)*z.x18+(z.x19))≤0;linarith only[h]
 ·right;right;right;change (-1298)+(z.joint)≤0;linarith only[h]
theorem cut128x792829 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F792829 z:=by
 rcases (band.uv79x128 rfl 12 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact ⟨by change z.x18+((-1)*z.x19)≤0;linarith only[h],by change (-6144)+(z.x15+((-2)*z.x19))≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (6656)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-147)*z.x15+((294)*z.x19)))≤0;norm_num at h;linarith only[h]
theorem cut128x792839 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F792839 z:=by
 rcases (band.uv79x128 rfl 13 (by decide)).1 with ⟨h,g⟩|h|h
 ·left;exact ⟨by change z.x18+((-1)*z.x19)≤0;linarith only[h],by change (-6656)+(z.x15+((-2)*z.x19))≤0;norm_num at g;linarith only[g]⟩
 ·right;left;change (7168)+((-1)*z.x15+((2)*z.x19))≤0;norm_num at h;linarith only[h]
 ·right;right;change (-28735)+((511)*z.joint+((-154)*z.x15+((308)*z.x19)))≤0;norm_num at h;linarith only[h]
theorem rect795009 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F795009 z:=by
 rcases band.rect64x79 rfl with h|h|h|h|⟨h,g⟩
 ·left;change (-2047)+(z.x15+((-2)*z.x18))≤0;linarith only[h]
 ·right;left;change (2049)+((-1)*z.x15+((2)*z.x18))≤0;linarith only[h]
 ·right;right;left;change (12544)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;right;left;change (-83967)+((38)*z.joint+((-3)*z.x15+((6)*z.x19)))≤0;linarith only[h]
 ·right;right;right;right;exact ⟨by change (8448)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h],by change (-92159)+((38)*z.joint+((-3)*z.x15+((6)*z.x19)))≤0;linarith only[g]⟩
theorem rebate462x79 (z:Site74)
 (cap:2*z.sr+2560≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))) : F793462 z:=by
 change (2560+(2*z.sr+((-5)*z.x15+((-4)*z.x18+14*z.x19))))≤0
 linarith only[cap]
theorem cash796612 (z:Site74)
 (cap:2*z.sr+1280≤28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))) : F796612 z:=by
 change (1280+(2*z.sr+((-5)*z.x15+((-4)*z.x18+14*z.x19))))≤0
 linarith only[cap]
theorem cash796621 (z:Site74)
 (cap:2*z.sr+2560≤36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))) : F796621 z:=by
 change (2560+(2*z.sr+((-5)*z.x15+((-8)*z.x18+18*z.x19))))≤0
 linarith only[cap]
theorem gridBand793612 (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F793612 z:=by
 rcases (band.topGrid79 rfl 0).1 with h|h
 ·left;change z.x18+(-1)*z.x19≤0;norm_num at h;linarith only[h]
 right;change (4096)+((-1)*z.x18+z.x19)≤0;norm_num at h;linarith only[h]
theorem gridBand793618 (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F793618 z:=by
 rcases (band.topGrid79 rfl 0).2.2 with h|h
 ·left;change z.cr≤0;norm_num at h;linarith only[h]
 right;change (4096)+((-1)*z.cr)≤0;norm_num at h;linarith only[h]
theorem gridBand793624 (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F793624 z:=by
 rcases (band.topGrid79 rfl 3).2.1 with h|h
 ·left;change (-12288)+(z.x15+(-2)*z.x19)≤0;norm_num at h;linarith only[h]
 right;change (16384)+((-1)*z.x15+2*z.x19)≤0;norm_num at h;linarith only[h]
theorem rect79x793404 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F793404 z:=by
 rcases band.pair128x79 rfl with h|h|h|h
 ·left;change z.x15+((-2)*z.x18)≤0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x18+((512)))≤0;linarith only[h]
 ·right;right;left;change (-1)*z.x15+((2)*z.x19+((8448)))≤0;linarith only[h]
 ·right;right;right;change (152)*z.joint+((-15)*z.x15+((30)*z.x19+((-86271))))≤0;linarith only[h]
theorem rect79x793414 (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F793414 z:=by
 rcases band.pair32x79 rfl with h|h|h|h
 ·left;change z.x15+((-2)*z.x18+((-960)))≤0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x18+((1088)))≤0;linarith only[h]
 ·right;right;left;change (-1)*z.x15+((2)*z.x19+((19520)))≤0;linarith only[h]
 ·right;right;right;change (68)*z.joint+((-15)*z.x15+((30)*z.x19+((-148479))))≤0;linarith only[h]
theorem wide795039 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F795039 z:=by
 rcases band.wide64x79 rfl with h|h|h|h|h|⟨e,f,g,h⟩
 ·left;change (-8192)+(z.x15+((-2)*z.x18))≤0;linarith only[h]
 ·right;left;change (16128)+((-1)*z.x15+((2)*z.x18))≤0;linarith only[h]
 ·right;right;left;change (-10752)+(z.x15+((-2)*z.x19))≤0;linarith only[h]
 ·right;right;right;left;change (18688)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;right;right;left;change (3)*z.joint+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;right;right;right;exact ⟨by change (-12288)+(z.x15+((-2)*z.x18))≤0;linarith only[e],by change (12288)+((-1)*z.x15+((2)*z.x18))≤0;linarith only[f],by change (-15872)+(z.x15+((-2)*z.x19))≤0;linarith only[g],by change (-86015)+((19)*z.joint+((-1)*z.x15+((2)*z.x19)))≤0;linarith only[h]⟩
theorem hasse794264 (z:Site74)
 (cap:paidCut79 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14) z.sr z.mix)
 (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F794264 z:=by
 unfold paidCut79 at cap
 rw[max_eq_left e.le] at cap
 rcases cap with ⟨a,b⟩|⟨a,b⟩
 ·left
  change (4)*z.sr+((-84)*z.x18+((84)*z.x19))≤0 ∧ (2)*z.mix+((-14)*z.x18+((14)*z.x19))≤0
  constructor
  ·linarith only[a]
  ·linarith only[b]
 right
 change (4)*z.sr+((-42)*z.x18+((84)*z.x19+((-21)*z.x15+((5376)))))≤0 ∧ (2)*z.mix+((-4)*z.x18+((14)*z.x19+((-5)*z.x15+((1280)))))≤0
 norm_num at a b
 constructor
 ·linarith only[a]
 ·linarith only[b]
theorem hasse794304 (z:Site74)
 (cap:paidCut79 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14) z.sr z.mix)
 (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):F794304 z:=by
 unfold paidCut79 at cap
 rw[max_eq_left e.le] at cap
 rcases cap with ⟨a,b⟩|⟨a,b⟩
 ·left
  change (4)*z.sr+((-84)*z.x18+((84)*z.x19))≤0 ∧ (2)*z.mix+((-14)*z.x18+((14)*z.x19))≤0
  constructor
  ·linarith only[a]
  ·linarith only[b]
 right
 change (4)*z.sr+((-42)*z.x18+((84)*z.x19+((-21)*z.x15+((10752)))))≤0 ∧ (2)*z.mix+((-4)*z.x18+((14)*z.x19+((-5)*z.x15+((2560)))))≤0
 norm_num at a b
 constructor
 ·linarith only[a]
 ·linarith only[b]
theorem cube795019 (z:Site74) (cuts:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash) : F795019 z:=by
 rcases cuts.2.2.2.1 with h|h|h|h|h|⟨h,g⟩
 ·left;change (-4095)+(z.x15+((-2)*z.x18))≤0;linarith only[h]
 ·right;left;change (4097)+((-1)*z.x15+((2)*z.x18))≤0;linarith only[h]
 ·right;right;left;change (9216)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;right;left;change (2048)+((-1)*z.cash)≤0;linarith only[h]
 ·right;right;right;right;left;change (-1000)+((100)*z.joint+((-37)*z.x15+((74)*z.x19)))≤0;linarith only[h]
 ·right;right;right;right;right;exact ⟨by change (1024)+((-1)*z.cash)≤0;linarith only[h],by change (-81919)+((37)*z.joint+((-3)*z.x15+((6)*z.x19)))≤0;linarith only[g]⟩
theorem tri795029 (z:Site74) (cuts:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash) : F795029 z:=by
 rcases cuts.2.2.1.2 with h|h|h|h|h
 ·left;change (-8191)+(z.x15+((-2)*z.x18))≤0;linarith only[h]
 ·right;left;change (8193)+((-1)*z.x15+((2)*z.x18))≤0;linarith only[h]
 ·right;right;left;change (19712)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;right;left;change (4096)+((-1)*z.cash)≤0;linarith only[h]
 ·right;right;right;right;change (-1023)+((256)*z.joint+((-84)*z.x15+((168)*z.x19)))≤0;linarith only[h]
theorem rect79x794504 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F794504 z:=by
 rcases band.quadGap128x79 rfl with h|h|h
 ·left;change (-1)*z.x15+((2)*z.x18+((2048)))≤0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x19+((8448)))≤0;linarith only[h]
 ·right;right;change (59)*z.joint+((-3)*z.x15+((6)*z.x19+((-74751))))≤0;linarith only[h]
theorem sq795049 (z:Site74) (cuts:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash) : F795049 z:=by
 rcases cuts.2.2.2.2.1 with h|h|h|h
 ·left;change (-16383)+(z.x15+((-2)*z.x18))≤0;linarith only[h]
 ·right;left;change (18688)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;left;change (4096)+((-1)*z.cash)≤0;linarith only[h]
 ·right;right;right;change (3)*z.joint+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
theorem deep794564 (z:Site74)
 (fee:deepFee79 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.sr z.mix):F794564 z:=by
 unfold deepFee79 at fee
 rcases fee with a|a|a|⟨a,b,c,d⟩|⟨a,b,c,d⟩
 ·left;change (-1)*z.x15+((2)*z.x18+((4608)))≤0;linarith only[a]
 ·right;left;change (-1)*z.x15+((2)*z.x19+((8448)))≤0;linarith only[a]
 ·right;right;left;change (76)*z.joint+((-6)*z.x15+((12)*z.x19+((-108543))))≤0;linarith only[a]
 ·right;right;right;left
  change z.x15+((-2)*z.x18+((-2048)))≤0 ∧ (-1)*z.x15+((2)*z.x18+((2048)))≤0 ∧ (4)*z.sr+((-21)*z.x15+((-42)*z.x18+((84)*z.x19+((43008)))))≤0 ∧ (2)*z.mix+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((10240)))))≤0
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[a]
  ·linarith only[b]
  ·linarith only[c]
  ·linarith only[d]
 ·right;right;right;right
  change z.x15+((-2)*z.x18+((-4096)))≤0 ∧ (-1)*z.x15+((2)*z.x18+((4096)))≤0 ∧ (4)*z.sr+((-21)*z.x15+((-42)*z.x18+((84)*z.x19+((21504)))))≤0 ∧ (2)*z.mix+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((5120)))))≤0
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[a]
  ·linarith only[b]
  ·linarith only[c]
  ·linarith only[d]
theorem half1024Top79 (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):F793482 z:=by
 rcases band.half1024x77 rfl with h|⟨h,c⟩
 ·left;change 6144+((-1)*z.x15+2*z.x19)≤0;linarith only[h]
 ·right;constructor
  ·change (-128)+z.joint≤0;linarith only[h]
  ·exact c
theorem cash796629 (z:Site74)
 (cap:ReducedCash79 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.sr) : F796629 z:=by
 obtain ⟨d,dn,pay,cuts⟩:=cap
 change (2)*z.sr+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((640)))))≤0;linarith only[dn,pay]
theorem cash796639 (z:Site74)
 (cap:ReducedCash79 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.sr) : F796639 z:=by
 obtain ⟨d,dn,pay,cuts⟩:=cap
 rcases cuts.2.2.2.1 with h|h|h|h|h|⟨h,g⟩
 ·left;change z.x15+((-2)*z.x18+((-4095)))≤0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x18+((4097)))≤0;linarith only[h]
 ·right;right;left;change (-1)*z.x15+((2)*z.x19+((9216)))≤0;linarith only[h]
 ·right;right;right;left;change (2)*z.sr+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((10240)))))≤0;linarith only[h,pay]
 ·right;right;right;right;left;change (100)*z.joint+((-37)*z.x15+((74)*z.x19+((-1000))))≤0;linarith only[h]
 ·right;right;right;right;right;exact ⟨by change (2)*z.sr+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((5120)))))≤0;linarith only[h,pay],by change (37)*z.joint+((-3)*z.x15+((6)*z.x19+((-81919))))≤0;linarith only[g]⟩
theorem cash796649 (z:Site74)
 (cap:ReducedCash79 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.sr) : F796649 z:=by
 obtain ⟨d,dn,pay,cuts⟩:=cap
 rcases cuts.2.2.1.2 with h|h|h|h|h
 ·left;change z.x15+((-2)*z.x18+((-8191)))≤0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x18+((8193)))≤0;linarith only[h]
 ·right;right;left;change (-1)*z.x15+((2)*z.x19+((19712)))≤0;linarith only[h]
 ·right;right;right;left;change (2)*z.sr+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((20480)))))≤0;linarith only[h,pay]
 ·right;right;right;right;change (256)*z.joint+((-84)*z.x15+((168)*z.x19+((-1023))))≤0;linarith only[h]
theorem mid796679 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr) : F796679 z:=by
 rcases band.mid64x79 rfl with h|h|h|⟨h,g⟩
 ·left;change z.x15+((-2)*z.x18+((-4096)))≤0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x19+((8192)))≤0;linarith only[h]
 ·right;right;left;change (10)*z.joint+((-4)*z.x15+((8)*z.x19+((-1500))))≤0;linarith only[h]
 ·right;right;right;exact ⟨by change (-1)*z.x15+((2)*z.x18+((6144)))≤0;linarith only[h],by change (44)*z.joint+((-3)*z.x15+((6)*z.x19+((-100351))))≤0;linarith only[g]⟩
theorem layer795059 (z:Site74) (cuts:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash) : F795059 z:=by
 rcases cuts.2.2.2.2.2.1 with h|h|h|h
 ·left;change (4096)+((-1)*z.x15+((2)*z.x18))≤0;linarith only[h]
 ·right;left;change (12800)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;left;change (-6144)+(z.x15+((-2)*z.x19))≤0;linarith only[h]
 ·right;right;right;change (-7000)+((5)*z.joint+((-1)*z.x15+((2)*z.x19)))≤0;linarith only[h]
theorem gain795069 (z:Site74) (cuts:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash) : F795069 z:=by
 rcases cuts.2.2.1.2 with h|h|h|h|h
 ·left;change (-8191)+(z.x15+((-2)*z.x18))≤0;linarith only[h]
 ·right;left;change (8193)+((-1)*z.x15+((2)*z.x18))≤0;linarith only[h]
 ·right;right;left;change (19712)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;right;left;change (4608)+((-1)*z.cash)≤0;linarith only[h]
 ·right;right;right;right;change (-1023)+((256)*z.joint+((-84)*z.x15+((168)*z.x19)))≤0;linarith only[h]
theorem mid795079 (z:Site74) (cuts:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash) : F795079 z:=by
 rcases cuts.2.2.2.2.2.2.1 with h|h|h|h
 ·left;change (-4096)+(z.x15+((-2)*z.x18))≤0;linarith only[h]
 ·right;left;change (8192)+((-1)*z.x15+((2)*z.x18))≤0;linarith only[h]
 ·right;right;left;change (10753)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;right;change (100)*z.joint+((-39)*z.x15+((78)*z.x19))≤0;linarith only[h]
theorem sixteen795089 (z:Site74) (cuts:Cuts72 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash) : F795089 z:=by
 rcases cuts.2.2.2.2.2.2.2 with h|h|h|h|h|h
 ·left;change (-4095)+(z.x15+((-2)*z.x18))≤0;linarith only[h]
 ·right;left;change (4097)+((-1)*z.x15+((2)*z.x18))≤0;linarith only[h]
 ·right;right;left;change (16640)+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
 ·right;right;right;left;change (-9215)+(z.x15+((-2)*z.x19))≤0;linarith only[h]
 ·right;right;right;right;left;change (2048)+((-1)*z.cash)≤0;linarith only[h]
 ·right;right;right;right;right;change (3)*z.joint+((-1)*z.x15+((2)*z.x19))≤0;linarith only[h]
theorem cash796719 (z:Site74)
 (cap:ReducedCash79 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.sr) : F796719 z:=by
 obtain ⟨d,⟨dn,shift⟩,pay,cuts⟩:=cap
 rcases shift with h|h|h|h|h|h
 ·left;change z.x15+((-2)*z.x18+((-4095)))≤0;linarith only[h]
 ·right;left;change (-1)*z.x15+((2)*z.x18+((4097)))≤0;linarith only[h]
 ·right;right;left;change z.x15+((-2)*z.x19+((-4096)))≤0;linarith only[h]
 ·right;right;right;left;change (-1)*z.x15+((2)*z.x19+((9216)))≤0;linarith only[h]
 ·right;right;right;right;left;change (2)*z.sr+((-5)*z.x15+((-4)*z.x18+((14)*z.x19+((20480)))))≤0;linarith only[h,pay]
 ·right;right;right;right;right;change (25)*z.joint+((-12)*z.x15+((24)*z.x19+((0))))≤0;linarith only[h]

section
open ubQ ube.ubf
private theorem short4879 {k r e w a H G c b v i p T u j:ℤ}
 (h:uba k r e w a H G c b v i p T u 0 0 0)
 (hw:w≤r+i) (hj:0≤j) (sep:k-r+w≤0∨2048≤2*(k-r+w)):
 0≤5*i-4*(k-r+w)+5*r-2*(a-a%2)+10*c+10*j+p+6*T-u:=by
 have bound:=h.oddLimit
 have so:=h.so
 have bi:=h.b0
 have hi:=h.q.hi
 have hv:=h.q.hv
 have he:=h.q.he
 have hr:=h.q.hr
 have hc:=h.q.hc
 have hp:=h.pay.pos
 have ht:=h.pay.pole.1
 have hu:=h.basics.2.2.2.1
 have floorP:=h.pay.floor
 have ash:a-a%2≤a:=by omega
 rcases sep with left|right
 ·omega
 have t:3*w≤2*(k-r+w)+2*r+3*i:=by omega
 omega
private theorem evenRule4879 : EvenRules53 2048 ⟨5,5,0,-4,9,0,-4,-2,10,10,1,10,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev _ z gap
  have eq:2048≤H:=by simpa [ubJ] using lev
  change k-r+w=0 ∨ H≤2*(k-r+w) ∨ 2*(k-r+w)≤ -H at gap
  have aux:=short4879 (j:=0) h z.hw (by omega) (by omega)
  simp only [Line53.price,Line53.val,mul_zero,zero_mul]
  linarith only [aux]
 ·intro k r e w a H G c b v i p T u h lev dvd _ _ hw
  have eq:2048≤H:=by simpa [ubJ] using lev
  obtain ⟨q,hq⟩:=dvd
  have sep:k-r+w≤0∨2048≤2*(k-r+w):=by
   rcases le_or_gt q 0 with nq|pq
   ·have :=mul_nonpos_of_nonneg_of_nonpos (show 0≤H by omega) nq
    omega
   have :=mul_le_mul_of_nonneg_left (show 1≤q by omega) (show 0≤H by omega)
   omega
  have aux:=short4879 h hw h.q.he.1 sep
  simp only [Line53.price,Line53.val,mul_zero,zero_mul]
  linarith only [aux]
 ·intro k r e w a H G c b v i p T u h lev dvd high
  have eq:2048≤H:=by simpa [ubJ] using lev
  have so:=h.so
  have bi:=h.b0
  have hi:=h.q.hi
  have hv:=h.q.hv
  have he:=h.q.he
  have hr:=h.q.hr
  have hc:=h.q.hc
  have ha:=h.q.ha
  have hp:=h.pay.pos
  have ht:=h.pay.pole.1
  have hu0:=h.basics.2.1
  have hu:=h.basics.2.2.2.1
  have floorP:=h.pay.floor
  have ash:a-a%2≤a:=by omega
  have src:=high.src
  have g:=high.hi
  have hw:=high.hw
  have eqw:=high.eq
  have hw2:=high.w2
  have hw5:=high.w5
  have aux:0≤5*i-4*(k-r+w)+5*r-2*(a-a%2)+10*c+10*e+p+6*T-u:=by
   by_cases low:k-r+w≤G
   ·omega
   by_cases far:2*G≤k-r+w
   ·omega
   by_contra bad
   have gh:G=H:=by
    obtain ⟨n,hn⟩:=h.hg
    have ph:0≤H:=by omega
    by_cases small:n≤1
    ·have :=mul_le_mul_of_nonneg_left small ph
     omega
    have bnd:=mul_le_mul_of_nonneg_left (show 2≤n by omega) ph
    have t:=mul_le_mul_of_nonneg_left (show (G/H)%2≤1 by omega) ph
    have cap:=h.hc
    omega
   have mid:2*(k-r+w)=3*G:=by
    obtain ⟨m,hm⟩:=dvd
    rcases lt_trichotomy m 3 with l|z|r0
    ·have :=mul_le_mul_of_nonneg_left (show m≤2 by omega) (show 0≤H by omega)
     omega
    ·rw[z] at hm
     omega
    have :=mul_le_mul_of_nonneg_left (show 4≤m by omega) (show 0≤H by omega)
    omega
   by_cases z:T=0
   ·obtain ⟨pay,strong,last⟩:=h.pay.litH (by omega) hw eqw z
    by_cases x:2*r-w+e-a<0
    ·by_cases y:3*e+v-2*i≤1
     ·have bound:=strong x y
      omega
     have ee:e=1:=by omega
     have ii:i=0:=by omega
     have bound:=last ee ii (by omega) (by omega)
     omega
    have mx:uct.HighLimit a w r e i v≤2*r-w+4+e-a:=
     max_le (by omega) (by omega)
    have oo:0≤(if a≠1 then (10:ℤ) else 0):=by split <;> omega
    omega
   have bound:=h.pay.fixed67 (by omega)
   omega
  simp only [Line53.price,Line53.val,mul_zero,zero_mul]
  linarith only [aux]
theorem liftEven4879 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F798048 z:=by
 have h:=pay ⟨5,5,0,-4,9,0,-4,-2,10,10,1,10,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,evenRule4879⟩⟩
 dsimp only [F798048,holds,coords,R798048,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end

section
open ubQ ube.ubf
private theorem mainSlice5879 {k r e w a b v i p:ℤ}
 (hi:0≤ i) (hb:0≤b) (hbi:b≤ i) (hv:0≤v) (he:0≤e) (he1:e≤1)
 (src:i+v≤e) (ha:0≤a) (hp:0≤p)
 (eq:w=2*32+a-r) (h2:w≤2*r+i-4*v) (h5:5*w≤4*32+4*r-2*e+5*i+2)
 (ht:k-r+w=48) (lit:uct.SH k r w a e i v p) :
 0≤130*i-17*b+30*k+50*r+30*e-50*w+3*p:=by
 obtain ⟨pay,strong,last⟩:=lit
 have good:¬(2*r-w+e-a<0∧3*e+v-2*i≤1) ∨
   5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by
  by_cases t:2*r-w+e-a<0∧3*e+v-2*i≤1
  ·exact Or.inr (strong t.1 t.2)
  exact Or.inl t
 have edge:¬(e=1∧i=0∧1<a∧2*r-w<a) ∨ 80*k+5*w+40*a≤4*p+90*r+152:=by
  by_cases t:e=1∧i=0∧1<a∧2*r-w<a
  ·exact Or.inr (last t.1 t.2.1 t.2.2.1 t.2.2.2)
  exact Or.inl t
 clear strong last
 unfold uct.HighLimit at pay
 by_cases e0:e=0
 ·have q:i=0:=by omega
  have h:v=0:=by omega
  have t:2*r-w+e-a≥0∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by omega
  clear good edge
  split at pay <;> omega
 have en:e=1:=by omega
 by_cases i0:i=0
 ·clear good
  split at pay <;> by_cases k27:k=27 <;> omega
 have h:v=0:=by omega
 clear edge
 split at pay <;> omega
private theorem evenRule5879 : EvenRules53 32 ⟨130,113,0,30,50,-80,-50,0,20,110,3,16,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev _ z gap
  have eq:H=32:=by simpa [ubJ] using lev
  change k-r+w=0 ∨ H≤2*(k-r+w) ∨ 2*(k-r+w)≤ -H at gap
  have h1:=h.bi
  have h2:=h.b0
  have h3:=h.q.hv
  have h4:=h.q.he
  have h5:=h.q.hc
  have h6:=h.q.hr
  have h7:=h.so
  have h8:=h.pay.pos
  have h9:=h.pay.pole.1
  have h10:=z.hw
  have h11:=z.gap
  have h12:=z.src
  have h13:=z.hv
  have aux:0≤130*i-17*b+30*k+50*r-80*e-50*w+20*c+3*p+16*T:=by
   by_cases hx:e=1
   ·have :=h11 hx
    omega
   omega
  simp only [Line53.price,Line53.val,mul_zero,zero_mul]
  linarith only [aux]
 ·intro k r e w a H G c b v i p T u h lev dvd _ src hw
  have eq:H=32:=by simpa [ubJ] using lev
  obtain ⟨q,hq⟩:=dvd
  rw[eq] at hq
  have h1:=h.bi
  have h2:=h.b0
  have h3:=h.q.hv
  have h4:=h.q.he
  have h5:=h.q.hc
  have h6:=h.q.hr
  have h7:=h.so
  have h8:=h.pay.pos
  have h9:=h.pay.pole.1
  have aux:0≤130*i-17*b+30*k+50*r+30*e-50*w+20*c+3*p+16*T:=by
   by_cases q0:q=0
   ·omega
   rcases lt_or_gt_of_ne q0 with hq0|hq0 <;> omega
  simp only [Line53.price,Line53.val,mul_zero,zero_mul]
  linarith only [aux]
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
  have h9:=h.pay.pole.1
  have ha:=h.q.ha
  have src:=high.src
  have g:=high.hi
  have hw:=high.hw
  have eqw:=high.eq
  have hw2:=high.w2
  have hw5:=high.w5
  have aux:0≤130*i-17*b+30*k+50*r+30*e-50*w+20*c+3*p+16*T:=by
   obtain ⟨d,hd⟩:=h.hg
   by_cases single:G=32
   ·subst single
    obtain ⟨m,hm⟩:=dvd
    by_cases mid:m=3
    ·have ms:k-r+w=48:=by omega
     by_cases z:T=0
     ·have sh:=h.pay.litH (by omega) hw eqw z
      have cut:=mainSlice5879 (by omega) h2 h1 h3.1 h4.1 h4.2 src ha h8 eqw hw2 hw5 ms sh
      omega
     have q:=h.pay.fixed67 (by omega)
     have u0:=h.basics.2.1
     omega
    have ms:m≤1∨m=2∨4≤m:=by omega
    rcases ms with _|_|_
    ·omega
    ·by_cases ii:i=0
     ·omega
     by_cases bb:b=0 <;> omega
    ·omega
   have hc:=h.hc
   have cash:64≤c ∧ G≤c+32:=by
    by_cases two:d=2
    ·have eq64:G=64:=by omega
     rw[eq64] at hc
     norm_num at hc
     omega
    have em:(G/32)%2≤1:=by omega
    omega
   clear hc
   clear dvd
   have sumG:64≤G:=by omega
   by_cases near:G=96
   ·have r64:64≤r:=by omega
    by_cases m:r=64
    ·by_cases m0:i=0 <;> omega
    omega
   have splitG:G=64∨128≤G:=by omega
   rcases splitG with g64|g128 <;> omega
  simp only [Line53.price,Line53.val,mul_zero,zero_mul]
  linarith only [aux]
theorem liftEven5879 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F798058 z:=by
 have h:=pay ⟨130,113,0,30,50,-80,-50,0,20,110,3,16,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,evenRule5879⟩⟩
 dsimp only [F798058,holds,coords,R798058,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end
end ProximityPrize.SubmissionBinaryLower.uga.Frame
