import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionQaRoot69
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGSY,jGj6,jGAjC,jGAjD,jGAjE,jGAjF,jGj7,jGAjG,jGAjH].getD i jGSY) (fun i=>[(wOK),((fun t=>jD (t%268435456) (t >>> 28))),(wGa),(wUk),(wOG),(wF0),(wJu),(waL),(wCA),(wGY),(wGo),(wH4),(wDB),(wIc),(wKE),(wCZ),(wDV),(wFQ),(wMQ),(wbG),(wGA),(wCO),(wCn),(wSf)].getD i (wOK)) (wOK) 6 4 5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionQaRoot69
section ProofsCompanionNrRoot69
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKB:=tree85 jP (fun i=>[jGj8,jGj9,jGAjI,jGAjJ,jGkA,jGkB,jGkC,jGAjK].getD i jGj8) (fun i=>[(wJ2),(wZb),(wQB),(wDS),(wHt),(wCZ),(wAd),(wC),(wHo),(wAw),(wE),(wMH),((fun t=>jD (t%268435456) (t >>> 28))),(wLO),(wAc),(wBD),(wZN),(wMV),(wFW),(wbj),(wUb),(wE4),(wCY),(wDR),(wLM),(wBU),(wE6),(wGR)].getD i (wJ2)) (wJ2) 6 3 5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionNrRoot69
section ProofsCompanionPaMix69
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKC:=tree85 jP (fun _=>(wAw 0)) (fun i=>[(wAw),(wEo),(wAo),(wEO),(wNW),(wC),(wDj),((fun t=>jD (t%268435456) (t >>> 28))),(wZP),(wW4),(wN6),(wN7),(wXl),(wB2),(wZC),(wZB),(wUg),(wFs),(wEg),(wD7),(wWi),(wOJ),(wDN),(kP 12 5)].getD i (wAw)) (wAw) 6 1 5
set_option maxHeartbeats 14000000 in
private theorem uDrR {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rU rH fee:ℤ}
 (a4:0<= i)
 (a2:0<= -i+e)
 (t:0<= H)
 (b0:0<= 1-i-H)
 (S:0<= a)
 (E:0<= a-z)
 (f2:0<= z)
 (c2:0<= 1-z)
 (h0:0<= m)
 (g7:bZAT o g m)
 (W:0<= k+2*i-m)
 (U:0<= -2*d+o)
 (c3:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (I:0<= yy)
 (c1:0<= -l+2*s-o)
 (B:0<= -d+o-z+i)
 (n:0<= k+3*i+T)
 (f5:bZm l i m)
 (r:bZq k a R H xr)
 (f9:bZj k a R H xr)
 (y:bZl l a o R g yr)
 (d5:bZh l a o R g yr)
 (c4:bZAs a o R T g uu)
 (u:bZBJ a o R T g uu)
 (K:0<= a-o-yy+R-g+zz)
 (a5:bZF3 a o yy R g zz)
 (f4:bZ9 xr yr)
 (A:0<= -xr)
 (rowX63:bZC4 uu zz yr)
 (e4:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (j8:bZBE k s a d o z i b)
 (d6:0<= 6*k+3*a-z+20*i-2*b+4*v)
 (h6:bZKZ k l s a o z i b v)
 (c9:bZOi k a d z i b v)
 (a8:bZIF k a z i b H v)
 (g3:0<= 1-rA)
 (e1:bZQZ R T v rA)
 (l4:0<= rB)
 (b3:0<= 1-rB)
 (f7:0<= rC)
 (e9:0<= 1-rC)
 (b4:bZH g)
 (j9:bZCd xr rC)
 (m6:bZJZ k z rC)
 (c8:bZKH R T rA)
 (d7:bZH z)
 (k8:bZHm k z rC)
 (l0:bZM0 l a T rB)
 (ucr:bZR e g o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ukV:bZJ6 m k i b)
 (u5E:bZn yy)
 (uj7:bZM5 R T rU rH)
 (uxC:bZNK xr rB rU)
 (uzD:bZKw g xr uu rU)
 (plusintI:bZBZ i)
 (plusm2:0<= fee+rC+yr)
 (plusm4:0<= fee+rH\/0<= fee-uu+yr+rA)
 (plusrH:bZEp rH)
 (plusrU:bZEp rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 exact IntSum67.sumFalse
  (jYK k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rU rH fee)
   jFGX
  (bKC 0x2c60e58a50b189d0e58fe07dfeac9eb2747d392fba150de2693a0e88612d984e9170ce27f4e4b2b8563281678716f8cb72f902748831014a8f0e2cce27a74cb0c061e140fe4b9b1d11dc1579fdfe331fe02bee1b923480a47595b89f3be96c5b6b11c07f1f4163c041504c473fbd018901e83c6162640671861fe5402354404614e50b31d95a13713f40768fb9c824a41a1186406163e02caa282c1f985d4eabf3f2faa432483c8953b89ff368374a033615a1e1b058f8061a898787ef2f6c21c243d4c0096677061813c6aa14871610a5014009be290e0b257f7713fa1e6e41d70fb9f21fc136bf8241f011e9cdb864380ea890f21a0b21c82a4c8b89f93a7c541487705cf8748e40c47fe83cc3698ff0992204a6b8831859098613c72ad0b713f40e7304c321a720e521651fe163e0288a2a2b1ff05e53ca958b634c2e85f0ae15819b8be0540893a7713ff8f2b26809d8367fde0814e685a269e2b0cb3e291a3b4e83a2b865b389e22c0dc4ff5571fc3d6f40f3e0208a28219fbc2710bde5607fec1816e5d8a6390ee088620918f45d5713f73d3ca5e3b060f87e8f8050c90d40497faad69a3d012f31e80c962526834441330d568b0c4bce17e9cbde00b7c349f6c6a80b7c2034f0921036108508c908640c328636713e13d27201380b02bf0f65f19605bd0273d1062029504184810e638e17a72e0b0c0afc2f8fe959e5e16097d4a24c0893b0aa0c81903b0760442c0930bddc4febcff17e154ddbc0f21f70a08be8408265c5a4585a0e8720e3874e17f2e5970fad2fe060ff6860baa4e9f0ac2f0ac2907c2f028081a82c70dcb85ff8fe2d4864ddef03977ec305d5274f856178561483e17814040d4163b89ff83725f124c1530f781cbbe2e1004b90d1c157d626d345090603fe095a4e507b1a5a279e9e5f8e27c835824ec35d4ed26b10b1e024c82a2a1faa039ca204dd745bab48012bca605b86d9ab348a76713d63459ac2b244eb32f42f603796e07b898deeb81bc18f0265c157e71c2164880a120cd9ed6e5c31c841630ce8c25ef7c1385fef8ad6e37d72d48e164ce3858f8b0cff82d8518157a2e37ce7920d2fd27c314047cfad00460e50e2770bffd36c2fc780f7d28b81df7e075e024e82c2c1f88848e0abf105039c102f10501a05402514c8b43831f4e17e8efc8e82620c59883103af88ebf6b41684d4a624c4d85513a074290333074ae85c30cbdc2ffa3cbcf83baf03a57d828422abcd1f089840b60c20b08724186243072838db89fe11f48f200ce04b330bc1113de13885e0bfec18167ebb14c721dc1d0f4570543d51f9c2fdcf2b89784bc2b7c3f47750c983ac0e3c546041932fd9e4d26651b0af9cd43ac3d62a01604ce8ce17facb269a306af0168414144feb510206757f07b00f376d8a906d0b00497bc959a57722732bd960e6014c95c8598f64ec095c0739ba074b94c4899d3f4afa95c9a381bf1249f06a8f3e9559d022025828c28a3399e7a43da8901bf09c7cd0f68f45188b1da0342103901a5342c30dc72bf71101ccd684d6c3517ad5172840a1800b6100e74bea47642b60f07987c7202f44f39318144a1907018166363a3f363602779fd8600e47)
  (_zz8 (_zz8 a4 a2 t b0 S E f2 c2) (_zz8 h0 g7 W U c3 q I c1) (_zz8 B n f5 r f9 y d5 c4) (_zz8 u K a5 f4 A rowX63 e4 j) (_zz8 j8 d6 h6 c9 a8 g3 e1 l4) (_zz8 b3 f7 e9 b4 j9 m6 c8 d7) (_zz8 k8 l0 ucr ub3 ubn ubd ukV u5E) (_zz8 uj7 uxC uzD plusintI plusm2 plusm4 plusrH ⟨plusrU,bad62⟩))
  (by decide +kernel)
private def bKD:=tree85 jP (fun i=>[jGAjN,jGSZ,jGAjL,jGAjM].getD i jGAjN) (fun i=>[(wDD),(wXG),(wRm),(wB0),(wDB),(wEF),(wIY),(wLQ),(wMx),(wSH),(wC),(wBz),(wMG),((fun t=>jD (t%268435456) (t >>> 28))),(wA),(wDq),(wFR)].getD i (wDD)) (wDD) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDrS {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rC rU fee:ℤ}
 (a4:0<= i)
 (a2:0<= -i+e)
 (t:0<= H)
 (b0:0<= 1-i-H)
 (S:0<= a)
 (E:0<= a-z)
 (f2:0<= z)
 (c2:0<= 1-z)
 (h0:0<= m)
 (g7:bZAT o g m)
 (W:0<= k+2*i-m)
 (U:0<= -2*d+o)
 (c3:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (I:0<= yy)
 (c1:0<= -l+2*s-o)
 (B:0<= -d+o-z+i)
 (n:0<= k+3*i+T)
 (f5:bZm l i m)
 (r:bZq k a R H xr)
 (f9:bZj k a R H xr)
 (y:bZl l a o R g yr)
 (d5:bZh l a o R g yr)
 (c4:bZAs a o R T g uu)
 (u:bZBJ a o R T g uu)
 (K:0<= a-o-yy+R-g+zz)
 (f4:bZ9 xr yr)
 (A:0<= -yr)
 (e4:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (j8:bZBE k s a d o z i b)
 (h6:bZKZ k l s a o z i b v)
 (c9:bZOi k a d z i b v)
 (a8:bZIF k a z i b H v)
 (g3:0<= 1-rA)
 (e1:bZQZ R T v rA)
 (e9:0<= 1-rC)
 (b4:bZH g)
 (j9:bZCd xr rC)
 (m6:bZJZ k z rC)
 (c8:bZKH R T rA)
 (d7:bZH z)
 (k8:bZHm k z rC)
 (ucr:bZR e g o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ukV:bZJ6 m k i b)
 (u8A:bZZ g)
 (uzD:bZKw g xr uu rU)
 (plusintI:bZBZ i)
 (plusm2:0<= fee+rC+yr)
 (plusrU:bZEp rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 exact IntSum67.sumFalse
  (jYA k l s a d o z i b yy R H T v g e m xr yr uu zz rA rC rU fee)
   jFGY
  (bKD 0xb95aa38187962c00138789948780961313a7e99b6f01cf09cdef52c030f2f47370f1f0323e6800d85b9d1fe1844ce039e14c3d6e13ea904cc8b84ba11a07490b16f3a3ec0440d950202af0b9fe542542b00ceec4fb00472d2ba2632b95674bc05b13025e014471e14b78c3ca50cdc3d041c6020b05b9d2fa054c81014f84e6f3213ad821d811a899d2f28461c09bc1c6768a50572a6b21b078c414030290c1a16e74be881b1d3db4162f8e0142b42e012aee26547943e5b92b10f601d82048bcb0e0626042188dbf00c60c0c053aac363268e8fc9a3474631a70301cf1453f5a2d46876ed88a001b62697e1d80204a67c663a3f31b47b4ec3b01af0cc9e69084fc7216382482a8aa74fca85c80e783e8f80c78077edc79f068fb4019821dcc1cffc7808fe039c2a3f9c343b704a006c3b4041b0a4690946a1618b59cffb8724d85804fe1a13e2a99061ee66e1e820e30100a482dce7faa7c64080a7c2737954260a15c1600800458d60284a61a1a15862747e72ac2b02d0be0605ed15a1dbba218d65681a2107206a9a2c31b8e8fdc681cd2d0b406bc3327185dcfc1cf63b0191b9a008a9c502dce7fc1372b82c3e8b01cf0cc7e84e29f021d704d5b35c2530193108f32db99b9d1fd9ce1782e5380475c0738782e3705e237c0ef9ae3d8cc5a67bc36957088153edb19c764bc0ba1fbca62b821503d952f095e25078c0e0e5c20780eedbf13c00431c67fd6397c8728aa1103b871fe2b515d17073a1ce5d113eb300ae40e0738a80e37)
  (_zz8 (_zz6 a4 a2 t b0 S E) (_zz7 f2 c2 h0 g7 W U c3) (_zz7 q I c1 B n f5 r) (_zz7 f9 y d5 c4 u K f4) (_zz6 A e4 j j8 h6 c9) (_zz7 a8 g3 e1 e9 b4 j9 m6) (_zz7 c8 d7 k8 ucr ub3 ubn ubd) (_zz7 ukV u8A uzD plusintI plusm2 plusrU bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDrT {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rU rH fee:ℤ}
 (a4:0<= i)
 (a2:0<= -i+e)
 (t:0<= H)
 (b0:0<= 1-i-H)
 (S:0<= a)
 (E:0<= a-z)
 (f2:0<= z)
 (c2:0<= 1-z)
 (h0:0<= m)
 (g7:bZAT o g m)
 (W:0<= k+2*i-m)
 (U:0<= -2*d+o)
 (c3:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (I:0<= yy)
 (c1:0<= -l+2*s-o)
 (B:0<= -d+o-z+i)
 (n:0<= k+3*i+T)
 (f5:bZm l i m)
 (r:bZq k a R H xr)
 (f9:bZj k a R H xr)
 (y:bZl l a o R g yr)
 (d5:bZh l a o R g yr)
 (c4:bZAs a o R T g uu)
 (u:bZBJ a o R T g uu)
 (K:0<= a-o-yy+R-g+zz)
 (a5:bZF3 a o yy R g zz)
 (f4:bZ9 xr yr)
 (A:bZAC xr yr)
 (rowX63:bZC4 uu zz yr)
 (e4:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (j8:bZBE k s a d o z i b)
 (d6:0<= 6*k+3*a-z+20*i-2*b+4*v)
 (h6:bZKZ k l s a o z i b v)
 (c9:bZOi k a d z i b v)
 (a8:bZIF k a z i b H v)
 (g3:0<= 1-rA)
 (e1:bZQZ R T v rA)
 (l4:0<= rB)
 (b3:0<= 1-rB)
 (f7:0<= rC)
 (e9:0<= 1-rC)
 (b4:bZH g)
 (j9:bZCd xr rC)
 (m6:bZJZ k z rC)
 (c8:bZKH R T rA)
 (d7:bZH z)
 (k8:bZHm k z rC)
 (l0:bZM0 l a T rB)
 (ucr:bZR e g o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ukV:bZJ6 m k i b)
 (u5E:bZn yy)
 (u8A:bZZ g)
 (uj7:bZM5 R T rU rH)
 (uxC:bZNK xr rB rU)
 (uzD:bZKw g xr uu rU)
 (plusintI:bZBZ i)
 (plusm2:0<= fee+rC+yr)
 (plusm4:0<= fee+rH\/0<= fee-uu+yr+rA)
 (plusrH:bZEp rH)
 (plusrU:bZEp rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 rcases A with A|A
 .exact uDrR a4 a2 t b0 S E f2 c2 h0 g7 W U c3 q I c1 B n f5 r f9 y d5 c4 u K a5 f4 A rowX63 e4 j j8 d6 h6 c9 a8 g3 e1 l4 b3 f7 e9 b4 j9 m6 c8 d7 k8 l0 ucr ub3 ubn ubd ukV u5E uj7 uxC uzD plusintI plusm2 plusm4 plusrH plusrU bad62
 .exact uDrS a4 a2 t b0 S E f2 c2 h0 g7 W U c3 q I c1 B n f5 r f9 y d5 c4 u K f4 A e4 j j8 h6 c9 a8 g3 e1 e9 b4 j9 m6 c8 d7 k8 ucr ub3 ubn ubd ukV u8A uzD plusintI plusm2 plusrU bad62
private def bKE:=tree85 jP (fun i=>[jGkD,jGAjO].getD i jGkD) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wTe),(wC),(wG4),(wI6),(wNv),(wQj),(wB2),(wE),(wTR),(wGn),(wS8),(wNL),(wMI),(wQX),(wW),(wKp),(wGo),(wEo),(wBi),(wUm),(wN6),(wNR)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 1 5
set_option maxHeartbeats 14000000 in
private theorem uDrU {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rG rU rH fee:ℤ}
 (a4:0<= i)
 (a2:0<= -i+e)
 (t:0<= H)
 (b0:0<= 1-i-H)
 (S:0<= a)
 (E:0<= a-z)
 (f2:0<= z)
 (h0:0<= m)
 (g7:bZAT o g m)
 (W:0<= k+2*i-m)
 (U:0<= -2*d+o)
 (c3:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (f1:0<= g)
 (I:0<= yy)
 (c1:0<= -l+2*s-o)
 (B:0<= -d+o-z+i)
 (n:0<= k+3*i+T)
 (f5:bZm l i m)
 (r:bZq k a R H xr)
 (f9:bZj k a R H xr)
 (y:bZl l a o R g yr)
 (d5:bZh l a o R g yr)
 (c4:bZAs a o R T g uu)
 (u:bZBJ a o R T g uu)
 (K:0<= a-o-yy+R-g+zz)
 (a5:bZF3 a o yy R g zz)
 (f4:bZ9 xr yr)
 (A:bZAC xr yr)
 (rowX63:bZC4 uu zz yr)
 (e4:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (j8:bZBE k s a d o z i b)
 (d6:0<= 6*k+3*a-z+20*i-2*b+4*v)
 (h6:bZKZ k l s a o z i b v)
 (c9:bZOi k a d z i b v)
 (a8:bZIF k a z i b H v)
 (g3:0<= 1-rA)
 (l4:0<= rB)
 (b3:0<= 1-rB)
 (f7:0<= rC)
 (e9:0<= 1-rC)
 (b4:bZH g)
 (j9:bZCd xr rC)
 (m6:bZJZ k z rC)
 (d7:bZH z)
 (k8:bZHm k z rC)
 (l0:bZM0 l a T rB)
 (ucr:bZR e g o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ukV:bZJ6 m k i b)
 (u5E:bZn yy)
 (udT:bZDm g yy rG)
 (uj7:bZM5 R T rU rH)
 (uxC:bZNK xr rB rU)
 (uzD:bZKw g xr uu rU)
 (plusintI:bZBZ i)
 (plusm2:0<= fee-zz+yr+rG)
 (plusm4:0<= fee+rH\/0<= fee-uu+yr+rA)
 (plusrG:bZEp rG)
 (plusrH:bZEp rH)
 (plusrU:bZEp rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 exact IntSum67.sumFalse
  (jYL k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rG rU rH fee)
   jFGZ
  (bKE 0xcdb30606d5b841b62643863f8188f72d3ad09c44f113d1636205c9938b20d01a07270d49f1b9bff80b85b0ba7c9c396c1e578950895c44ae8c6010a32000524282174a066214c428613baae6ff950f2c165cfa570e55b00a43090a00f884ec218e8e66c102b13ec1ce071064859c298e1b24e5f72ffce1470aa85acfce0d36c235ba89625a2a9d920189f62a9f619a74dcefd1a541b05af80622878660ee29c528368560245ee6846217888e8c1351280cc7a38b60d419075f0f49e5b97fec1c01232492db60f2bd108b088e8c49ac4981847a38a506b0650eee1bc9cdb97fee0e206224a96ed83ea7a8f2b38a4c9d1505d0a9b930c2c71261c48088472ff8a90089e2724e06fc339fa7b8c20510004b08073a9f51bae15b07a5c64e8a8242ae461237d002168e5ff1511081cfdc06fc2b8fa42f15c024e5ca9d78b150d253397e5ca88b830f0a21f00a1821980917d11bc9b466d941027b15a58c7086305a0981a133ee5ffb1660cdf00e55110f01f636ad60d13626c097fb1ca0813d8ad2fe1ec30829467c73399fccd682c7c03954403c0770f1e27d60805259c490540883a70d4038280a21bd9cbffc288c300e64c1f80d6c3e7fe8e874211c43bda902426470ee07a0ca16e14ee1cc7d41cddc7ff10f70a4fa6e06e0d6d844671d084710ef6a4090991c3b81e83285b853b8731f5073771ffc43dc293ebb835b6105dc887b893860410509e18a71cce3fe19c51804c8370296fb9d3c1d08b0847aee0520484c8e1dc0f41942dc29dc398fa839bb8bfee0e21ee149f7adb086ce320a607e13e9561d60404fe15e0c80c81fe0da15c1ea17edc5ff306966a59254a96c222fbaa9e174b004005ac050884b20cb109c3738bf58626399008816d5f03257e5b84e07b01cbec2050c0f63e7f148b1cd0338556c147cb044fa70ff93e2cfe1dee3fabf97d8484fe106d8990e18fe0623bcbca80e7288162dd5a40095e5302dcb6ad59a453b38beb1a2cd6159a275917a17b019cb72eb81ce261fea542f0b82de44009f2f6809f6b4ea938ee9caf2ef833700c330f0cc1ff048d72ee29e120c4bf127c0c5267c4a002301ca0713b87fff87b606d837e0f007be8df835ed84d37522ec10016b0142212c4b08cb109c3738ff88d62399008b1605817c0dcbcea19307581c78a8c08326d93499946c2be9350eb0f5868058133a3387feb2c9ae8c0b7fec0e3c05a10505407521702de40125ca9d78b150d110c71a393e5cba0b82af0b49c522ec10016b0142212c4b08cb109c3738ff88d62399008b5605f0351f38a506d0ac048bbc7031d0c7c0b71e044204657752a2f8862112e49743b2379b2696c1c9e63eb7005392b9950f901be2687e3a18f816e3c088408caeea545f10c4225c92e87646f364d2d8393cc7d6e00a725732a063e06f89a1f1cb44705bc45804fa3bb1236ab6aeefc02fd989dfb5393e5f49c14fb5b036e01c86282283f23f4f02df3015ff2bacce0300b84c36501d73a393ff2d833780622088720e51)
  (_zz8 (_zz8 a4 a2 t b0 S E f2 h0) (_zz8 g7 W U c3 q f1 I c1) (_zz8 B n f5 r f9 y d5 c4) (_zz8 u K a5 f4 A rowX63 e4 j) (_zz8 j8 d6 h6 c9 a8 g3 l4 b3) (_zz8 f7 e9 b4 j9 m6 d7 k8 l0) (_zz8 ucr ub3 ubn ubd ukV u5E udT uj7) (_zz8 uxC uzD plusintI plusm2 plusm4 plusrG plusrH ⟨plusrU,bad62⟩))
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
private theorem uDrQ {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rG rU rH fee:ℤ}
 (a4:0<= i)
 (a2:0<= -i+e)
 (t:0<= H)
 (b0:0<= 1-i-H)
 (S:0<= a)
 (E:0<= a-z)
 (f2:0<= z)
 (c2:0<= 1-z)
 (h0:0<= m)
 (g7:bZAT o g m)
 (W:0<= k+2*i-m)
 (U:0<= -2*d+o)
 (c3:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (f1:0<= g)
 (I:0<= yy)
 (c1:0<= -l+2*s-o)
 (B:0<= -d+o-z+i)
 (n:0<= k+3*i+T)
 (f5:bZm l i m)
 (r:bZq k a R H xr)
 (f9:bZj k a R H xr)
 (y:bZl l a o R g yr)
 (d5:bZh l a o R g yr)
 (c4:bZAs a o R T g uu)
 (u:bZBJ a o R T g uu)
 (K:0<= a-o-yy+R-g+zz)
 (a5:bZF3 a o yy R g zz)
 (f4:bZ9 xr yr)
 (A:bZAC xr yr)
 (rowX63:bZC4 uu zz yr)
 (e4:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (j8:bZBE k s a d o z i b)
 (d6:0<= 6*k+3*a-z+20*i-2*b+4*v)
 (h6:bZKZ k l s a o z i b v)
 (c9:bZOi k a d z i b v)
 (a8:bZIF k a z i b H v)
 (g3:0<= 1-rA)
 (e1:bZQZ R T v rA)
 (l4:0<= rB)
 (b3:0<= 1-rB)
 (f7:0<= rC)
 (e9:0<= 1-rC)
 (b4:bZH g)
 (j9:bZCd xr rC)
 (m6:bZJZ k z rC)
 (c8:bZKH R T rA)
 (d7:bZH z)
 (k8:bZHm k z rC)
 (l0:bZM0 l a T rB)
 (ucr:bZR e g o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ukV:bZJ6 m k i b)
 (u5E:bZn yy)
 (u8A:bZZ g)
 (udT:bZDm g yy rG)
 (uj7:bZM5 R T rU rH)
 (uxC:bZNK xr rB rU)
 (uzD:bZKw g xr uu rU)
 (plusintI:bZBZ i)
 (plusm2:0<= fee+rC+yr\/0<= fee-zz+yr+rG)
 (plusm4:0<= fee+rH\/0<= fee-uu+yr+rA)
 (plusrG:bZEp rG)
 (plusrH:bZEp rH)
 (plusrU:0<= rU/\0<= 1-rU):
 0<=4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee:=by
 by_contra! bad62
 obtain plusm2|plusm2:=plusm2
 .exact uDrT a4 a2 t b0 S E f2 c2 h0 g7 W U c3 q I c1 B n f5 r f9 y d5 c4 u K a5 f4 A rowX63 e4 j j8 d6 h6 c9 a8 g3 e1 l4 b3 f7 e9 b4 j9 m6 c8 d7 k8 l0 ucr ub3 ubn ubd ukV u5E u8A uj7 uxC uzD plusintI plusm2 plusm4 plusrH plusrU bad62
 .exact uDrU a4 a2 t b0 S E f2 h0 g7 W U c3 q f1 I c1 B n f5 r f9 y d5 c4 u K a5 f4 A rowX63 e4 j j8 d6 h6 c9 a8 g3 l4 b3 f7 e9 b4 j9 m6 d7 k8 l0 ucr ub3 ubn ubd ukV u5E udT uj7 uxC uzD plusintI plusm2 plusm4 plusrG plusrH plusrU bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBj (r:Cell .pa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pa k l s a d o i b yy P R H T v)
 (det0:umA .pa true (k+4*H) o l a g yy R T v fee):
 0<=4*k-1*l+1*a-1*d+1*o-1*(a%2)+14*i-2*b-2*R+7*H+2*v+2*fee:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,nc⟩:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,ite_false,ite_true] at det
 obtain ⟨m₁,m₂,m₃,m₄,m₅⟩:=det
 refine uDrQ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) (rB:=((uu)%2)) (rC:=((xr)%2)) (rD:=((zz)%2)) (rE:=((yr)%2)) (rG:=((g-yy)%2)) (rU:=((xr+uu)%2)) (rH:=((xr+uu+R-T)%2)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 .clear * - r38;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - tx;omega
 .clear * - tz;omega
 .clear * - tv;omega
 .clear * - tw;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - pa;omega
 .clear * - pb;omega
 .clear * - pc;omega
 .clear * - pe;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - eu r18 r30;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r33 r3 r0 r11;omega
 .clear * - r32 r30 r18 na nb nc;omega
 .clear * - r32 r30 r18 na nb nc;omega
 .clear * - r32 r30 r18 na nb nc;omega
 .clear * - r32 r30 r18 na nb nc;omega
 .clear * - r32 r30 r18 na nb nc;omega
 .clear * - r32 r30 r18 na nb nc;omega
 .clear * - ;omega
 .clear * - m₂;omega
 .clear * - m₄;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionPaMix69
