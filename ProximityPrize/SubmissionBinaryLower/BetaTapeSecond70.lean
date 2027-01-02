import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
private def ua(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def ub(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def ui(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def uc(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
namespace m3G
def Wh:=0xa6614038702df0cc012040a81551049604780b00125605c04039101b8c9c412380c8d76d048b447d930e5e9237403883019
def Wl:=0x1687d6038706389ba012040c0f440049609aec2801254062a65b4491010e22c0123827aebae448b447d930e5c059222604886819
def Wi:=0x2d0fac387c713740e0581e880396d55e300e54e78b80391f8ed5a0e3e08f9e038e0123c6c0122cb2444c3880d19
def Wj:=0x3775c2870f50440e045f564039603933c0e45bc3e0838f2ad8380e383a6028c0824d00e2c0db67c3880119
def Wd:=0x150df00e98b38e003b359c7000ecb775c2891671c00e189708103832ce3800e7459c70038004d2e80e60467b603a216693e0e4c0db67c38a0120
def Wa:=0x1671c00ed02697403b3ddd70a2429f57038317d5900e78134ba038104d2e80e5859a4f839304d2e80e440db67c38a0120
def We:=0xe071803aaddd70a2422082880f50440e0c5f564039e0204b00e5c1671c039604d2e80e440db67c38a0120
def Wm:=0x1ea0880129c0beac8004a50264816012a03775c03897394300e178071b039f017d59001277d4110038141f9e10e507d66f0392d2c8ac0e3cdb67c038a1020
def Wf:=0x59c7000e985437c03a5ddd70a2459c7003860f50440e10b38e0039b0452f00e90970810394119ed80e9c59a4f839104d2e80e380db67c38a0123
def Wb:=0x17d5900e97775c2890f50440e10114bc03a40f50440e5059a4f839104d2e80e3c134ba038e1671c00e340db67c38a0123
def Wc:=0x59a4f83a82ce3800e9c5f56403a5ddd70a2459c7003860f50440e10134ba03960452f00e90970810394119ed80e400db67c38a0123
def Wn:=0x3dc37283a8772bd00e941154cc3897038c00e19324550384e071800e843396a0396159eb00e90050dd25049401388bb8124044906c38a0523
def Wo:=0x150df00129c04e9e4a04aa0ddd700e24059c7000486f504400e12fab2003a29d3c940e6107e784396452f000e929a48d039401fa09ec1240db67c038a1023
def Wg:=0x2ce3800e53775c2841671c00e0c3d411038117d5900e3c59c70038e119ed80e5459a4f838c04d2e80e240db67c3850113
def Wk:=0xde1f040e5b775c2840f50440e045f56403900e4cf00e38ab60e038b03a1d40e2459c7003886f0f820e180db67c3850113
end m3G
open m3G
open ProximityPrize.SubmissionBinaryLower.ar2
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private lemma ud{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(K:(2:ℤ)∣τ)
 (c:aa8 j a ρ τ y t φ)(f:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have J:=s.intt
 have mh:=s.low oQ
 have r:=s.node oQ
 obtain⟨d,Bk⟩:=s.z rfl
 have b:=c.floor.second f
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have R:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have S:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-J;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<=τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have w:0<=m:=by clear*-mn;omega
 have k:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-K;omega
 have x:0<=H+1:=by clear*-mh;omega
 have A:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have T:0<=(BG 2 τ):=by unfold BG;split_ifs<;>omega
 have U:0<=(BG 2 τ)-τ+2:=by unfold BG;split_ifs<;>omega
 have n:0<=y/\0<=1-y:=by clear*-r;split_ifs at r<;>omega
 have B:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-r;split_ifs at r<;>omega
 have C:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-Bk;omega
 have D:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-Bk;omega
 have o:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have E:0<=φ+t-2*(t/2):=by clear*-b;omega
 have G:0<=φ+1:=by clear*-b;omega
 have V:0<=(3*a+1)-(3*a+1)/\0 <=-((3*a+1)-(3*a+1)):=by omega
 have W:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have F:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have wa:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have I:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-c f ha;by_cases L:uiu a ρ τ y t
  ·have law:=(c.law L).second f
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at L
  omega
 have wb:0<=(BG 2 τ):=by have p:=s.ht;clear*-p;unfold BG;split_ifs<;>omega
 have N:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-K;omega
 have O:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have u:=s.intt;clear*-u;omega
 have P:0<=τ:=by exact s.ht
 have Q:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have u:=c.floor.firstEven oT;unfold zz at u;clear*-u;omega
 have l:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have q (h:0<τ):=s.uv5 oQ h
  norm_num[ubQ.uhx,ubQ.ufX] at q
  clear*-q;omega
 have g:0<=3-τ \/ 0<=τ-5\/0<=(BG 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold BG;split_ifs<;>omega
 have M:0<=7-τ \/ 0<=τ-9\/0<=(BG 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold BG;split_ifs<;>omega
 by_contra! e
 have v:0 <=-1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear*-e;omega
 exact Hc 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (t)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (τ))))) (_B 9 (_B 7 (_L (i)) (_B 8 (_L (m)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (t/2))) (_B 12 (_L (φ)) (_L (((BG 2 τ)))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (jJ (_n 0) (_v 0))) (_B 2 (_L (jJ (_n 0) (_s (_n 1) (_v 0)))) (_L (jJ (_n 0) (_s (_v 1) (_v 0)))))) (_B 5 (_B 4 (_L (jJ (_n 0) (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4)))) (_L (jJ (_n 0) (_g (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4)))))) (_B 6 (_L (jJ (_n 0) (_v 1))) (_L (jJ (_n 0) (_v 5)))))) (_B 11 (_B 9 (_B 8 (_L (jJ (_n 0) (_v 6))) (_L (jJ (_n 0) (_v 7)))) (_B 10 (_L (jJ (_n 0) (_s (_v 5) (_m 2 (_v 8))))) (_L (jJ (_n 0) (_g (_s (_v 5) (_m 2 (_v 8)))))))) (_B 13 (_B 12 (_L (jJ (_n 0) (_a (_v 3) (_n 1)))) (_L (jJ (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_n 12))))) (_B 14 (_L (jJ (_n 0) (_v 4))) (_L (jJ (_n 0) (_s (_n 1) (_v 4)))))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (jQ (Bp (jJ (_n 0) (_g (_v 5))) (jJ (_n 0) (_g (_v 4)))) (Bp (jJ (_n 0) (_s (_v 5) (_n 1))) (jJ (_n 0) (_s (_v 4) (_n 1)))))) (_L (jQ (jJ (_n 0) (_s (_v 5) (_n 1))) (jJ (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1)) (_n 13)))))) (_B 18 (_L (jQ (jJ (_n 0) (_g (_v 5))) (jQ (jJ (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1))) (jJ (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 4 (_v 1))) (_m 4 (_v 3))) (_n 16)))))) (_L (jJ (_n 0) (_s (_v 2) (_m 2 (_v 10))))))) (_B 21 (_B 20 (_L (jJ (_n 0) (_a (_s (_n 1) (_v 2)) (_m 2 (_v 10))))) (_L (jJ (_n 0) (_s (_a (_v 11) (_v 2)) (_m 2 (_v 10)))))) (_B 22 (_L (jJ (_n 0) (_a (_v 11) (_n 1)))) (_L (jQ (jJ (_n 0) (_g (_v 5))) (jQ (jJ (_n 0) (_s (_g (_v 2)) (_n 1))) (jQ (jJ (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 9)) (_m 6 (_v 5)))) (jQ (jJ (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4))) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_a (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_n 1))) (jQ (jJ (_n 0) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_m 2 (_v 2))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_m 2 (_v 2))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_v 2)) (_n 1)) (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_v 2)) (_n 1)) (_a (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))))) (jJ (_n 0) (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))))))))))))))))))) (_B 27 (_B 25 (_B 24 (_L (jQ (jJ (_n 0) (_g (_v 5))) (jQ (jJ (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 4 (_v 3))) (_m 4 (_v 1))) (_n 16))) (jQ (jJ (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1)) (_m 16 (_v 5))) (_m 3 (_v 3))) (_n 13))) (jJ (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 3 (_v 1))) (_m 32 (_v 5))) (_n 20))))))) (_L (jQ (jJ (_n 0) (_s (_n 3) (_v 5))) (jQ (jJ (_n 0) (_s (_v 5) (_n 5))) (jJ (_n 0) (_s (_v 12) (_v 5))))))) (_B 26 (_L (jJ (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5)))) (_m 1470912 (_v 3))) (_m 316136 (_v 4))) (_m 1468734 (_v 5))) (_m 1562000 (_v 11))) (_m 56791 (_v 6))) (_m 224671 (_v 7))) (_m 1003588 (_v 0))) (_n 6291243))))) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_E (_v 10) (-1) (_V 6 0x41a010501030213010d010b) (_J 15 (_J 16 (_Z 15 16) (_E (_v 9) (-2) (_E (_v 2) 1 (_V 7 0x101d141c08060803080d010c080b) (_E (_v 10) 0 (_V 3 0x21e011d0113) (_V 11 0x134ba00e7b775c28704d2e80e103d41103810e2fc00e5426974039404d2e80e4059a4f838f119ed80e2c0db67c3880119))) (_V 12 0x2209cf039c5f56400e6806eeb838717d5900e107a82203822fab200e5038bf0039b6348940e3c0b5c3438c150df00e2c1b6cf83880219))) (_J 22 (_Z 15 22) (_J 22 (_V 5 0x10501030216011b010b) (_J 22 (_V 4 0xc051416800f010c) (_J 22 (_V 5 0xc0505160f1b080f010c) (_J 22 (_V 6 0x10501030216080f010e010b) (_J 22 (_V 7 0x16050a0314160a1b300f010c0a0b) (_J 22 (_E (_v 8) 0 (_V 3 0x21c010f010a) (_J 17 (_Z 15 17) (_J 17 (_J 23 (_Z 23 15) (_J 23 (_V 10 Wh) (_J 23 (_V 10 Wl) (_V 10 (ua (uc Wh 8 276 0xcb82ef) 0 0x11276cc000a76bb1ca2a28d9dd7698f86f6ca9d50cca57778bb829))))) (_V 11 0x205c040e73775c2870f50440e04607a2039617d5900e540e78b8391134ba00e381fe42038b102e020e240db67c3880119)))) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_V 11 0xddd70a1c2fab203840d2a740e080897403810beac80e580e87503910fb9420e3c7bb5c038e0a86f80e2c0db67c3880119) (_V 11 0xddd70a1c2fab203840f50440e082fab203960171e90e443ee50838f1eed700e3808bfac38c04bf540e2c0db67c3880119))) (_J 22 (_V 11 0xddd70a1c2fab203840262280e0833b8703810beac80e58134ba039b22ca820e3c180ff038c0a86f80e2c0db67c3880119) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_V 10 Wi) (_V 10 Wj))) (_J 22 (_V 9 (uc Wj 30 1 0x96fc7c00f3e069500025c15a00010c74e51f064f7b22445b643)) (_J 17 (_Z 15 17) (_J 17 (_J 24 (_V 10 (ua Wi 54 0x364a408001831dbece2a2aacf798713)) (_J 24 (_J 23 (_Z 23 15) (_J 23 (_V 10 0xa66143872df0cc0e051e02c03963a600a44e41fe038e18a8d00e2c2aac703972f2bc60e602923743880319) (_J 23 (_V 10 (ui Wi 8 0 0x609ae001ff93c356e2c241e6bb8d9620d3f2c83ed2f60874b851419)) (_V 10 0x1154cc3874c91540e0581e88039616b1b00e55216e6038e7038c00e2c4d2e803970293c2ca126044906c3880519)))) (_J 23 (_Z 23 15) (_J 23 (_V 10 (ua Wh 238 0x16befaf)) (_J 23 (_V 10 (ua Wl 260 0xf0433)) (_V 10 (uc Wh 8 0 0xcb82ef00000691a70800011276cc000a76bb1ca2a28d9dd7698f86f6ca9d50cca57778bb829))))))) (_V 10 (ua Wj 73 0x1a9827031c04633c140eb01992b259db71894049cd1b193a186008107e75))))))))))))))))) 26 ⟨⟨⟨⟨R.1,⟨R.2,f5⟩⟩,⟨⟨S.1,S.2⟩,⟨f7,f8⟩⟩⟩,⟨⟨⟨f9,w⟩,⟨k.1,k.2⟩⟩,⟨⟨x,A⟩,⟨n.1,n.2⟩⟩⟩⟩,⟨⟨⟨⟨B,C⟩,⟨D,o.1⟩⟩,⟨⟨o.2,E⟩,⟨G,I⟩⟩⟩,⟨⟨⟨l,g⟩,⟨v,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,iX⟩⟩⟩⟩⟩ (by decide+kernel)
private lemma ue{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(M:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(f:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have L:=s.intt
 have mh:=s.low oQ
 have r:=s.node oQ
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have F (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at F
 have c:=b.floor.second f
 have ze:=b.floor.firstEven oT
 unfold zz at ze
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have U:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have V:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have W:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-L;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<=τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have w:0<=m:=by clear*-mn;omega
 have g:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-M;omega
 have k:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have x:0<=H+1:=by clear*-mh;omega
 have z:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have wa:0<=(BG 2 τ):=by unfold BG;split_ifs<;>omega
 have wb:0<=(BG 2 τ)-τ+2:=by unfold BG;split_ifs<;>omega
 have l:0<=y/\0<=1-y:=by clear*-r;split_ifs at r<;>omega
 have A:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-r;split_ifs at r<;>omega
 have B:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-F;omega
 have C:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-Bk;omega
 have D:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-Bk;omega
 have E:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=by clear*-d pos;omega
 have G:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ \/ 0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear*-first;omega
 have n:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have p:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have I:0<=φ+t-2*(t/2):=by clear*-c;omega
 have J:0<=φ+1:=by clear*-c;omega
 have wc:0<=(3*a+1)-(3*a+1)/\0 <=-((3*a+1)-(3*a+1)):=by omega
 have wd:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have we:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have wf:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have K:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-b f ha;by_cases N:uiu a ρ τ y t
  ·have law:=(b.law N).second f
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at N
  omega
 have wg:0<=(BG 2 τ):=by have q:=s.ht;clear*-q;unfold BG;split_ifs<;>omega
 have Q:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-M;omega
 have R:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have u:=s.intt;clear*-u;omega
 have S:0<=τ:=by exact s.ht
 have T:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have u:=b.floor.firstEven oT;unfold zz at u;clear*-u;omega
 have O:0<=3-τ \/ 0<=τ-5\/0<=(BG 2 τ)-τ:=by have q:=s.ht;clear*-q;unfold BG;split_ifs<;>omega
 have P:0<=7-τ \/ 0<=τ-9\/0<=(BG 2 τ)-τ:=by have q:=s.ht;clear*-q;unfold BG;split_ifs<;>omega
 by_contra! e
 have v:0 <=-1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490):=by clear*-e;omega
 exact Hc 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (τ))))) (_B 11 (_B 9 (_B 8 (_L (i)) (_L (m))) (_B 10 (_L (τ/2)) (_L (ρ)))) (_B 13 (_B 12 (_L (ρ/2)) (_L ((a+y+ρ-2*τ)/2))) (_B 14 (_L (t/2)) (_L (φ)))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L (jJ (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_B 2 (_L (jJ (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))))) (_L (jJ (_n 0) (_v 0))))) (_B 4 (_L (jJ (_n 0) (_s (_n 1) (_v 0)))) (_B 5 (_L (jJ (_n 0) (_s (_v 1) (_v 0)))) (_L (jJ (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (jJ (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 8 (_L (jJ (_n 0) (_v 1))) (_L (jJ (_n 0) (_v 6))))) (_B 11 (_B 10 (_L (jJ (_n 0) (_v 7))) (_L (jJ (_n 0) (_v 8)))) (_B 12 (_L (jJ (_n 0) (_s (_v 6) (_m 2 (_v 9))))) (_L (jJ (_n 0) (_g (_s (_v 6) (_m 2 (_v 9)))))))))) (_B 20 (_B 16 (_B 14 (_L (jJ (_n 0) (_s (_v 10) (_m 2 (_v 11))))) (_B 15 (_L (jJ (_n 0) (_a (_s (_n 1) (_v 10)) (_m 2 (_v 11))))) (_L (jJ (_n 0) (_a (_v 4) (_n 1)))))) (_B 18 (_B 17 (_L (jJ (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 8)))) (_L (jJ (_n 0) (_v 5)))) (_B 19 (_L (jJ (_n 0) (_s (_n 1) (_v 5)))) (_L (jQ (Bp (jJ (_n 0) (_g (_v 6))) (jJ (_n 0) (_g (_v 5)))) (Bp (jJ (_n 0) (_s (_v 6) (_n 1))) (jJ (_n 0) (_s (_v 5) (_n 1))))))))) (_B 23 (_B 21 (_L (jQ (jJ (_n 0) (_g (_v 6))) (jQ (jJ (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_n 12))) (jQ (jJ (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 11))) (jJ (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 15))))))) (_B 22 (_L (jQ (jJ (_n 0) (_g (_v 6))) (jQ (jJ (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1))) (jJ (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12)))))) (_L (jQ (jJ (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 11))) (jJ (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12))))))) (_B 25 (_B 24 (_L (jQ (jJ (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 7))) (Bp (jJ (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1))) (jJ (_n 0) (_s (_v 6) (_n 1)))))) (_L (jQ (jJ (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_g (_n 3)))) (jQ (jJ (_n 0) (_s (_g (_n 5)) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (jQ (jJ (_n 0) (_s (_v 6) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_n 1)) (_v 6))) (jQ (jJ (_n 0) (_s (_v 1) (_n 8))) (jQ (jJ (_n 0) (_s (_n 6) (_v 1))) (jJ (_n 0) (_s (_v 4) (_n 5))))))))))) (_B 26 (_L (jJ (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12))))) (_L (jJ (_n 0) (_g (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12))))))))))) (_B 41 (_B 34 (_B 30 (_B 28 (_L (jJ (_n 0) (_s (_v 3) (_m 2 (_v 13))))) (_B 29 (_L (jJ (_n 0) (_a (_s (_n 1) (_v 3)) (_m 2 (_v 13))))) (_L (jJ (_n 0) (_s (_a (_v 14) (_v 3)) (_m 2 (_v 13))))))) (_B 32 (_B 31 (_L (jJ (_n 0) (_a (_v 14) (_n 1)))) (_L (jQ (jJ (_n 0) (_g (_v 6))) (jQ (jJ (_n 0) (_s (_g (_v 3)) (_n 1))) (jQ (jJ (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (jQ (jJ (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (jQ (jJ (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))) (jJ (_n 0) (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))))))))))))))) (_B 33 (_L (jJ (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1470912 (_v 4))) (_m 316136 (_v 5))) (_m 1468734 (_v 6))) (_m 1562000 (_v 14))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_n 3002490))))) (_L _0)))) (_B 37 (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))))) (_B 48 (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0)))) (_B 51 (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))))))) (_E (_v 3) (-1) (_V 5 0x221010701050111010f) (_J 19 (_E (_v 13) (-1) (_V 3 0x2230121011c) (_J 23 (_E (_v 10) (-1) (_E (_v 11) (-1) (_E (_v 14) (-1) (_E (_v 1) 1 (_V 4 0x827142408080117) (_E (_v 12) 0 (_V 6 0x28280c27141a011720131411) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_E (_v 10) (-2) (_J 22 (_E (_v 3) 1 (_V 7 0x102b142a0808080501170811080f) (_E (_v 13) 0 (_V 3 0x22c012b011c) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-2) (_V 2 0x42d0117) (_E (_v 12) 1 (_V 6 0x102e0c2a081a011708130811) (_E (_v 11) (-2) (_J 24 (_E (_v 2) 3 (_V 7 0x1030282f0808080308000118140e) (_E (_v 3) 3 (_V 7 0x23102300105010201010111010f) (_E (_v 13) 1 (_V 3 0x2320131011c) (_E (_v 2) 4 (_V 13 Wd) (_E (_v 4) (-1) (_E (_v 2) 5 (_E (_v 10) (-5) (_V 6 0x143610350808080308000118) (_V 13 (ua Wd 74 0x546d219a58a83fa2ec3bc48f0106c377822a94b36ff85971fd30428ee95f001b38fc3800742e0ab001903eacc0000ada5))) (_V 5 0x4290235010201010116)) (_V 11 Wa)))))) (_J 24 (_V 2 0x42d0118) (_J 24 (_Z 19 24) (_J 24 (_Z 24 8) (_J 24 (_E (_v 2) 3 (_V 4 0x230010301000118) (_E (_v 13) 1 (_V 6 0x4310105021c01180111010f) (_E (_v 10) (-5) (_V 4 0x729053202080216) (_V 12 (ua Wa 55 0xa86f8074c4853c0003283168000400000000e064e000a310ba800e9418b400380d38d000003fbf300625cbd2c001))))) (_J 24 (_V 5 0x282f080808180117140e) (_V 9 (ub Wa 261 0xb38e00768134ba01d9800000000a5a3 130 0x12a3280064000000001)))))))) (_V 12 (ub Wa 261 0xe78b801d7adafa00035a8e5b4551f9ea82020a5a3 56 0x8916a00182516b000d00063f801c3d3008007))))))) (_V 10 We)) (_V 11 (ub We 252 0x4d2e800ea0e76bf1ba9770add2e649a001 55 0x4927e0007122c14006825465000f))) (_V 9 (ub We 244 0xe071803b9967704835554001 55 0x28db1c00200a74c000e25465000f))))) (_E (_v 1) 1 (_V 4 0x827142408080117) (_E (_v 3) 0 (_V 5 0x228012701050111010f) (_E (_v 2) 0 (_V 4 0x229012701030100) (_E (_v 12) 0 (_V 13 0x5be1980ea61aaa003a84780b00e9805e650a04aa0299850e250d5500386bcca140e68b7c33038117e9390e5c05c52f6849387ed8c0e4429237438a0320) (_E (_v 2) 1 (_V 12 (ua Wa 55 0xbeac8074ccb680000fe4a8c80032000000044c74f0016bdcd6800eb2546400307a601000b26e703006225465000f)) (_E (_v 3) 1 (_V 7 0x22c022b0105010201010111010f) (_J 22 (_E (_v 13) 0 (_V 3 0x22d012c011c) (_E (_v 1) 4 (_V 12 (ua Wd 130 0x5437c03a63b36100055f0141001cf1348a2ae9bd821858e1fd30428ea490001b192184000400000000f)) (_E (_v 12) 1 (_V 6 0x282f0c2e141a011720131411) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-1) (_J 24 (_V 2 0x4300118) (_J 24 (_V 6 0x282f200814190d180c161422) (_J 24 (_Z 19 24) (_J 24 (_Z 24 8) (_J 24 (_V 3 0x43001180116) (_J 24 (_V 11 (ua Wa 55 0x348a000964a8c80038000000044c74f0016310ba800eb2546400307a601000726e703006225465000f)) (_V 9 (ua We 92 0xe071803bd084704bf5554001000000000006914000606d65800004fd538005)))))))) (_V 9 0x17d5900e984d2e803b0ddd70a243d411038316693e0e4c134ba03911671c00e3c0db67c38a0120))))) (_V 12 0xbeac803a60e42f80eb0f504403ab01bbae0e241c85f03861ea0880e04d53c2970970810e58b349f03930284540e441b6cf838a0220))))))))) (_V 3 0x2250124010d)) (_V 11 (ua Wa 55 0xec17c000812a328002400000000d2c6e00080348a000c05c1560004260ef000403fbf3006273a52c001))) (_Z 19 36))) (_J 23 (_E (_v 9) 0 (_V 3 0x2230113010c) (_J 31 (_Z 19 31) (_J 31 (_Z 31 33) (_J 31 (_V 5 0x4002a30c07141f0117800b) (_J 31 (_V 6 0x10230c07051f01170f22080b) (_J 31 (_V 5 0x8230121011f0112040b) (_J 31 (_V 6 0x602314210c07141f0117300b) (_J 31 (_E (_v 3) 1 (_V 12 (ub We 244 0x1cf17003a40107e784128f77bc5913a483dd91fa5ca88117 55 0x4781d0002aae46800330e425400d)) (_E (_v 13) 0 (_V 3 0x2250124011c) (_J 21 (_Z 19 21) (_J 21 (_E (_v 1) 3 (_V 13 (ua Wd 57 0x2820d6ff4b130f871d3532a1b874f67b4611c6dad60b821e676788002a64cd000043243080018983bc000ac70c400184acd7e003)) (_E (_v 2) 1 (_V 4 0x227012601030100) (_J 20 (_Z 19 20) (_J 20 (_E (_v 3) 2 (_V 13 Wm) (_E (_v 12) 0 (_E (_v 3) 3 (_E (_v 10) (-1) (_V 8 0x102b062a08290305041a01150722030f) (_V 11 0x41f9e10eac40b8083a8ddd70a24205c043861e803f0e7c3d411038317d5900e788711603920e5abf0e3c0db67c38a0120)) (_V 11 0x646bb6812a984384038903235db4121818831bd049f06b31dc0120c29b5bc0049e223b940e5406ae664c4940727df28124805ffd64048a7020)) (_V 12 0x8170103a3303d100ea7775c2890f50440e0c5f564039e181e880e640e78b8394134ba00e481fe42038f102e020e2c0db67c38a0120))) (_J 20 (_V 12 (ua Wa 55 0x9a5d0074af7f68800bea396d156e1e7e08782968c000033f4a000006bb9c00380000000011b3f570038642f5400d)) (_V 14 (ua Wd 57 0xa37c01d397df16ff4d4e56080838842080515726e3e0878d59ca000a642f2800f173738003825465000a01e2840014363040016cacd7e003))))))) (_E (_v 1) 3 (_V 13 (ua Wd 57 0x2820d6ff4b130f871d3532a1b874f67b4611c6dad60b821e676788002a64cd000043243080018983bc000ac70c400184acd7e003)) (_E (_v 2) 1 (_V 4 0x227012601030100) (_E (_v 3) 2 (_V 13 (ua Wm 130 0x1)) (_E (_v 12) 0 (_E (_v 6) 2 (_V 12 0x7a82203a71093dc0e98be68f83aa1f7d400ea7775c28917d5900e783efa8039a0f50440e041671c03951491880e880db67c38a0120) (_E (_v 9) 1 (_V 3 0x22b012a010c) (_V 11 (ub Wa 261 0x1b16e2003fa8e5b4555e1af822c0a5a3 55 0x3a66300282f329000208c81b003829f9d400d)))) (_V 12 0x8170103a3303d100ea7775c2890f50440e0c5f564039e181e880e640e78b8395134ba00e481fe42038f102e020e2c0db67c38a0120))))))))) (_J 31 (_E (_v 10) 0 (_J 21 (_Z 19 21) (_J 21 (_V 12 0x41d44404a401aec8dc128c184384389536b780e194dade039f6b31dc0e0c9a5d00395d87e100e4926c32038fd7646e0e2c5ffd6438a0720) (_E (_v 14) 1 (_V 12 (ua Wa 55 0xa86f8074a752480008478f2a002000000000e064e000a0348a000085c15600040000000009475b300028f1e5400d)) (_V 10 0x5f56403a5381c600e93775c2890f50440e0c0812c0397059c700e54134ba03a208820a4c0db67c38a0120)))) (_V 11 0x9d3c940e900ddd7038927c6780e1cbeac803863d41100e10beac8039f06aaaf0e5deed7003922a1be00e3c36d9f038a0420)) (_J 31 (_V 12 (ua Wa 55 0x22ca820746256b2000aea396d157b224e08780cbca0038310ba800e81688a002c0d445001a0f26f700384c30d400d)) (_J 31 (_J 22 (_J 21 (_Z 19 21) (_J 21 (_V 11 0x1f1dab4128c2d0fac389607a200e7f1c4dd0383d55e300e78e78b80395823e780e48048f1b0048ff8ed5a0e2cb2444c38a0d20) (_V 11 0x29a5d0c128c0a66143894780b00e7cb7c3303833a600a582aac703958088a80e4862a34038f014d2e86122c29237438a0320))) (_V 11 0xde1f040e8f775c28917d5900e7c3d41103830e980a5c0e4cf03962ad8380e4820934038f6f0f820e2c0db67c38a0120)) (_J 31 (_V 10 (ua We 55 0x48f10c3740ee15ba5cf6e89022e0000000000983bc0012220c3000289f6d80032987fd400d)) (_J 21 (_Z 19 21) (_J 21 (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_V 11 (ua Wa 55 0x79bb600080b6baa002000000000ed4660038310ba800e854f0c00282fa080002000c7f003816d75400d)) (_J 20 (_Z 19 20) (_J 20 (_E (_v 2) 1 (_E (_v 3) 1 (_V 12 (ua Wa 55 0xe4cf0074c31ed200080b6baa002000000000218d6000c00000000085c156000400cea0002196bc7003816d75400d)) (_V 13 (ub Wd 350 0xe7b9c00006eda3800591ad610011 57 0x642f2800e0e4750003c6eda3800003b99e001a71d5600180ce83e003))) (_E (_v 10) (-1) (_V 11 (ub Wa 261 0x15c8b000241a17a8008000000000a5a3 55 0x34e340028029d30001095deb00620d0bd400d)) (_V 11 0x9d3c940e9862dfb83a503775c0e257d590039f30e5190e0c316fdc38106aaaf0e55302a8039259c7000e3c36d9f038a0420))) (_J 20 (_V 11 0x62a65b4128c2d0fac389607a200e7f1c4dd0383d55e300e78e78b8039421c4580e480745bd8048f031532da122cb2444c38a0d20) (_V 11 0x5278594128c1154cc389607a200e7d32455038316b1b00e784d2e80394485b980e49c0e30038f0293c2ca122c44906c38a0520))))) (_E (_v 4) (-1) (_E (_v 1) 0 (_V 11 (ua Wa 55 0x17d9e80088b6baa0020000000002968c000e00000000083b99e002c2fa080002000c7f003816d75400d)) (_E (_v 3) 0 (_V 5 0x226012501050122010f) (_E (_v 2) 0 (_V 7 0x227022601240106010301000112) (_E (_v 1) 2 (_V 12 0x7a82203a71f72840e8c3c57903a8ddd70a245f564039f0f50440e040e87503951302a80e481fa9c038f0fb9420e2c0db67c38a0120) (_E (_v 3) 1 (_V 5 0x229012801050122010f) (_E (_v 2) 1 (_V 7 0x124022a02290106010301000112) (_E (_v 3) 2 (_V 13 (ua Wd 57 0x53fba000a65909000c23b3c4003000000000cb2120006642f2800e11d9e200382ba02800a839f1600140d3d180168ce83e003)) (_V 11 0x223b940e90040b80804ab0ddd700e2605c040386e01c6c0e7fd411003839d3c940e7907e78439501145dfc1248db67c038a1020)))))))) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-2) (_V 2 0x4250117) (_E (_v 2) 0 (_V 12 (ua Wa 55 0xe4cf0074c0000000080b6baa002000000000ed466003814914800e854f0c00020ee67800082b5cb000216d75400d)) (_V 12 (ua Wa 55 0x3a600560ec54fdbd6dd514560fc15ba5c1b544cf0111b50bd4ec3f44402000ee67800182b5cb000216d75400d))))))))))))))))))) (_E (_v 9) 0 (_V 3 0x2240113010c) (_J 31 (_Z 19 31) (_J 31 (_Z 31 33) (_J 31 (_V 5 0x4002a40c07141f0110800b) (_J 31 (_V 6 0x10240c07051f0f220110080b) (_J 31 (_V 7 0x102402070105021f01170112080b) (_J 31 (_V 8 0x602420070a05141f0a170a220110300b) (_J 31 (_V 11 (ub Wa 261 0x2e48220021a8e5b454b5acb822c0a5a3 55 0x95194002c488f600020a4e93000643445400d)) (_J 31 (_V 12 (ua Wa 55 0xfb9420749974d945585b78ef09706e3e08782968c000e387eb0000872a08002c347f300020ae475000616d75400d)) (_J 31 (_V 12 (ua Wa 55 0x22ca820749974d9455c7042ef09706e3e08780cbca0038310ba800e872a08002c00000001a08356100064c30d400d)) (_J 31 (_V 11 0xde1f040e93775c2890824d00e1c5f564039f0f50440e0c59c7003972ad8380e480e87503906f0f820e2c0db67c38a0120) (_J 31 (_V 11 0x91da040e93775c2891671c00e1c5f564039f0f50440e0c59c7003971302a80e48134ba039048ed020e2c0db67c38a0120) (_V 11 (ua Wa 55 0x1206880086a396d1577f20e0870ed4660038310ba800e895194002c2fa0800020ae475000616d75400d))))))))))))))))) 33 ⟨⟨⟨⟨⟨U.1,⟨U.2,V.1⟩⟩,⟨V.2,⟨f5,W.1⟩⟩⟩,⟨⟨W.2,⟨f7,f8⟩⟩,⟨⟨f9,w⟩,⟨g.1,g.2⟩⟩⟩⟩,⟨⟨⟨k.1,⟨k.2,x⟩⟩,⟨⟨z,l.1⟩,⟨l.2,A⟩⟩⟩,⟨⟨B,⟨C,D⟩⟩,⟨⟨E,G⟩,⟨n.1,n.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨p.1,⟨p.2,I⟩⟩,⟨⟨J,K⟩,⟨v,iX⟩⟩⟩,⟨⟨iX,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,iX⟩⟩⟩⟩,⟨⟨⟨iX,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,iX⟩⟩⟩,⟨⟨iX,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,iX⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private lemma uf{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(N:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have M:=s.intt
 have mh:=s.mid oQ
 have r:=s.node oQ
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have c:=b.floor.second e
 have F:=b.floor.firstEven oT
 unfold zz at F
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have U:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have V:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have W:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-M;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<=τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have w:0<=m:=by clear*-mn;omega
 have h:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-N;omega
 have x:0<=H:=by clear*-mh;omega
 have z:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have wa:0<=(BG 2 τ):=by unfold BG;split_ifs<;>omega
 have wb:0<=(BG 2 τ)-τ+2:=by unfold BG;split_ifs<;>omega
 have k:0<=y/\0<=1-y:=by clear*-r;split_ifs at r<;>omega
 have A:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-r;split_ifs at r<;>omega
 have B:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have C:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-Bk;omega
 have D:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have E:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have G:0<=(8*a+20*ρ-8*τ)-1\/0 <= -τ \/ 0<=H-a-1:=by clear*-pos d;omega
 have l:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-F;omega
 have n:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have I:0<=φ+t-2*(t/2):=by clear*-c;omega
 have J:0<=φ+1:=by clear*-c;omega
 have o:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have wc:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <=-(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have p:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have wd:0<=(3*a+1)-(3*a+1)/\0 <=-((3*a+1)-(3*a+1)):=by omega
 have we:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have wf:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have wg:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have K:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b e ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).agX.2
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at g
  omega
 have L:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at g
  omega
 have wh:0<=(BG 2 τ):=by have q:=s.ht;clear*-q;unfold BG;split_ifs<;>omega
 have Q:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-N;omega
 have R:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have u:=s.intt;clear*-u;omega
 have S:0<=τ:=by exact s.ht
 have T:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have u:=b.floor.firstEven oT;unfold zz at u;clear*-u;omega
 have O:0<=3-τ \/ 0<=τ-5\/0<=(BG 2 τ)-τ:=by have q:=s.ht;clear*-q;unfold BG;split_ifs<;>omega
 have P:0<=7-τ \/ 0<=τ-9\/0<=(BG 2 τ)-τ:=by have q:=s.ht;clear*-q;unfold BG;split_ifs<;>omega
 by_contra! f
 have v:0 <=-1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=by clear*-f;omega
 exact Hc 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (((if (1:ℤ)<=a then (1:ℤ) else 0)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 15 (_L (φ)) (_B 16 (_L ((a+y+ρ-2*τ+t)/2)) (_L (((a+y+ρ-2*τ+t)/2+t)/2))))))) (_B 26 (_B 13 (_B 6 (_B 3 (_B 1 (_L (jJ (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_B 2 (_L (jJ (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))))) (_L (jJ (_n 0) (_v 0))))) (_B 4 (_L (jJ (_n 0) (_s (_n 1) (_v 0)))) (_B 5 (_L (jJ (_n 0) (_s (_v 1) (_v 0)))) (_L (jJ (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (jJ (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 8 (_L (jJ (_n 0) (_v 1))) (_L (jJ (_n 0) (_v 6))))) (_B 11 (_B 10 (_L (jJ (_n 0) (_v 7))) (_L (jJ (_n 0) (_v 8)))) (_B 12 (_L (jJ (_n 0) (_s (_v 6) (_m 2 (_v 9))))) (_L (jJ (_n 0) (_g (_s (_v 6) (_m 2 (_v 9)))))))))) (_B 19 (_B 16 (_B 14 (_L (jJ (_n 0) (_v 4))) (_B 15 (_L (jJ (_n 0) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (_L (jJ (_n 0) (_v 5))))) (_B 17 (_L (jJ (_n 0) (_s (_n 1) (_v 5)))) (_B 18 (_L (jQ (Bp (jJ (_n 0) (_g (_v 6))) (jJ (_n 0) (_g (_v 5)))) (Bp (jJ (_n 0) (_s (_v 6) (_n 1))) (jJ (_n 0) (_s (_v 5) (_n 1)))))) (_L (jQ (jJ (_n 0) (_g (_v 6))) (jQ (jJ (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_g (_n 4)))) (jQ (jJ (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 3))) (jJ (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 5)))))))))) (_B 22 (_B 20 (_L (jQ (jJ (_n 0) (_s (_v 6) (_n 1))) (jJ (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 0))))) (_B 21 (_L (jQ (Bp (jJ (_n 0) (_g (_v 1))) (jJ (_n 0) (_g (_v 11)))) (Bp (jJ (_n 0) (_s (_v 1) (_n 1))) (Bp (jJ (_n 0) (_s (_v 11) (_n 1))) (jJ (_n 0) (_s (_n 1) (_v 11))))))) (_L (jJ (_n 0) (_s (_n 1) (_v 11)))))) (_B 24 (_B 23 (_L (jQ (jJ (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 1))) (jQ (jJ (_n 0) (_g (_v 6))) (jJ (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1)))))) (_L (jJ (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12)))))) (_B 25 (_L (jJ (_n 0) (_g (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12)))))) (_L (jJ (_n 0) (_s (_v 3) (_m 2 (_v 13)))))))))) (_B 39 (_B 32 (_B 29 (_B 27 (_L (jJ (_n 0) (_a (_s (_n 1) (_v 3)) (_m 2 (_v 13))))) (_B 28 (_L (jJ (_n 0) (_s (_a (_v 14) (_v 3)) (_m 2 (_v 13))))) (_L (jJ (_n 0) (_a (_v 14) (_n 1)))))) (_B 30 (_L (jJ (_n 0) (_s (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3)) (_m 2 (_v 15))))) (_B 31 (_L (jJ (_n 0) (_a (_s (_n 1) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_m 2 (_v 15))))) (_L (jJ (_n 0) (_s (_a (_v 15) (_v 3)) (_m 2 (_v 16)))))))) (_B 35 (_B 33 (_L (jJ (_n 0) (_a (_s (_n 1) (_a (_v 15) (_v 3))) (_m 2 (_v 16))))) (_B 34 (_L (jQ (jJ (_n 0) (_g (_v 6))) (jQ (jJ (_n 0) (_s (_g (_v 3)) (_n 1))) (jQ (jJ (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (jQ (jJ (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (jQ (jJ (_n 0) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (jJ (_n 0) (_s (_s (_m 2 (_v 15)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3))))))))))) (_L (jQ (jJ (_n 0) (_g (_v 6))) (jQ (jJ (_n 0) (_s (_g (_v 3)) (_n 1))) (jQ (jJ (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (jQ (jJ (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (jQ (jJ (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))) (jJ (_n 0) (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))))))))))))))))) (_B 37 (_B 36 (_L (jJ (_n 0) (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1470912 (_v 4))) (_m 316136 (_v 5))) (_m 1468734 (_v 6))) (_m 1562000 (_v 14))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_m 283376 (_v 11))) (_n 0))))) (_L _0)) (_B 38 (_L _0) (_L _0))))) (_B 45 (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0)))) (_B 48 (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))) (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0))))))) (_J 20 (_E (_v 14) (-1) (_E (_v 13) (-1) (_V 6 0x42601070105021a010f010d) (_J 17 (_V 13 Wf) (_E (_v 9) 0 (_V 3 0x2280111010c) (_J 34 (_Z 17 34) (_J 34 (_V 5 0x107010502220127010d) (_J 34 (_V 5 0x4002a80c071422010e800b) (_J 34 (_V 6 0x10280c0705220f27010e080b) (_J 34 (_V 7 0x828022601250122011b0110040b) (_J 34 (_V 8 0x6028282614250c071422141b010e300b) (_J 34 (_V 14 (ub Wf 467 0x83f3c2095 54 0x1bca99002623b3c40060a2c5c003f2190f400c10729e00336471c600061c84a8005)) (_J 34 (_V 13 0x1ee1b9412a1a516c03a50455330e2434d6b03877038c00e193245503847038c00e88567ac03a401388bb812403396a038ef70dca0e2c44906c38a0523) (_J 34 (_V 13 0x355379412a1a516c03a50455330e2459c7003877038c00e19c0e3003a24c91540e0c567ac03a4181e880e9c8d5da038e01aa9bca122c44906c38a0523) (_J 34 (_V 14 (ua Wf 54 0x40bb88412a1667b1c3a5d39d1dfe99e02b74b9f67b1ce1799d5c12a18b7ca78e02df9f4bf98a077320a9f1114fb597758571304e4c043aa8705)) (_J 34 (_V 5 0x828012501220110040b) (_V 14 (ub Wf 407 0x83f3c209500000000003042f 54 0x1bca99002623b3c40060a2c5c003f2190f400c10729e00336471c600061c84a8005)))))))))))))))) (_J 17 (_V 11 Wb) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E (_v 3) 0 (_V 5 0x227010701050126010d) (_E (_v 6) 1 (_V 12 Wc) (_J 34 (_Z 17 34) (_J 34 (_Z 34 39) (_J 34 (_V 4 0x80280c0714220116) (_J 34 (_V 5 0x8280c07052201160f26) (_J 34 (_V 4 0x428012701220110) (_J 34 (_V 5 0x302814270c0714220116) (_J 34 (_V 12 (ub Wc 404 0x2566bf 73 0x379532004c17055800a8000000000eb2d4800031c31)) (_J 34 (_E (_v 15) (-1) (_J 33 (_Z 17 33) (_J 33 (_Z 33 39) (_J 33 (_V 4 0x80280c0714210116) (_J 33 (_V 5 0x8280c07052101160f26) (_J 33 (_V 4 0x428012701210110) (_J 33 (_V 5 0x302814270c0714210116) (_J 33 (_V 12 Wn) (_E (_v 12) (-2) (_V 13 Wo) (_V 13 (ub Wc 350 0x20fcf083a83a8abe003fb05f0000d 73 0xc951900008000000000f4cdc000031c31)))))))))) (_V 13 (ub Wn 450 0x7038c004a9 224 0xf))) (_J 34 (_V 12 (ub Wc 184 0xd28ef000039ee700003280a68ab3ac17043c766c20024000000001c0b445 71 0x16f36a000028559)) (_J 34 (_V 12 (ua (ua (ua Wc 404 0x1e59af) 184 0x3280a68ab3ac17043c069140024000000001c1dccf) 73 0x2f968000286b9)) (_J 34 (_V 12 (ua (ua (ua Wc 404 0x17a10f) 206 0xca029a2aceb05c10f01a4500090000000007) 72 0xcecf1000038eab)) (_V 12 (ua (ua (ua Wc 404 0x6741f) 184 0x3280a68ab3ac17043c069140024000000001c1dccf) 72 0x5f2d000038eab))))))))))))))) (_J 18 (_V 11 (ua Wb 71 0x17055800185815a004e160568018095deb0006000000014990bd5003e65377)) (_V 11 (ua Wb 92 0x128fc000c2c0ad00270b02b400c04aef5800300000000a61c84a801f))))) (_J 22 (_Z 17 22) (_E (_v 10) 0 (_V 4 0x142708140811010e) (_J 34 (_Z 17 34) (_J 34 (_V 5 0x107010502220126010d) (_J 34 (_V 4 0x127010701220611) (_J 34 (_V 4 0x427040701220326) (_J 34 (_V 12 0x607a2004a75f56400e940ddd70389f3e36e0e1c7a00fc3853d41100e10f401f83a278473f0e58452f003a40b349f0e4036d9f038a0423) (_J 34 (_V 7 0x227040701050222011601260411) (_J 34 (_V 11 (ub Wc 364 0x59a4f83a86d1a61 68 0x6526f40010000000000694b5c03412233000c88643d003008338f)) (_J 34 (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 8 (_V 12 0x3555783a801229240129c0ddd70389948d2e0e1ca401c43863d41100e10beac803a230c68f0e58452f003a482606f0e4036d9f038a0423) (_E (_v 14) 0 (_V 12 0x3555783a983f3c20e9c06eeb83893cf1390e1c7a00fc3861ea0880e107a00fc3a20e63410e582297803a451daed0e401b6cf838a0223) (_E (_v 6) 2 (_V 11 (ua Wb 95 0x55abdc007e5014d154c607c5c3d1c793825a302d700098c9cbd002a010030015800000005)) (_V 12 (ub Wc 186 0x19d07c000bc4d228aa3a8819e12b8dc7c10f192184000812ea300260e541 55 0x1d97ba0008247e1800f))))) (_J 34 (_V 12 0x56fa4504a703775c0e260635e03872fab200e18f504403842fab200e88a86f80396114bc00e904d2e803a606aaaf0e3836d9f038a0423) (_J 34 (_V 11 0x102ee21129ca401c43a50299850e25aaa7d43872df0cc0e107a00fc3a24355400e5833e3403a42e87c60e4029237438a0323) (_J 34 (_V 11 0xc0f4400e9c44ab843a501bbae0e256dc5e03871ea0880e107a00fc3a22ce3800e582297803a414da6f0e401b6cf838a0223) (_V 11 0x9d3c940e9c0ddd703892237380e1cf504403845f56400e89671c00396114bc00e91302a8039006aaaf0e3836d9f038a0423))))))))))))))))) (_E (_v 3) 0 (_V 5 0x22601050114010f010d) (_J 17 (_E (_v 12) 0 (_V 6 0x282814180c142011140f010e) (_E (_v 1) 2 (_V 13 (ua (ua (ua Wc 403 0xa0a9401d4eb4ebf) 282 0x1ca029a2898b854101) 54 0x7130778002990a3400332190f400058e1880037)) (_E (_v 3) 1 (_V 5 0x22a01290105010f010d) (_E (_v 13) 0 (_V 3 0x22b012a011a) (_J 19 (_Z 17 19) (_E (_v 2) 1 (_V 14 (ub Wf 388 0xb38e003ac766c20003400000000f 168 0x2a9240001cecd84000012233000908643d0001)) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) 3 (_V 14 0x7008b404ad018e26e812b009aec2804ab0b43eb0e266bb0a03860135d850126f1c4dd03813836300e555477b039303f05ca61244058fb1c048f88da980e34b2444c38a0d23) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_V 5 0x52d0d2e080803130527) (_E (_v 16) 2 (_V 15 0x1ad09b012b63c05803ab022e6d4012bc0a6614389018bdb461222b6a280385011736a01280b7c3303838b9b500e791e02c039b0cf8d00e559534203a7f0fde00e3429237438a0323) (_E (_v 2) 2 (_V 16 0xb2c1b804ab029977e812c006945b004af0cff990e240542a900486d28b600e7c08c9bfc04836945b00e7405960dc049b014cbbf4120103704039543181c0e4c05c651604a7a7bb220e44cdb14438a0f23) (_E (_v 3) 3 (_V 13 (ua Wb 70 0x53eae03b11ea0880ec3280a68aafa08b04306217500180b02b400942c0ad000112bbd600084aef5801e0b82ac0004da7b7)) (_E (_v 2) 3 (_V 13 (ub Wf 390 0x1ebeac001439ee70005 54 0xbefd600073b3610001c5730a00242190f400045530c003407f7e600d84aef5801f)) (_E (_v 3) 4 (_V 13 (ua Wb 70 0x53eae03b31ea0880ecb280a68aafa08b04306217500180b02b400942c0ad000112bbd600084aef5801e0b82ac0004da7b7)) (_V 11 (ua Wb 71 0x3ce08000b0000000017055800105815a004e310ba8004091de7000800000000e095deb003e0fde3))))))))))))))) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E (_v 9) 0 (_V 3 0x2280111010c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 38) (_J 34 (_V 5 0x4002a8142201160c14800b) (_J 34 (_V 6 0x1028052201160c140f27080b) (_J 34 (_V 5 0x828012601220110040b) (_J 34 (_V 8 0x60280a0514221a1401120a27060d300b) (_J 34 (_E (_v 2) 0 (_V 13 (ua Wb 55 0xe78b801d48083f3c20951940534562d3fb82568cc6c000389c3b000706d654800a091de70008beeba000f89519400072b0404003)) (_E (_v 16) 0 (_V 10 0x82a06290305022204200302021e03010327030d) (_E (_v 1) 2 (_V 13 (ua Wb 55 0x9266481d58f504407520220642838680000000de54c801309c3b0007000000000a891de70008beeba000f89519400072b0404003)) (_E (_v 13) 0 (_V 6 0x12b042c0105021a0127010d) (_V 13 0x223b940eac05f347c04ac0ddd700e257cd1f0386e01c6c0e8bd41100383bef0080e72f9a3e039b452f000e5507e784392f222680e40db67c038a1023))))) (_J 34 (_E (_v 16) 0 (_J 33 (_Z 17 33) (_J 33 (_Z 33 38) (_J 33 (_V 9 0x80a43014d08440802078f0500c48509c0500291) (_J 33 (_V 9 0x1029060504210820041e161401121627020d) (_J 33 (_V 5 0x828012601210110040b) (_J 33 (_V 7 0xa0514211a1401120a273011060d) (_J 33 (_E (_v 3) 1 (_V 13 0x8cbf300ea8041f9e104a8ddd70a24588a203850beac80e892292403a10f50440e0c114bc03954584b00e40b2512038d83f3c20e2c0db67c38a0123) (_V 14 (ub Wo 215 0x1944a5e095406485aa0007067384931b56d582e0387dfe5ce074d0f9efad039225d4600042000000003 117 0x3d1c07))) (_E (_v 6) 2 (_E (_v 12) (-1) (_V 6 0x202a282b141801160c141427) (_V 16 0x26974003a90107e78412a004388b004abddd70a24e78b803852697400e8534ba003a00f50440e0c5f564039c8711600e5c114bc039521c4580e4141528038d83f3c20e2c0db67c38a0123)) (_V 14 0x2318b683aaa00dc00ea42d0fac3895ee7000e1a6bb0a03a22803700e85401b803a0c713740e0ce0d8c03a50194d7181250c4dfc0392012e06181240b2444c38a0d23))))))))) (_E (_v 10) 0 (_V 13 0x3226fc0ea91e46d03a8ddd70a242fab203860beac80e883d41103830382090e58114bc039502a1be0e487bb5c039023c8da0e2c0db67c38a0123) (_V 14 0x41f9e104aa731a080ea40ddd7038959c7000e18ba74f43a2398d040e7cf504403831cc6820e74086f1839c114bc00e9549b2ec394c07c5c0e4036d9f038a0423))) (_J 34 (_V 13 0x4595040ea3775c2890beac80e182fab203a20f50440e0c0d88f83960452f00e9433a48039402a1be0e48134ba03a722ca820e2c0db67c38a0123) (_J 34 (_V 12 (ua Wb 55 0x6f0f82077e108e09665014d155abe28943c3ab517f4f34d4480800ae47500065c15a000f819c4c0006f2fc84003)) (_J 34 (_V 12 (ua Wb 55 0x48ed0207519405345590423825600000000380000000623837c8000095deb00062fa08000f83fa640006bd3984003)) (_V 12 (ua Wb 55 0xfb942077e108e09665014d155abe28943c3ab517f4f34d4480800ae47500062fa08000f819c4c0006339104003)))))))))))))) (_J 18 (_V 11 (ua Wb 71 0x194053455546c98214310ba800c0000000062170558000095deb0006000000014190bd5003e65377)) (_V 11 (ua Wb 92 0xca029a2aaa364c10a1885d400600000000310128fc00004aef5800300000000a21c84a801f))))) (_J 22 (_Z 17 22) (_E (_v 9) 0 (_V 3 0x2280111010c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 38) (_J 34 (_V 5 0x4002a814220c14010e800b) (_J 34 (_V 6 0x102805220c140f27010e080b) (_J 34 (_V 7 0x102801050222011602140110080b) (_J 34 (_V 8 0x60280a0514220a1620140a27010e300b) (_J 34 (_V 12 (ua Wb 55 0x2570c207519405345405acb825600000000389c3b00070324308001091de70008488f6000f8313780000660204003)) (_J 34 (_E (_v 10) 0 (_V 13 0x3226fc0ea51e46d03a8ddd70a242fab203860beac80e883d41103830a86f80e58114bc03951eed700e40188f1c38e23c8da0e2c0db67c38a0123) (_V 12 0x274f2503a903775c0e24beac803862fab200e88f504403832a1be00e58452f003a58f23680e51eed70039006aaaf0e3836d9f038a0423)) (_J 34 (_V 13 0x4595040ea3775c2890beac80e182fab203a20f50440e0c2a1be03960452f00e5433a48039404d2e80e9c180ff038e22ca820e2c0db67c38a0123) (_J 34 (_V 12 (ua Wb 55 0x6f0f8207519405345590423825600000000389119800641605680188f26f7000a5c15a000f83b99e0000f2fc84003)) (_J 34 (_V 12 (ua Wb 55 0x48ed020751940534559042382560000000038911980064160568000800c7f000a2fa08000f8000000000bd3984003)) (_V 12 (ua Wb 55 0xfb94207519405345590423825600000000389119800641605680188f26f7000a2fa08000f83b99e0000339104003))))))))))))))))))) 36 ⟨⟨⟨⟨⟨U.1,⟨U.2,V.1⟩⟩,⟨V.2,⟨f5,W.1⟩⟩⟩,⟨⟨W.2,⟨f7,f8⟩⟩,⟨⟨f9,w⟩,⟨h.1,h.2⟩⟩⟩⟩,⟨⟨⟨x,⟨z,k.1⟩⟩,⟨k.2,⟨A,B⟩⟩⟩,⟨⟨C,⟨D,E⟩⟩,⟨⟨G,l.1⟩,⟨l.2,n.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨n.2,⟨I,J⟩⟩,⟨o.1,⟨o.2,p.1⟩⟩⟩,⟨⟨p.2,⟨K,L⟩⟩,⟨⟨v,iX⟩,⟨iX,iX⟩⟩⟩⟩,⟨⟨⟨iX,⟨iX,iX⟩⟩,⟨iX,⟨iX,iX⟩⟩⟩,⟨⟨iX,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,iX⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private lemma ug{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(B:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(g:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have U:=s.nn
 have A:=s.intt
 have V:=s.mid oQ
 have o:=s.node oQ
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have c:=b.floor.second g
 have W:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have F:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have K:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have L:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-A;omega
 have S:0<=i:=by clear*-U;omega
 have r:0<=m:=by clear*-mn;omega
 have h:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-B;omega
 have u:0<=H:=by clear*-V;omega
 have v:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have M:0<=(BG 2 τ):=by unfold BG;split_ifs<;>omega
 have N:0<=(BG 2 τ)-τ+2:=by unfold BG;split_ifs<;>omega
 have k:0<=y/\0<=1-y:=by clear*-o;split_ifs at o<;>omega
 have w:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-o;split_ifs at o<;>omega
 have l:0<=a-1/\0 <=-(a-1):=by clear*-sim;omega
 have x:0<=φ+1:=by clear*-c;omega
 have O:0<=(3*a+1)-(3*a+1)/\0 <=-((3*a+1)-(3*a+1)):=by omega
 have P:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have Q:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have R:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have z:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-b g ha;by_cases C:uiu a ρ τ y t
  ·have law:=(b.law C).second g
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at C
  omega
 have T:0<=(BG 2 τ):=by have n:=s.ht;clear*-n;unfold BG;split_ifs<;>omega
 have G:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-B;omega
 have I:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have p:=s.intt;clear*-p;omega
 have J:0<=τ:=by exact s.ht
 have e:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have p:=b.floor.firstEven oT;unfold zz at p;clear*-p;omega
 have D:0<=3-τ \/ 0<=τ-5\/0<=(BG 2 τ)-τ:=by have n:=s.ht;clear*-n;unfold BG;split_ifs<;>omega
 have E:0<=7-τ \/ 0<=τ-9\/0<=(BG 2 τ)-τ:=by have n:=s.ht;clear*-n;unfold BG;split_ifs<;>omega
 by_contra! f
 have q:0 <=-1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-f;omega
 exact Hc 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 10 (_L (ρ)) (_B 11 (_L (φ)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (jJ (_n 0) (_v 0))) (_B 2 (_L (jJ (_n 0) (_s (_n 1) (_v 0)))) (_L (jJ (_n 0) (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4)))))) (_B 4 (_L (jJ (_n 0) (_g (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4))))) (_B 5 (_L (jJ (_n 0) (_v 5))) (_L (jJ (_n 0) (_v 6)))))) (_B 9 (_B 7 (_L (jJ (_n 0) (_s (_v 7) (_m 2 (_v 8))))) (_B 8 (_L (jJ (_n 0) (_g (_s (_v 7) (_m 2 (_v 8)))))) (_L (jJ (_n 0) (_v 3))))) (_B 11 (_B 10 (_L (jJ (_n 0) (_s (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_n 16)))) (_L (jJ (_n 0) (_v 4)))) (_B 12 (_L (jJ (_n 0) (_s (_n 1) (_v 4)))) (_L (jQ (Bp (jJ (_n 0) (_g (_v 7))) (jJ (_n 0) (_g (_v 4)))) (Bp (jJ (_n 0) (_s (_v 7) (_n 1))) (jJ (_n 0) (_s (_v 4) (_n 1)))))))))) (_B 19 (_B 16 (_B 14 (_L (jJ (_n 0) (_s (_v 2) (_n 1)))) (_B 15 (_L (jJ (_n 0) (_g (_s (_v 2) (_n 1))))) (_L (jJ (_n 0) (_a (_v 10) (_n 1)))))) (_B 17 (_L (jQ (jJ (_n 0) (_g (_v 7))) (jQ (jJ (_n 0) (_s (_g (_v 1)) (_n 1))) (jQ (jJ (_n 0) (_s (_s (_s (_n 1) (_v 2)) (_v 9)) (_m 6 (_v 7)))) (jQ (jJ (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4))) (_n 1))) (jQ (jJ (_n 0) (_s (_g (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 1))) (jQ (jJ (_n 0) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_m 2 (_v 10)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_m 2 (_v 1))) (_n 3)) (_a (_m 3 (_v 2)) (_n 1)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_m 2 (_v 10)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_m 2 (_v 1))) (_n 3)) (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_v 1)) (_n 1)) (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)))) (jQ (jJ (_n 0) (_s (_a (_a (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_v 1)) (_n 1)) (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))))) (jJ (_n 0) (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))))))))))))))) (_B 18 (_L (jJ (_n 0) (_s (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_m 2 (_v 11))))) (_L (jJ (_n 0) (_s (_m 2 (_v 11)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))))))) (_B 22 (_B 20 (_L (jJ (_n 0) (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7)))) (_m 1470912 (_v 3))) (_m 316136 (_v 4))) (_m 1468734 (_v 7))) (_m 1562000 (_v 10))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) (_m 1003588 (_v 0))) (_n 3936928))))) (_B 21 (_L _0) (_L _0))) (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0)))))) (_E (_v 1) 0 (_V 5 0x2140102010d010a0108) (_J 12 (_V 11 Wg) (_E (_v 8) 0 (_V 3 0x216010c0107) (_J 16 (_Z 12 16) (_J 16 (_Z 16 20) (_J 16 (_V 5 0x40029614100c0d01098006) (_J 16 (_V 6 0x101605100c0d0f1501090806) (_J 16 (_V 5 0x81601140110010b0406) (_J 16 (_V 6 0x6016141414100c0d01093006) (_J 16 (_V 11 (ua Wg 54 0x4ac1010702000000006486100026f2a6400440000000002f9320000128e78001e0018fe00121c84a800f)) (_J 16 (_E (_v 3) 0 (_E (_v 11) (-1) (_E (_v 9) 1 (_V 5 0x14191016080e01090806) (_V 11 0x9d3c940e640ddd703842fab200e0cf504403812fab200e41941e2038d7bb5c00e2c1aaabc3892a1be00e2036d9f03850413)) (_V 12 (ua Wg 54 0xc0f4400e6004ac1010702000000006486100021885d40038b8ddc00014dd6f800141fbc6001d76131e00761c84a800f))) (_E (_v 1) 1 (_V 5 0x21801170102010d0115) (_E (_v 11) (-1) (_V 12 0x4e9e4a04990150df0012603775c038401671c00120fd41100381beac800e4139c83038d01fa09ec122d07e7843899d3c940e48db67c03851013) (_V 13 (ub Wg 351 0x181e8801cc9671c0073002560808381 54 0x46256000018e188001e76131e00761c84a800f))))) (_J 16 (_V 12 (ua Wg 54 0x4595040e5bc4d22879f371f041c64861000204ba8c004456dee000212a328006c5e749001c1cefc600109861a800f)) (_J 16 (_V 11 Wk) (_J 16 (_V 10 (ua (uc Wk 38 334 0x4fc5) 1 0x3a9cb000297056800042ba028000af4e61001cd8c43a001813f)) (_E (_v 11) (-1) (_E (_v 9) 1 (_V 5 0x14181016080e01090806) (_V 10 0x274f25039803775c0e10f504403815f56400e4016c52038d4c0aa00e2c1aaabc38959c7000e2036d9f03850413)) (_V 12 (ub Wk 358 0xc0f4400e5c0767e2007 74 0x7cdeb840000717f000000574050001760be00067b3f1))))))))))))))))) 20 ⟨⟨⟨⟨K.1,⟨K.2,L.1⟩⟩,⟨L.2,⟨S,r⟩⟩⟩,⟨⟨h.1,⟨h.2,u⟩⟩,⟨⟨v,k.1⟩,⟨k.2,w⟩⟩⟩⟩,⟨⟨⟨l.1,⟨l.2,x⟩⟩,⟨z,⟨e.1,e.2⟩⟩⟩,⟨⟨q,⟨iX,iX⟩⟩,⟨⟨iX,iX⟩,⟨iX,iX⟩⟩⟩⟩⟩ (by decide+kernel)
private lemma uh{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (Q:aa8 j a ρ τ y t φ)(F:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wc:=s.intt
 have mh:=s.mid oQ
 have wa:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have R:=Q.floor.second F
 have ze:=Q.floor.firstEven oT
 unfold zz at ze
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have P:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have w:0<=(a%2)/\0<=1-(a%2):=by omega
 have J:0<=a-(a%2):=by clear*-ha;omega
 have u:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-wc;omega
 have L:0<=a:=by clear*-ha;omega
 have S:0<=τ:=by clear*-ht;omega
 have p:0<=i:=by clear*-hn;omega
 have f:0<=m:=by clear*-mn;omega
 have N:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-dv;omega
 have wd:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have g:0<=H:=by clear*-mh;omega
 have v:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have wk:0<=(BG 2 τ):=by unfold BG;split_ifs<;>omega
 have wl:0<=(BG 2 τ)-τ+2:=by unfold BG;split_ifs<;>omega
 have l:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have c:0 <= -τ \/ 0 <=-y:=by clear*-yu;omega
 have A:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-Bk;omega
 have wm:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0 <=-(a%2)\/0 <= -ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have O:0<=τ-(2)\/0<=(0)-τ \/ 0<=(8*a+20*ρ-8*τ)-(5)\/0<=(3)-(8*a+20*ρ-8*τ)\/0<=H-1:=by clear*-e1 mh;omega
 have h:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0 <=-a:=by have wb:=s.ht;clear*-d e0 wb;omega
 have k:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-wa;omega
 have x:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have V:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have C:0<=φ+t-2*(t/2):=by clear*-R;omega
 have B:0<=φ+1:=by clear*-R;omega
 have wn:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have wo:0<=(3*a+1)-(3*a+1)/\0 <=-((3*a+1)-(3*a+1)):=by omega
 have wp:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have wq:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have wr:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have b:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-Q F ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(Q.law eq).second F
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at eq
  omega
 have ws:0<=(BG 2 τ):=by have hh:=s.ht;clear*-hh;unfold BG;split_ifs<;>omega
 have wg:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have wh:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have wi:0<=τ:=by exact s.ht
 have wj:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=Q.floor.firstEven oT;unfold zz at xx;clear*-xx;omega
 have we:0<=3-τ \/ 0<=τ-5\/0<=(BG 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold BG;split_ifs<;>omega
 have wf:0<=7-τ \/ 0<=τ-9\/0<=(BG 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold BG;split_ifs<;>omega
 by_contra! W
 have e:0 <=-1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-W;omega
 obtain n|n:=lt_or_ge φ 0
 ·obtain G|G:=lt_or_ge (t/2) 0
  ·linarith only[g,l,V,u,L,G]
  ·obtain h|h|h:=h
   ·obtain r|r:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·obtain q|q:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain o|o:=lt_or_ge τ 1
      ·linarith only[l,h,x,L,r,o]
      ·obtain c|c:=c
       ·linarith only[c,o]
       ·obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
        ·linarith only[b,o]
        ·linarith only[g,l,b,u,L]
        ·linarith only[e,f,c,h,C,b,J,u,p,n,G,o]
        ·linarith only[e,f,l,h,C,b,J,u,p,n,G,o]
        ·linarith only[c,C,b,n,G,o]
        ·linarith only[e,f,c,h,C,b,J,u,p,n,G,o]
        ·obtain A|A:=A
         ·obtain k|k|k:=k
          ·obtain z|z:=lt_or_ge (τ/2) 1
           ·linarith only[N,z,o]
           ·linarith only[N,c,A,b,z,q]
          ·linarith only[e,f,g,c,k,B,w,b,p,o]
          ·linarith only[e,f,g,c,k,B,w,b,p,o]
         ·obtain D|D:=lt_or_ge (τ/2) 1
          ·linarith only[N,o,D]
          ·linarith only[e,f,N,c,A,B,w,b,p,q,D]
        ·linarith only[e,f,c,h,C,b,J,u,p,n,G,o]
        ·linarith only[e,f,l,h,w,b,J,u,p,n,o]
        ·linarith only[c,x,b,n,r,o]
        ·linarith only[c,b,n,o]
        ·linarith only[x,b,n,r]
     ·obtain c|c:=c
      ·linarith only[l,c,h,x,L,r]
      ·obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
       ·linarith only[l,h,x,b,L,r]
       ·linarith only[g,l,b,u,L]
       ·linarith only[e,f,g,l,C,B,w,b,u,p,G,q]
       ·linarith only[e,f,l,C,w,b,J,u,p,n,G,q]
       ·linarith only[e,f,g,c,C,B,w,b,p,G,q]
       ·linarith only[e,f,g,c,C,B,w,b,u,p,G,q]
       ·obtain M|M:=lt_or_ge (τ/2) 1
        ·linarith only[N,l,h,x,L,r,M]
        ·obtain k|k|k:=k
         ·obtain D|D:=lt_or_ge t 3
          ·obtain z|z:=lt_or_ge (a/2) 2
           ·linarith only[e,f,N,g,c,P,B,w,b,p,z,M]
           ·linarith only[e,f,N,g,c,P,B,b,u,p,z,M,D]
          ·linarith only[e,f,N,c,k,B,w,b,u,p,M,D]
         ·linarith only[e,f,N,g,c,k,B,w,b,p,M]
         ·linarith only[e,f,N,g,c,k,B,w,b,p,M]
       ·linarith only[e,f,g,c,C,w,b,u,p,n,G,q]
       ·linarith only[e,f,g,l,C,B,w,b,u,p,G,q]
       ·linarith only[e,f,c,x,C,w,b,u,p,n,G,r,q]
       ·linarith only[e,f,c,x,C,w,b,u,p,n,G,r,q]
       ·linarith only[x,b,n,r]
    ·obtain q|q:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain o|o:=lt_or_ge t 2
      ·linarith only[e,f,g,l,x,B,w,u,S,p,r,o]
      ·obtain E|E:=lt_or_ge (t/2) 1
       ·linarith only[V,o,E]
       ·obtain k|k|k:=k
        ·linarith only[e,f,h,k,x,C,B,w,u,L,p,r,E]
        ·obtain I|I:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[h,I]
         ·obtain D|D:=lt_or_ge ρ (-1)
          ·obtain z|z:=lt_or_ge a 6
           ·linarith only[h,S,z,D]
           ·obtain K|K:=lt_or_ge (a+y+ρ-2*τ) 5
            ·linarith only[g,k,S,z,K,q]
            ·obtain T|T:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             ·linarith only[g,k,x,S,z,T,q]
             ·linarith only[g,l,k,x,S,T,q]
          ·linarith only[e,f,l,k,C,w,u,p,n,q,E,D]
        ·linarith only[e,f,g,l,k,C,w,u,S,p,n,E]
     ·obtain o|o:=lt_or_ge ρ 0
      ·obtain E|E:=lt_or_ge a 4
       ·linarith only[S,q,o,E]
       ·obtain M|M:=lt_or_ge (a/2) 2
        ·linarith only[P,w,E,M]
        ·obtain I|I:=lt_or_ge t 3
         ·linarith only[e,f,g,l,P,B,u,p,q,o,M,I]
         ·obtain D|D:=lt_or_ge (a/2) 3
          ·obtain c|c:=c
           ·linarith only[e,f,g,c,P,B,w,u,p,q,I,D]
           ·linarith only[e,f,c,P,x,B,w,u,p,r,q,I,D]
          ·obtain z|z:=lt_or_ge t 4
           ·obtain k|k|k:=k
            ·linarith only[e,f,l,P,k,B,u,p,z,o,E,D]
            ·linarith only[e,f,g,l,P,k,B,u,p,z,q,D]
            ·linarith only[e,f,g,l,P,k,B,u,p,z,q,D]
           ·obtain K|K:=lt_or_ge (a/2) 4
            ·obtain c|c:=c
             ·linarith only[e,f,g,c,P,B,w,u,p,z,K,q]
             ·obtain k|k|k:=k
              ·linarith only[e,f,l,P,h,k,B,w,p,o,D]
              ·linarith only[e,f,c,P,k,B,w,u,p,z,K,q]
              ·linarith only[e,f,c,P,k,B,w,u,p,z,K,q]
            ·obtain A|A:=A
             ·obtain c|c:=c
              ·linarith only[e,f,g,c,A,P,B,w,p,K,q]
              ·obtain k|k|k:=k
               ·linarith only[e,f,l,P,h,k,B,w,p,K,o]
               ·linarith only[e,f,g,c,A,P,k,B,w,p,K]
               ·linarith only[e,f,g,c,A,P,k,B,w,p,K]
             ·linarith only[e,f,l,A,P,h,B,w,p,K,o]
      ·linarith only[e,f,g,l,x,B,w,S,p,r,o]
   ·obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
    ·linarith only[h,b]
    ·linarith only[g,l,b,u,L]
    ·linarith only[v,h,b,L]
    ·linarith only[v,l,h,b,L]
    ·linarith only[g,l,h,b,u,L]
    ·linarith only[v,h,C,b,L,n,G]
    ·obtain c|c:=c
     ·linarith only[c,h]
     ·obtain o|o:=lt_or_ge (τ/2) 1
      ·linarith only[N,h,o]
      ·obtain E|E:=lt_or_ge (t/2) 1
       ·linarith only[e,f,N,g,c,V,B,w,b,u,p,o,E]
       ·obtain A|A:=A
        ·obtain k|k|k:=k
         ·linarith only[e,f,N,c,k,C,B,w,b,u,p,o,E]
         ·linarith only[e,f,N,g,c,k,B,w,b,p,o]
         ·linarith only[e,f,N,g,c,k,B,w,b,p,o]
        ·linarith only[e,f,N,c,A,C,B,w,b,u,p,o,E]
    ·obtain c|c:=c
     ·linarith only[c,h]
     ·linarith only[e,f,v,c,h,w,b,u,L,p,n]
    ·linarith only[e,f,v,l,h,w,b,u,L,p,n]
    ·obtain c|c:=c
     ·linarith only[c,h]
     ·obtain k|k|k:=k
      ·linarith only[e,f,g,c,h,k,w,b,p,n]
      ·linarith only[e,f,g,c,h,k,B,w,b,p]
      ·linarith only[e,f,g,c,h,k,B,w,b,p]
    ·linarith only[l,h,b,n]
    ·obtain c|c:=c
     ·linarith only[c,h]
     ·obtain k|k|k:=k
      ·linarith only[e,f,g,c,h,k,w,b,p,n]
      ·linarith only[e,f,g,c,h,k,B,w,b,p]
      ·linarith only[e,f,g,c,h,k,B,w,b,p]
   ·obtain c|c:=c
    ·linarith only[e,f,v,l,c,h,C,J,u,p,n,G]
    ·obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
     ·linarith only[e,f,v,c,h,C,b,J,u,p,n,G]
     ·linarith only[g,l,b,u,L]
     ·linarith only[e,f,v,c,h,C,b,J,u,p,n,G]
     ·linarith only[e,f,v,l,h,C,b,J,u,p,n,G]
     ·linarith only[e,f,v,c,h,C,b,J,u,p,n,G]
     ·linarith only[e,f,v,c,h,C,b,J,u,p,n,G]
     ·linarith only[e,f,v,c,h,C,b,J,u,p,n,G]
     ·linarith only[e,f,v,c,h,C,b,J,u,p,n,G]
     ·linarith only[e,f,v,c,h,C,b,J,u,p,n,G]
     ·linarith only[e,f,v,c,h,C,b,J,u,p,n,G]
     ·linarith only[e,f,v,c,h,C,b,J,u,p,n,G]
     ·linarith only[e,f,v,c,h,C,b,J,u,p,n,G]
 ·obtain A|A:=A
  ·obtain h|h|h:=h
   ·obtain r|r:=lt_or_ge a 1
    ·obtain q|q:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain o|o:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
       ·linarith only[e,f,g,l,h,b,J,p,n,r]
       ·linarith only[g,l,b,u,L]
       ·linarith only[l,h,x,b,L,o]
       ·linarith only[l,h,x,b,L,o]
       ·linarith only[g,l,h,x,b,u,L,o]
       ·linarith only[g,l,h,x,b,u,L,o]
       ·linarith only[b,q]
       ·obtain c|c:=c
        ·linarith only[e,f,g,l,c,h,J,p,n,r]
        ·clear*-e ha ht mn hn wc mh yl yh yu dv d mi n r q o c h b ze;omega
       ·linarith only[e,f,g,l,h,x,b,J,u,L,p,o]
       ·linarith only[e,f,g,l,h,x,b,J,L,p,o]
       ·linarith only[e,f,g,l,h,x,b,J,L,p,o]
       ·linarith only[e,f,g,l,h,x,b,J,p,r,o]
      ·linarith only[x,q,o]
     ·obtain c|c:=c
      ·linarith only[e,f,g,l,c,h,J,p,n,r]
      ·linarith only[e,f,g,c,h,J,p,n,r,q]
    ·obtain q|q:=lt_or_ge t 1
     ·linarith only[g,l,u,r,q]
     ·obtain o|o:=lt_or_ge ρ 0
      ·obtain E|E:=lt_or_ge (ρ/2) 0
       ·obtain M|M:=lt_or_ge (a%2) 1
        ·obtain c|c:=c
         ·linarith only[e,f,g,l,c,h,p,n,M]
         ·obtain k|k|k:=k
          ·linarith only[e,f,g,l,A,k,p,n,o,M]
          ·linarith only[e,f,g,c,A,k,p,n,o,M]
          ·linarith only[e,f,g,c,A,k,p,n,o,M]
        ·obtain I|I:=lt_or_ge y 1
         ·obtain D|D:=lt_or_ge t 2
          ·linarith only[g,l,h,u,S,o,D]
          ·obtain k|k|k:=k
           ·linarith only[e,f,l,h,k,w,p,n,r,o]
           ·linarith only[e,f,g,A,k,w,u,p,n,I,D]
           ·linarith only[e,f,g,A,k,w,u,p,n,I,D]
         ·obtain D|D:=lt_or_ge (t/2) 1
          ·linarith only[g,h,V,u,S,o,I,D]
          ·obtain z|z:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           ·obtain c|c:=c
            ·linarith only[c,h,x,z,o,I]
            ·linarith only[c,I]
           ·obtain K|K:=lt_or_ge (2*a+5*ρ-2*τ) 1
            ·linarith only[l,A,x,S,z,K]
            ·obtain c|c:=c
             ·linarith only[e,f,g,c,w,p,n,K,I]
             ·linarith only[c,I]
       ·linarith only[wd,o,E]
      ·obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
       ·linarith only[e,f,g,l,w,b,p,n,r,o]
       ·linarith only[b,q]
       ·linarith only[e,f,g,w,b,u,p,n,r,q,o]
       ·linarith only[l,b,r,o]
       ·linarith only[e,f,g,l,w,b,u,p,n,r,o]
       ·linarith only[e,f,g,w,b,u,p,n,r,q,o]
       ·obtain c|c:=c
        ·linarith only[e,f,g,l,c,w,p,n,r,o]
        ·linarith only[e,f,g,c,w,b,u,p,n,q,o]
       ·obtain c|c:=c
        ·linarith only[e,f,g,l,c,w,p,n,r,o]
        ·obtain I|I:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[h,I]
         ·linarith only[e,f,c,w,b,u,p,r,q,o,I]
       ·linarith only[e,f,g,h,w,b,u,p,r,q,o]
       ·obtain c|c:=c
        ·linarith only[e,f,g,l,c,w,p,n,r,o]
        ·linarith only[e,f,c,w,b,u,p,n,r,q,o]
       ·obtain c|c:=c
        ·linarith only[e,f,g,l,c,w,p,n,r,o]
        ·linarith only[e,f,c,w,b,u,p,n,r,q,o]
       ·obtain c|c:=c
        ·linarith only[e,f,g,l,c,w,p,n,r,o]
        ·obtain k|k|k:=k
         ·linarith only[e,f,g,c,k,w,b,u,p,q,o]
         ·linarith only[e,f,g,c,k,w,b,u,p,q,o]
         ·linarith only[e,f,g,c,k,w,b,u,p,q,o]
   ·obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
    ·linarith only[h,b]
    ·linarith only[g,l,b,u,L]
    ·linarith only[v,h,b,L]
    ·linarith only[v,l,h,b,L]
    ·linarith only[g,l,h,b,u,L]
    ·linarith only[g,v,l,h,b,u,L]
    ·obtain c|c:=c
     ·linarith only[c,h]
     ·obtain k|k|k:=k
      ·linarith only[e,f,g,c,h,k,w,b,p,n]
      ·linarith only[e,f,g,c,h,k,w,b,p,n]
      ·linarith only[e,f,g,c,h,k,w,b,p,n]
    ·obtain q|q:=lt_or_ge (τ/2) 1
     ·linarith only[N,h,q]
     ·obtain c|c:=c
      ·linarith only[c,h]
      ·linarith only[e,f,N,g,v,c,w,b,J,u,p,q]
    ·obtain c|c:=c
     ·linarith only[c,h]
     ·linarith only[e,f,g,c,A,h,w,b,J,u,p]
    ·obtain c|c:=c
     ·linarith only[c,h]
     ·obtain k|k|k:=k
      ·linarith only[e,f,g,c,A,h,k,w,b,p]
      ·linarith only[e,f,g,c,h,k,w,b,p,n]
      ·linarith only[e,f,g,c,h,k,w,b,p,n]
    ·linarith only[e,f,g,v,l,h,w,b,p]
    ·obtain c|c:=c
     ·linarith only[c,h]
     ·obtain k|k|k:=k
      ·linarith only[e,f,g,c,h,k,w,b,J,p]
      ·linarith only[e,f,g,c,h,k,w,J,p,n]
      ·linarith only[e,f,g,c,h,k,w,J,p,n]
   ·obtain r|r:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[e,f,g,v,l,h,J,u,p,n,r]
    ·obtain q|q:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain o|o:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
       ·linarith only[e,f,g,v,l,h,b,J,p,n]
       ·linarith only[g,l,b,u,L]
       ·linarith only[v,l,x,b,L,o]
       ·linarith only[v,l,x,b,L,o]
       ·linarith only[b,r]
       ·linarith only[g,v,l,x,b,u,L,o]
       ·linarith only[b,q]
       ·obtain M|M:=lt_or_ge ρ 1
        ·linarith only[e,f,g,v,l,h,J,p,n,M]
        ·obtain c|c:=c
         ·linarith only[e,f,g,l,c,w,L,p,n,M]
         ·linarith only[e,f,g,v,c,b,J,u,L,p,M]
       ·linarith only[e,f,g,v,l,x,b,J,u,L,p,o]
       ·linarith only[e,f,g,v,l,x,b,J,L,p,o]
       ·linarith only[e,f,g,v,l,x,b,J,L,p,o]
       ·linarith only[e,f,g,v,l,h,x,b,J,p,o]
      ·linarith only[x,q,o]
     ·obtain c|c:=c
      ·linarith only[e,f,g,v,l,c,h,J,p,n]
      ·linarith only[e,f,g,c,h,J,u,p,n,r,q]
  ·obtain U|U:=lt_or_ge (t+4*τ-y) 1
   ·linarith only[e,f,g,v,l,A,J,u,p,n,U]
   ·obtain r|r:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain q|q:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
      ·linarith only[e,f,g,v,l,x,b,J,p,n,q]
      ·linarith only[g,l,b,u,L]
      ·linarith only[v,l,x,b,L,q]
      ·linarith only[v,l,x,b,L,q]
      ·linarith only[b,U]
      ·linarith only[g,v,l,x,b,u,L,q]
      ·linarith only[b,r]
      ·obtain E|E:=lt_or_ge ρ 1
       ·linarith only[e,f,v,l,A,x,w,b,u,p,q,E]
       ·obtain c|c:=c
        ·linarith only[e,f,g,l,c,w,L,p,n,E]
        ·linarith only[e,f,g,v,c,b,J,u,L,p,E]
      ·linarith only[e,f,g,v,l,x,b,J,u,L,p,q]
      ·linarith only[e,f,g,v,l,x,b,J,L,p,q]
      ·linarith only[e,f,g,v,l,x,b,J,L,p,q]
      ·linarith only[e,f,g,l,A,x,w,b,J,p,q]
     ·linarith only[x,r,q]
    ·obtain c|c:=c
     ·linarith only[e,f,g,v,l,c,A,J,p,n]
     ·obtain h|h|h:=h
      ·obtain E|E:=lt_or_ge a 1
       ·linarith only[e,f,g,c,J,u,p,n,U,r,E]
       ·obtain O|O|O|O|O:=O
        ·linarith only[e,f,g,c,A,O,w,p,n,r]
        ·linarith only[e,f,g,l,A,O,w,p,n,E]
        ·obtain I|I:=lt_or_ge t 1
         ·linarith only[g,l,u,E,I]
         ·linarith only[e,f,c,A,O,w,u,p,n,r,I]
        ·obtain I|I:=lt_or_ge (t+4*τ-y) 2
         ·linarith only[e,f,l,A,O,w,u,p,n,E,I]
         ·obtain D|D:=lt_or_ge t 1
          ·linarith only[g,l,u,E,D]
          ·obtain z|z:=lt_or_ge τ 1
           ·linarith only[e,f,c,A,h,w,u,p,n,z,D]
           ·linarith only[e,f,c,A,O,w,p,n,z,r]
        ·linarith only[e,f,c,A,O,h,w,p,n,r]
      ·linarith only[e,f,g,c,A,h,w,p,n,r]
      ·linarith only[e,f,g,c,h,J,u,p,n,U,r]
lemma llH{j:ℕ}(d:j=1):
 dgR ⟨316136,1470912,0,316136,-1468734,0,1562000⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=ud s c b d
  norm_num[ulU,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=ue s c b d
  norm_num[ulU,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=uf s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[ulU,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=ug s c b d
  norm_num[ulU,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=uh s c b d
  norm_num[ulU,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
end ufn.Nq
namespace ufn.Nq
open ubQ.ajb
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bmy:tK:=⟨5302395,1968391,7480163,100359,107903,728414,426875⟩
lemma ivB(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 U y ρ τ φ:ℤ)(hh:ccv H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 U y ρ τ φ):
 0<=1595952*H+2404048*a+107903*i+426875*m-100359*x1+1994936*U+1264*y+6010120*ρ-3999994*τ+5302395:=by
 obtain⟨_,_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,d,⟨Fk,f18_1⟩,f19,c,_,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,_,_,_,_,_,_,_,_,⟨g2,_⟩,_,⟨g4,g4_1⟩,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! T
 have b:0 <=-1595952*H-2404048*a-107903*i-426875*m+100359*x1-1994936*U-1264*y-6010120*ρ+3999994*τ-5302396:=by clear*-T;omega
 obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
 ·linarith only[b,f10,f13,oK,jW,Fk,f19,f4_1,f9]
 ·obtain c|c|c|c:=c
  ·linarith only[f19,c]
  ·obtain q|q:=lt_or_ge x3 1
   ·obtain x|x:=lt_or_ge x7 (-1)
    ·linarith only[f12_1,oK,f19_1,c,f27_1,f6,q,x]
    ·obtain S|S:=lt_or_ge a 2
     ·obtain V|V:=lt_or_ge t 1
      ·obtain W|W:=lt_or_ge ρ 1
       ·obtain h6|h6:=lt_or_ge x7 0
        ·linarith only[oK,f19_1,c,f27_1,f6,W,h6]
        ·linarith only[f13,f19,f27,f6,V,W,h6]
       ·obtain h7|h7:=lt_or_ge x2 2
        ·linarith only[b,f10,f11_1,f13,jW,f19_1,f5,f7,f9,W,h7]
        ·linarith only[f11,f12_1,f13,f27,f6,q,x,V,h7]
      ·obtain F|F:=lt_or_ge x5 (-2)
       ·obtain h9|h9:=lt_or_ge U 1
        ·linarith only[b,f10,oK,kI,f19_1,f25_1,f27,f5,f6_1,f9,x,F,h9]
        ·obtain r|r:=lt_or_ge τ 5
         ·linarith only[b,f10,oK,f19_1,f25_1,f27,f5,f6_1,f9,r,x,F,h9]
         ·linarith only[b,f10,oK,f18_1,f27,f6_1,f9,g10_1,g2,r,x,S,h9]
       ·obtain k|k:=lt_or_ge x6 1
        ·linarith only[f26_1,k,V]
        ·obtain s|s:=lt_or_ge x7 0
         ·linarith only[f25,f26,f27_1,k,s,F]
         ·linarith only[b,f10,oK,jW,f18_1,f26,f27,f5,f6_1,f9,k,s,S]
     ·obtain f|f:=lt_or_ge x6 1
      ·linarith only[f13,f19_1,f26_1,f6,f,S]
      ·obtain u|u:=lt_or_ge x9 1
       ·linarith only[g10_1,u,S]
       ·obtain e|e:=lt_or_ge x3 0
        ·linarith only[b,f10,f12_1,oK,jW,f19_1,c,f4_1,f9,g2,u,e]
        ·obtain l|l:=lt_or_ge x5 (-2)
         ·obtain v|v:=lt_or_ge ρ 1
          ·linarith only[b,f10,oK,kI,f19_1,c,f25_1,f4_1,f9,l,v]
          ·obtain w|w:=lt_or_ge x4 2
           ·linarith only[f19_1,f24_1,f25_1,l,v,w,S]
           ·linarith only[b,f10,kI,f18_1,c,f24,f27,f4_1,f6_1,f9,g4_1,q,w,x]
         ·obtain g|g:=lt_or_ge x7 0
          ·linarith only[f25,f26,f27_1,f,l,g]
          ·obtain z|z:=lt_or_ge a 5
           ·obtain n|n:=lt_or_ge x9 2
            ·linarith only[b,f10,jW,f18_1,f26,f27,f6_1,f9,g10_1,g2,g4,f,e,g,n]
            ·obtain A|A:=lt_or_ge τ 4
             ·linarith only[b,f10,jW,f18_1,f26,f4,f6_1,f9,g2,g4,f,e,n,A]
             ·linarith only[b,f10,kI,f18_1,f27,f6_1,f9,g2,g4,e,g,z,n,A]
           ·obtain B|B:=lt_or_ge t 3
            ·linarith only[f13,f19_1,f6,z,B]
            ·linarith only[b,f10,kI,f18_1,c,f27,f4_1,f6_1,f9,g4,e,g,B]
   ·obtain h|h:=lt_or_ge x7 (-2)
    ·obtain d|d|d:=d
     ·linarith only[f13,oK,d,f19_1,f27_1,f6,f7,h]
     ·obtain C|C:=lt_or_ge x2 5
      ·linarith only[f11_1,d,C]
      ·obtain o|o:=lt_or_ge x4 3
       ·linarith only[f11,f24_1,C,o]
       ·obtain D|D:=lt_or_ge x3 2
        ·linarith only[b,f10,oK,kI,f19_1,c,f24,f4_1,f9,g4_1,o,D]
        ·obtain j|j:=lt_or_ge x5 (-9)
         ·obtain E|E:=lt_or_ge ρ 5
          ·linarith only[b,f10,oK,kI,f19_1,c,f25_1,f4_1,f9,j,E]
          ·obtain G|G:=lt_or_ge x3 3
           ·obtain I|I:=lt_or_ge x4 4
            ·linarith only[f19_1,f24_1,f25_1,f7,j,E,I]
            ·linarith only[b,f10,oK,kI,f19_1,c,f24,f4_1,f9,g4_1,G,I]
           ·obtain J|J:=lt_or_ge x7 (-6)
            ·obtain K|K:=lt_or_ge ρ 7
             ·linarith only[oK,f19_1,c,f27_1,f6,J,K]
             ·obtain L|L:=lt_or_ge x3 4
              ·obtain M|M:=lt_or_ge x2 10
               ·linarith only[b,f10,f11_1,f13,kI,f19_1,f5,f7,f9,K,M]
               ·linarith only[b,f10,f11,oK,kI,f19_1,c,f4_1,f9,g4_1,L,M]
              ·linarith only[b,f10,f12,f13,oK,kI,f19_1,f5,f7,f9,L]
            ·linarith only[b,f10,f12,f13,kI,f18_1,f27,f5,f6_1,f7,f9,G,J]
         ·obtain N|N:=lt_or_ge t 1
          ·linarith only[b,f10,f13,kI,f18_1,f24,f25,f5,f6,f9,o,j,N]
          ·obtain O|O:=lt_or_ge x6 1
           ·linarith only[f26_1,N,O]
           ·linarith only[b,f10,f12,kI,f18_1,c,f25,f26,f4_1,f6_1,f9,D,j,O]
     ·linarith only[b,f10,f13,oK,d,f19_1,f27_1,f5,f6,f7,f9,h]
    ·obtain P|P:=lt_or_ge U 2
     ·obtain Q|Q:=lt_or_ge x2 3
      ·obtain R|R:=lt_or_ge x5 (-2)
       ·linarith only[f11_1,f12,f19_1,f25_1,f7,q,Q,R]
       ·linarith only[b,f10,f12,f13,jW,f18_1,f25,f4,f5,f9,q,R]
      ·linarith only[f11,kI,P,Q]
     ·obtain p|p:=lt_or_ge x4 2
      ·linarith only[b,f10,f12,f13,f19_1,f24_1,f5,f7,f9,q,P,p]
      ·obtain d|d|d:=d
       ·linarith only[d,f24,p]
       ·linarith only[b,f10,f13,kI,d,f18_1,c,f27,f4_1,f6_1,f9,h]
       ·linarith only[b,f10,f12,f13,d,f18_1,f24,f27,f4_1,f6_1,f9,q,h,p]
  ·linarith only[b,f10,f13,jW,f19,f19_1,c,f5,f7,f9]
  ·linarith only[b,f10,f13,jW,f19,f19_1,c,f5,f7,f9]
lemma iwp{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=300506*((8*a+20*ρ-8*τ))+1595952*(H)+1264*(y)-1595946*(τ)+1994936*(Ce 4 τ)+107903*(i)+426875*(m)-100359*((a%2))+5302395:=by
 have d:=ivB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRm s c b)
 linarith only[d]
lemma ivC(H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ)(hh:ccw H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ):
 0<=1595952*H+2404048*a+107903*i+426875*m-100359*x1+1994936*xC+1264*y+6010120*ρ-3999994*τ+1968391:=by
 obtain⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,g,⟨Fk,f18_1⟩,f19,e,p,b,d,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,l,f,_,_,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,_,⟨g3,g3_1⟩,_,⟨g5,g5_1⟩,⟨g6,_⟩,_,_,_,_,⟨g11,g11_1⟩,_⟩:=hh
 by_contra! w6
 have c:0 <=-1595952*H-2404048*a-107903*i-426875*m+100359*x1-1994936*xC-1264*y-6010120*ρ+3999994*τ-1968392:=by clear*-w6;omega
 obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
 ·obtain d|⟨d,B⟩:=d
  ·obtain h1|h1:=lt_or_ge x4 0
   ·obtain p|p:=p
    ·linarith only[f19,p]
    ·obtain h2|h2:=lt_or_ge x9 1
     ·linarith only[f12_1,f13,Fk,f19,d,f34,f6,h1,h2]
     ·obtain h3|h3:=lt_or_ge x2 2
      ·obtain h4|h4:=lt_or_ge x7 1
       ·linarith only[f12_1,f13,f32_1,f34_1,f6,f8,h1,h2,h4]
       ·linarith only[c,f10,jW,f19,f19_1,d,f3,f32,f4_1,f6_1,f9,h3,h4]
      ·obtain h5|h5:=lt_or_ge t 2
       ·linarith only[f13,Fk,f6,g3,h3,h5]
       ·obtain h6|h6:=lt_or_ge x4 (-1)
        ·obtain h7|h7:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,Fk,p,f32_1,f6,f8,h6,h7]
         ·obtain h8|h8:=lt_or_ge x10 2
          ·linarith only[f12_1,Fk,f19,p,f32,f34,g11_1,h6,h7,h8]
          ·obtain h9|h9:=lt_or_ge x4 (-2)
           ·linarith only[c,f10,f12_1,f13,jW,Fk,f19,p,f4_1,f9,h9]
           ·obtain wk|wk:=lt_or_ge x6 3
            ·linarith only[c,f10,jW,Fk,f19,p,f31_1,f34_1,f4_1,f6_1,f9,g11,wk,h8]
            ·linarith only[c,f10,f13,jW,f19_1,f31,f4_1,f8,f9,g5,wk,h9]
        ·obtain w7|w7:=lt_or_ge x10 1
         ·linarith only[Fk,f19,d,f34,g11_1,g3,w7,h3,h5]
         ·obtain T|T:=lt_or_ge x1 1
          ·obtain U|U:=lt_or_ge H 0
           ·linarith only[c,f10,jW,f19,f19_1,f6_1,f9,g5,T,U,h5,h6]
           ·obtain wl|wl:=lt_or_ge ρ (-1)
            ·obtain wm|wm:=lt_or_ge a 5
             ·linarith only[p,f8,wl,wm]
             ·linarith only[c,f10,jW,Fk,f19,f9,g5,T,U,wm,h6]
            ·linarith only[c,f10,jW,Fk,f19,f3_1,f4,f9,U,wl,h3]
          ·linarith only[c,f10,f13,jW,Fk,f19,f3_1,f9,g5,T,h3,h6]
   ·linarith only[c,f10,f12,f13,jW,Fk,f19,f5,f7,f9,h1]
  ·linarith only[f19,B]
 ·obtain d|⟨d,B⟩:=d
  ·obtain e|e|e|e:=e
   ·linarith only[f19,e]
   ·obtain h|h:=lt_or_ge x4 1
    ·obtain V|V:=lt_or_ge t 1
     ·obtain wn|wn:=lt_or_ge x6 (-2)
      ·linarith only[f12_1,f19_1,e,d,f31_1,f6,h,V,wn]
      ·obtain wo|wo:=lt_or_ge x3 2
       ·obtain wp|wp:=lt_or_ge x5 1
        ·linarith only[f19,f30_1,wp]
        ·linarith only[f11_1,f30,wo,wp]
       ·linarith only[f11,f12_1,f13,f31,f6,h,V,wn,wo]
     ·obtain k|k:=lt_or_ge x7 1
      ·linarith only[f32_1,V,k]
      ·obtain b|b|b|b:=b
       ·obtain W|W:=lt_or_ge x6 (-2)
        ·linarith only[f12_1,f19_1,b,d,f31_1,h,W]
        ·obtain w8|w8:=lt_or_ge x10 0
         ·linarith only[f31,f32,f34,g11_1,k,W,w8]
         ·obtain wq|wq:=lt_or_ge x8 0
          ·linarith only[f31,f32,f33_1,k,W,wq]
          ·obtain wr|wr:=lt_or_ge x10 1
           ·obtain ws|ws:=lt_or_ge x5 1
            ·linarith only[f19,f30_1,ws]
            ·linarith only[f12_1,f18_1,b,f30,f33,f34,g11_1,h,wq,wr,ws]
           ·linarith only[c,f10,jW,f18_1,f19,b,d,f34_1,f5,f6_1,f9,g11,wr]
       ·obtain w9|w9:=lt_or_ge x10 0
        ·linarith only[f12_1,f19_1,e,b,f32,f34,g11_1,h,k,w9]
        ·obtain x|x:=lt_or_ge x8 0
         ·obtain xa|xa:=lt_or_ge xC 2
          ·linarith only[kI,f19_1,e,b,f32,f33_1,f6_1,k,x,xa]
          ·obtain wt|wt:=lt_or_ge τ 6
           ·linarith only[f19_1,e,b,f32,f33_1,f6_1,k,x,wt]
           ·linarith only[f12_1,f19_1,e,b,f33_1,f6,h,x,wt]
         ·obtain z|z:=lt_or_ge a 5
          ·obtain K|K:=lt_or_ge x10 1
           ·obtain L|L:=lt_or_ge x2 2
            ·obtain wu|wu:=lt_or_ge x3 2
             ·obtain wv|wv:=lt_or_ge x5 1
              ·linarith only[f19,f30_1,wv]
              ·linarith only[f11_1,f30,wu,wv]
             ·linarith only[f11,f12_1,f18_1,b,f33,f6_1,g3_1,h,x,L,wu]
            ·obtain ww|ww:=lt_or_ge x4 0
             ·linarith only[f12_1,f19_1,e,f32,f34,f6,g11_1,g3,k,K,L,ww]
             ·obtain wx|wx:=lt_or_ge τ 4
              ·obtain wy|wy:=lt_or_ge x3 2
               ·linarith only[f11_1,f12,f19_1,f32,f34,g11_1,g3,k,K,L,ww,wy]
               ·linarith only[f11,wx,wy]
              ·obtain wz|wz:=lt_or_ge t 3
               ·linarith only[c,f10,f13,jW,f18_1,f33,f3_1,f9,x,z,L,wx,wz]
               ·linarith only[f18_1,b,f6_1,z,wz]
           ·obtain wA|wA:=lt_or_ge x2 2
            ·linarith only[c,f10,jW,f18_1,f19,b,f34_1,f4_1,f6_1,f9,g11,g3_1,K,wA]
            ·linarith only[c,f10,jW,f18_1,e,b,f34_1,f3_1,f6_1,f9,g11,z,K,wA]
          ·obtain wB|wB:=lt_or_ge t 3
           ·linarith only[f13,f19_1,f6,z,wB]
           ·obtain wC|wC:=lt_or_ge x4 0
            ·linarith only[c,f10,f12_1,jW,f19_1,e,b,f4_1,f9,z,wC]
            ·obtain wD|wD:=lt_or_ge x7 2
             ·linarith only[f32_1,wB,wD]
             ·linarith only[c,f10,kI,f18_1,e,b,f32,f4_1,f6_1,f9,g5,wC,wD]
       ·obtain wE|wE:=lt_or_ge x3 2
        ·obtain wF|wF:=lt_or_ge x5 1
         ·linarith only[f19,f30_1,wF]
         ·linarith only[f11_1,f30,wE,wF]
        ·linarith only[f11,b,wE]
       ·obtain xb|xb:=lt_or_ge x10 0
        ·linarith only[f12_1,f19_1,e,d,f32,f34,f6,g11_1,h,k,xb]
        ·obtain M|M:=lt_or_ge x2 1
         ·obtain F|F:=lt_or_ge x6 (-2)
          ·linarith only[f12_1,f19_1,d,f31_1,g3_1,h,M,F]
          ·obtain xc|xc:=lt_or_ge x8 0
           ·linarith only[f31,f32,f33_1,k,F,xc]
           ·obtain wG|wG:=lt_or_ge x5 1
            ·linarith only[f19,f30_1,wG]
            ·linarith only[f12_1,f18_1,f30,f31,g3_1,h,M,F,wG]
         ·obtain s|s:=lt_or_ge ρ 1
          ·obtain wH|wH:=lt_or_ge x9 0
           ·linarith only[f19_1,e,d,f34,f6,s,wH]
           ·obtain N|N:=lt_or_ge x3 2
            ·obtain wI|wI:=lt_or_ge x5 1
             ·linarith only[f19,f30_1,wI]
             ·linarith only[f11_1,f30,N,wI]
            ·obtain wa|wa:=lt_or_ge x2 2
             ·linarith only[f11,d,g3_1,s,N,wa]
             ·obtain wb|wb:=lt_or_ge x6 (-1)
              ·obtain xd|xd:=lt_or_ge xC 1
               ·linarith only[kI,f19_1,d,f31_1,g3,wa,wb,xd]
               ·obtain wJ|wJ:=lt_or_ge x3 3
                ·linarith only[f11_1,f19_1,d,f31_1,g3,wa,wb,wJ]
                ·linarith only[c,f10,f11,kI,f18_1,e,b,f34_1,f4_1,f6_1,s,wH,wJ]
              ·obtain wc|wc:=lt_or_ge x7 2
               ·linarith only[f11,f19_1,e,f32_1,f6,s,N,wc]
               ·obtain wK|wK:=lt_or_ge x8 1
                ·linarith only[f31,f32,f33_1,wb,wc,wK]
                ·linarith only[c,f10,f11,kI,f18_1,e,b,f32,f33,f4_1,f6_1,N,wc,wK]
          ·obtain wL|wL:=lt_or_ge xC 2
           ·obtain wd|wd:=lt_or_ge x3 3
            ·obtain wM|wM:=lt_or_ge x8 0
             ·linarith only[f11_1,f19_1,f32,f33_1,g3,k,M,s,wd,wM]
             ·linarith only[c,f10,f11_1,jW,f18_1,b,f32,f33,f4_1,f6_1,k,s,wd,wM]
            ·linarith only[f11,kI,wL,wd]
           ·obtain wN|wN:=lt_or_ge x5 2
            ·linarith only[c,f10,f18_1,b,f30_1,f32,f3_1,f4,f6_1,k,M,s,wL,wN]
            ·linarith only[c,f10,f12_1,kI,f19_1,e,b,d,f30,f4_1,h,wN]
    ·obtain O|O:=lt_or_ge x5 2
     ·obtain we|we:=lt_or_ge x6 (-2)
      ·linarith only[f12,f19_1,f30_1,f31_1,f7,h,O,we]
      ·obtain wO|wO:=lt_or_ge τ 4
       ·linarith only[c,f10,f12,f13,jW,f19_1,f5,f7,f9,h,wO]
       ·obtain wP|wP:=lt_or_ge t 1
        ·linarith only[c,f10,f13,jW,f18_1,f31,f5,f6,f9,we,wO,wP]
        ·linarith only[c,f10,f12,jW,f18_1,f31,f4_1,f6_1,f9,gdv,h,O,we,wP]
     ·obtain g|g|g:=g
      ·linarith only[g,f30,O]
      ·obtain wQ|wQ:=lt_or_ge x3 5
       ·linarith only[f11_1,g,wQ]
       ·obtain P|P:=lt_or_ge x5 3
        ·linarith only[f11,f30_1,wQ,P]
        ·obtain Q|Q:=lt_or_ge x8 (-4)
         ·obtain wR|wR:=lt_or_ge x3 7
          ·linarith only[f11_1,f13,f19_1,d,f33_1,f6,f7,Q,wR]
          ·obtain wS|wS:=lt_or_ge x5 4
           ·linarith only[f11,f30_1,wR,wS]
           ·obtain wT|wT:=lt_or_ge x11 2
            ·linarith only[kI,f30,gC,wS,wT]
            ·obtain wf|wf:=lt_or_ge x9 (-15)
             ·obtain wU|wU:=lt_or_ge x4 4
              ·linarith only[f12_1,f19_1,e,d,f34,f6,wf,wU]
              ·obtain wV|wV:=lt_or_ge x3 11
               ·linarith only[f11_1,f12,f13,f19_1,f34,f6,f7,wf,wU,wV]
               ·obtain wW|wW:=lt_or_ge x5 6
                ·linarith only[f11,f30_1,wV,wW]
                ·obtain wX|wX:=lt_or_ge x11 3
                 ·linarith only[kI,f30,gC,wW,wX]
                 ·linarith only[c,f10,f13,kI,f19_1,e,d,f5,f9,gC_1,wX]
             ·obtain wY|wY:=lt_or_ge x8 (-7)
              ·linarith only[f33_1,f34_1,wf,wY]
              ·linarith only[c,f10,f13,kI,f18_1,e,f33,f4_1,f6_1,f9,gC_1,wT,wY]
         ·obtain xe|xe:=lt_or_ge x10 (-2)
          ·linarith only[f13,f19_1,f33,f34,f6,f7,g11_1,Q,xe]
          ·obtain wg|wg:=lt_or_ge x4 2
           ·linarith only[c,f10,kI,f19_1,e,d,f30,f4_1,f9,g5_1,P,wg]
           ·obtain A|A:=lt_or_ge x6 (-8)
            ·obtain R|R:=lt_or_ge x3 7
             ·obtain xf|xf:=lt_or_ge x10 (-1)
              ·obtain wZ|wZ:=lt_or_ge x1 1
               ·obtain w0|w0:=lt_or_ge x2 1
                ·linarith only[c,f10,kI,f18_1,d,f3,f33,f6_1,f9,g6,P,Q,wZ,w0]
                ·linarith only[f11_1,f12,f19_1,f31_1,g3,wg,A,R,w0]
               ·linarith only[f11_1,f19_1,d,f31_1,f5,A,R,wZ]
              ·linarith only[c,f10,f11_1,kI,f19_1,d,f31_1,f34_1,f5,f6_1,f9,g11,A,R,xf]
             ·linarith only[c,f10,f11,f13,kI,f18_1,e,f33,f4_1,f6_1,f9,Q,R]
            ·obtain w1|w1:=lt_or_ge t 2
             ·linarith only[c,f10,f13,kI,f18_1,f30,f31,f4_1,f6,f9,P,A,w1]
             ·linarith only[c,f10,f12,f13,kI,f18_1,f31,f4_1,f6_1,f9,wg,A,w1]
      ·linarith only[c,f10,f13,g,f19_1,e,d,f30,f5,f9,O]
   ·obtain w2|w2:=lt_or_ge x3 1
    ·linarith only[f11_1,f19,w2]
    ·linarith only[c,f10,f11,f13,jW,f19_1,e,f5,f7,f9,w2]
   ·linarith only[c,f10,f13,jW,f19,f19_1,e,f5,f7,f9]
  ·obtain q|q:=lt_or_ge x7 1
   ·linarith only[f19_1,d,f32_1,f6,f7,q]
   ·obtain u|u:=lt_or_ge x4 1
    ·obtain o|o:=lt_or_ge x6 (-2)
     ·obtain xg|xg:=lt_or_ge xC 1
      ·linarith only[f12_1,oK,kI,f19_1,f31_1,u,o,xg]
      ·obtain S|S:=lt_or_ge τ 5
       ·linarith only[f12_1,oK,f19_1,f31_1,u,o,S]
       ·obtain b|b|b|b:=b
        ·linarith only[f12_1,oK,b,u,S]
        ·linarith only[b,d,f7]
        ·linarith only[b,S]
        ·obtain w3|w3:=lt_or_ge x3 3
         ·linarith only[f11_1,S,w3]
         ·obtain w4|w4:=lt_or_ge x5 2
          ·linarith only[f11,f30_1,w3,w4]
          ·linarith only[c,f10,f12_1,oK,kI,f19_1,b,d,f30,f4_1,u,w4]
     ·obtain xh|xh:=lt_or_ge x10 0
      ·linarith only[f31,f32,f34,g11_1,q,o,xh]
      ·obtain w5|w5:=lt_or_ge x8 0
       ·linarith only[f31,f32,f33_1,q,o,w5]
       ·obtain n|n:=lt_or_ge x4 0
        ·linarith only[c,f10,f12_1,oK,jW,f19,f19_1,d,f4_1,f9,n]
        ·obtain j|j:=lt_or_ge x10 1
         ·obtain C|C:=lt_or_ge x5 1
          ·linarith only[f19,f30_1,C]
          ·linarith only[f12_1,f18_1,d,f30,f33,f34,f6,g11_1,j,C,u,w5]
         ·obtain b|b|b|b:=b
          ·linarith only[c,f10,oK,jW,f18_1,b,f34_1,f5,f6_1,f9,g11,g5,j,n]
          ·linarith only[b,d,f7]
          ·linarith only[c,f10,jW,f18_1,b,d,f34_1,f4_1,f6_1,f9,g11,g5,j,n]
          ·obtain f|f|f|f|f|f|f|f|f:=f
           ·linarith only[c,f10,kI,f18_1,b,d,f31,f,f4_1,g5,o,n]
           ·linarith only[c,f10,jW,f18_1,b,d,f34_1,f,f4_1,f6_1,g11,g5,j,n]
           ·linarith only[c,f10,kI,f18_1,b,d,f31,f,f4_1,g5,o,n]
           ·linarith only[c,f10,oK,jW,f18_1,b,f34_1,f,f4_1,f6_1,g11,g5,j,n]
           ·linarith only[c,f10,kI,f18_1,b,d,f31,f34_1,f,f4_1,f6_1,g11,j,o]
           ·linarith only[f12,f,n]
           ·linarith only[c,f10,oK,jW,f18_1,b,f31,f,f4_1,g5,o,n]
           ·linarith only[c,f10,jW,f18_1,b,d,f34_1,f,f4_1,f6_1,g11,g5,j,n]
           ·linarith only[c,jW,f18_1,b,d,f31,f34_1,f,f4_1,f6_1,g11,g5,j,o,n]
    ·obtain v|v:=lt_or_ge x3 4
     ·obtain D|D:=lt_or_ge x5 2
      ·linarith only[c,f10,f12,jW,f18_1,f30_1,f32,f5,f6_1,f7,f9,D,q,u]
      ·linarith only[f11_1,f30,v,D]
     ·obtain g|g|g:=g
      ·linarith only[f11,g,v]
      ·obtain l|l|l|⟨l,wj⟩:=l
       ·obtain E|E:=lt_or_ge x3 5
        ·linarith only[f11_1,g,E]
        ·obtain r|r:=lt_or_ge x5 3
         ·linarith only[f11,f30_1,E,r]
         ·obtain wh|wh:=lt_or_ge x4 2
          ·linarith only[c,f10,kI,f19_1,d,f30,l,f4_1,f9,g5_1,r,wh]
          ·obtain wi|wi:=lt_or_ge x10 (-2)
           ·linarith only[c,f10,kI,f18_1,d,f32,f34,l,f5,f6_1,f9,g11_1,wi,q]
           ·obtain w|w:=lt_or_ge ρ 5
            ·obtain b|b|b|b:=b
             ·linarith only[b,f30,l,r,w]
             ·linarith only[b,d,f7]
             ·linarith only[g,b]
             ·linarith only[c,f10,kI,f19_1,b,d,f30,l,f4_1,r,w]
            ·linarith only[c,f10,kI,f18_1,d,f32,l,f5,f6_1,f9,w,q]
       ·linarith only[g,l]
       ·linarith only[c,f10,oK,kI,g,f18_1,d,f34_1,l,f4_1,f6_1,f9]
       ·obtain G|G:=lt_or_ge x3 5
        ·linarith only[f11_1,g,G]
        ·obtain I|I:=lt_or_ge x5 3
         ·linarith only[f11,f30_1,G,I]
         ·obtain J|J:=lt_or_ge x10 (-1)
          ·linarith only[c,f10,oK,kI,f18_1,d,f32,f34,wj,f5,f6_1,f9,J,q]
          ·linarith only[c,f10,oK,kI,f18_1,d,f30,f34_1,f4_1,f6_1,f9,g11,I,J]
      ·linarith only[c,f10,f11,oK,g,f18_1,d,f32,f5,f6_1,f9,v,q]
lemma iwq{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=300506*((8*a+20*ρ-8*τ))+1595952*(H)+1264*(y)-1595946*(τ)+1994936*(Ce 4 τ)+107903*(i)+426875*(m)-100359*((a%2))+1968391:=by
 have d:=ivC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRn s c b)
 linarith only[d]
lemma ivD(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 L M y ρ τ φ:ℤ)(N:ccx H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 L M y ρ τ φ):
 0<=1595952*H+2404048*a+107903*i+426875*m-100359*x1-728414*L+1994936*M+1264*y+6010120*ρ-3999994*τ:=by
 obtain⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,d,⟨Fk,f18_1⟩,f19,c,f,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,_,_,_,_,_,_,_,_,_,⟨g2,_⟩,_,_,_,_,_,_,_,⟨_,g10_1⟩⟩:=N
 by_contra! A
 have b:0 <=-1595952*H-2404048*a-107903*i-426875*m+100359*x1+728414*L-1994936*M-1264*y-6010120*ρ+3999994*τ-1:=by clear*-A;omega
 obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
 ·obtain f|f:=f
  ·linarith only[f19,f]
  ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
   ·linarith only[b,f10,f13,jW,Fk,f19,f,f25_1,f5,f7,f9]
   ·obtain D|D:=lt_or_ge t 1
    ·linarith only[f13,Fk,f25,f6,D]
    ·obtain E|E:=lt_or_ge x6 1
     ·linarith only[f36_1,D,E]
     ·linarith only[b,f10,f13,jW,f19,f19_1,f,f26,f36,f4_1,f6_1,f9,E]
 ·obtain c|c|c|c:=c
  ·linarith only[f19,c]
  ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
   ·obtain G|G:=lt_or_ge t 1
    ·linarith only[f13,f19_1,f6,f7,G]
    ·obtain B|B:=lt_or_ge x6 1
     ·linarith only[f36_1,G,B]
     ·obtain I|I:=lt_or_ge ρ 2
      ·linarith only[b,f10,oK,jW,f18_1,f25,f25_1,f36,f5,f6_1,f9,B,I]
      ·obtain J|J:=lt_or_ge x2 3
       ·linarith only[b,f10,f11_1,jW,f18_1,f25_1,f36,f5,f6_1,f7,f9,B,I,J]
       ·obtain K|K:=lt_or_ge x4 2
        ·linarith only[f11,f34_1,J,K]
        ·linarith only[b,f10,oK,kI,f18_1,f25,f25_1,f34,f36,f5,f6_1,f9,B,K]
   ·obtain z|z:=lt_or_ge x6 1
    ·linarith only[f13,f19_1,f25,f36_1,f6,z]
    ·obtain C|C:=lt_or_ge x3 1
     ·obtain j|j:=lt_or_ge x7 0
      ·linarith only[f12_1,oK,f19_1,c,f37_1,f6,j,C]
      ·obtain g|g:=lt_or_ge τ 4
       ·obtain k|k:=lt_or_ge x2 2
        ·obtain l|l:=lt_or_ge x4 1
         ·linarith only[f19,f34_1,l]
         ·linarith only[f11_1,f34,k,l]
        ·linarith only[f11,g,k]
       ·obtain e|e:=lt_or_ge a 4
        ·obtain n|n:=lt_or_ge x5 (-1)
         ·obtain o|o:=lt_or_ge ρ 1
          ·linarith only[oK,g,e,o]
          ·linarith only[b,f10,kI,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,j,e,n,o]
         ·linarith only[f12_1,f18_1,f35,g,e,n,C]
        ·obtain p|p:=lt_or_ge x9 2
         ·linarith only[g10_1,e,p]
         ·obtain q|q:=lt_or_ge t 3
          ·linarith only[f13,f19_1,f6,e,q]
          ·obtain r|r:=lt_or_ge x6 2
           ·linarith only[f36_1,q,r]
           ·linarith only[b,f10,kI,f18_1,c,f26,f36,f6_1,f9,g2,g,e,p,r]
     ·obtain h|h:=lt_or_ge x4 2
      ·linarith only[b,f10,f12,jW,f18_1,f25,f26,f34_1,f36,f4_1,f6_1,f9,h,z,C]
      ·obtain d|d|d:=d
       ·linarith only[d,f34,h]
       ·obtain s|s:=lt_or_ge x2 5
        ·linarith only[f11_1,d,s]
        ·obtain u|u:=lt_or_ge x4 3
         ·linarith only[f11,f34_1,s,u]
         ·obtain v|v:=lt_or_ge ρ 5
          ·linarith only[b,f10,oK,kI,f19_1,c,f26,f34,f4_1,f9,u,v]
          ·obtain w|w:=lt_or_ge x3 3
           ·obtain x|x:=lt_or_ge x7 (-4)
            ·linarith only[f12_1,oK,f19_1,c,f37_1,f6,w,x]
            ·linarith only[b,f10,f13,kI,f18_1,f26,f36,f37,f4_1,f6_1,f9,v,x,z]
           ·linarith only[b,f10,f12,kI,f18_1,c,f25,f26,f36,f4_1,f6_1,f9,w,z]
       ·linarith only[b,f10,d,f18_1,c,f25,f26,f34,f36,f4_1,f6_1,f9,h,z]
  ·linarith only[b,f10,f13,jW,f19,f19_1,c,f26,f5,f7,f9]
  ·linarith only[b,f10,f13,jW,f19,f19_1,c,f26,f5,f7,f9]
lemma iwr{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=300506*((8*a+20*ρ-8*τ))+1595952*(H)+1264*(y)-1595946*(τ)+1994936*(Ce 4 τ)+107903*(i)+426875*(m)-100359*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have d:=ivD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRo s c b)
 linarith only[d]
lemma ivE(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 v y ρ τ φ:ℤ)(B:ccy H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 v y ρ τ φ):
 0<=1595952*H+2404048*a+107903*i+426875*m-100359*x1+1994936*v+1264*y+6010120*ρ-3999994*τ-7480163:=by
 obtain⟨_,_,_,_,_,⟨f6,f6_1⟩,_,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,c,⟨Fk,f18_1⟩,f19,⟨f21,f21_1⟩,⟨f23,f23_1⟩,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,_,_,_,_,_,⟨gC,gC_1⟩,_,⟨g2,_⟩,_,_,_,_,_,_,⟨_,g9_1⟩⟩:=B
 by_contra! o
 have b:0 <=-1595952*H-2404048*a-107903*i-426875*m+100359*x1-1994936*v-1264*y-6010120*ρ+3999994*τ+7480162:=by clear*-o;omega
 obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
 ·obtain w|w:=lt_or_ge t 1
  ·linarith only[f13,Fk,f21,f6,w]
  ·obtain x|x:=lt_or_ge x5 1
   ·linarith only[f25_1,w,x]
   ·linarith only[b,f10,oK,jW,f19,f19_1,f21_1,f25,f6_1,f9,g2,g9_1,x]
 ·obtain d|d:=lt_or_ge x5 1
  ·linarith only[f13,f19_1,f21,f25_1,f6,d]
  ·obtain q|q:=lt_or_ge x6 0
   ·obtain r|r:=lt_or_ge ρ 3
    ·linarith only[oK,f19_1,f21_1,f25,f26_1,d,q,r]
    ·obtain s|s:=lt_or_ge x6 (-1)
     ·obtain c|c|c:=c
      ·linarith only[oK,c,f19_1,f21,f25,f26_1,d,s]
      ·obtain z|z:=lt_or_ge x2 5
       ·linarith only[f11_1,c,z]
       ·obtain A|A:=lt_or_ge x3 3
        ·linarith only[f11,f23_1,z,A]
        ·obtain u|u:=lt_or_ge x4 (-8)
         ·obtain f|f:=lt_or_ge ρ 6
          ·linarith only[oK,f19_1,f21_1,f24_1,f,u]
          ·obtain g|g:=lt_or_ge x3 4
           ·linarith only[f19_1,f21,f23_1,f24_1,f,g,u]
           ·obtain h|h:=lt_or_ge x7 2
            ·linarith only[kI,f23,gC,g,h]
            ·linarith only[b,f10,oK,kI,f18_1,f21_1,f25,f6_1,f9,g2,g9_1,gC_1,h,d]
         ·linarith only[b,f10,kI,f18_1,f21_1,f23,f24,f25,f6_1,f9,g2,g9_1,d,A,u]
      ·linarith only[b,f10,oK,c,f18_1,f21_1,f25,f26_1,f6_1,f9,g2,g9_1,d,s]
     ·obtain p|p:=lt_or_ge v 2
      ·linarith only[kI,f19_1,f21,f25,f26_1,p,d,q,r]
      ·obtain j|j:=lt_or_ge τ 6
       ·linarith only[f19_1,f21,f25,f26_1,j,d,q,r]
       ·obtain k|k:=lt_or_ge x3 2
        ·linarith only[f23_1,j,k]
        ·linarith only[b,f10,oK,kI,f18_1,f21_1,f23,f26,f6_1,f9,g2,g9_1,k,s]
   ·obtain e|e:=lt_or_ge ρ 2
    ·obtain l|l:=lt_or_ge x6 1
     ·linarith only[oK,f19_1,f21_1,f25,f26_1,e,l,d]
     ·linarith only[b,f10,oK,jW,f18_1,f19,f21_1,f26,f6_1,f9,g2,g9_1,l]
    ·obtain n|n:=lt_or_ge x2 2
     ·linarith only[b,f10,f11_1,jW,f18_1,f21,f25,f6_1,f9,g2,g9_1,e,n,d]
     ·linarith only[b,f10,f11,kI,f18_1,f21_1,f26,f6_1,f9,g2,g9_1,e,n,q]
lemma iws{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=300506*((8*a+20*ρ-8*τ))+1595952*(H)+1264*(y)-1595946*(τ)+1994936*(Ce 4 τ)+107903*(i)+426875*(m)-100359*((a%2))-7480163:=by
 have d:=ivE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRp s c b)
 linarith only[d]
lemma ivF(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 R y ρ τ φ:ℤ)(hh:ccz H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 R y ρ τ φ):
 0<=1595952*H+2404048*a+107903*i+426875*m-100359*x1+1994936*R+1264*y+6010120*ρ-3999994*τ:=by
 obtain⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,f,⟨Fk,f18_1⟩,b,_,_,d,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,_,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,_,⟨g3,g3_1⟩,_,_,_,_,_,_,_⟩:=hh
 by_contra! P
 have c:0 <=-1595952*H-2404048*a-107903*i-426875*m+100359*x1-1994936*R-1264*y-6010120*ρ+3999994*τ-1:=by clear*-P;omega
 obtain d|d|d:=d
 ·obtain O|O:=lt_or_ge x8 (-1)
  ·obtain V|V:=lt_or_ge x3 3
   ·linarith only[f11_1,f13,oK,Fk,f35_1,f6,f7,O,V]
   ·obtain S|S:=lt_or_ge x5 2
    ·linarith only[f11,f32_1,V,S]
    ·obtain f|f|f:=f
     ·linarith only[f,f32,S]
     ·obtain W|W:=lt_or_ge x3 5
      ·linarith only[f11_1,f,W]
      ·obtain T|T:=lt_or_ge x5 3
       ·linarith only[f11,f32_1,W,T]
       ·obtain F|F:=lt_or_ge x4 3
        ·obtain U|U:=lt_or_ge x6 (-9)
         ·obtain h8|h8:=lt_or_ge R 9
          ·linarith only[oK,kI,Fk,f33_1,f7,U,h8]
          ·obtain h9|h9:=lt_or_ge x3 7
           ·linarith only[f11_1,oK,Fk,f33_1,f7,U,h9]
           ·obtain p|p:=lt_or_ge x5 4
            ·linarith only[f11,f32_1,p,h9]
            ·linarith only[c,f10,f12_1,oK,kI,Fk,d,f32,f4_1,f9,p,F]
         ·obtain b|b:=b
          ·linarith only[f,b]
          ·obtain k|k:=lt_or_ge a 2
           ·linarith only[c,f10,f13,kI,b,f32,f33,f5,f9,k,T,U]
           ·obtain q|q:=lt_or_ge x2 1
            ·linarith only[g3_1,k,q]
            ·obtain r|r:=lt_or_ge x7 1
             ·linarith only[f13,Fk,f34_1,f6,k,r]
             ·linarith only[c,f10,kI,Fk,d,f32,f34,f3_1,f4,f6_1,f9,q,r,T]
        ·obtain s|s:=lt_or_ge x3 8
         ·linarith only[c,f10,f11_1,f12,f13,kI,Fk,f5,f7,f9,s,F]
         ·obtain u|u:=lt_or_ge x9 2
          ·linarith only[f11,kI,gC,s,u]
          ·linarith only[c,f10,f13,oK,kI,Fk,d,f5,f9,gC_1,u]
     ·linarith only[c,f10,f13,f,Fk,d,f32,f5,f7,f9,S]
  ·obtain b|b:=b
   ·linarith only[c,f10,f13,jW,Fk,b,d,f5,f7,f9]
   ·obtain e|e:=lt_or_ge x6 (-2)
    ·obtain h|h:=lt_or_ge x2 1
     ·obtain v|v:=lt_or_ge x4 1
      ·linarith only[f12_1,oK,Fk,f33_1,g3_1,e,h,v]
      ·linarith only[c,f10,f12,kI,b,f33_1,f35,f4_1,f6_1,f9,g3_1,O,e,h,v]
     ·obtain l|l:=lt_or_ge x4 1
      ·obtain Q|Q:=lt_or_ge R 1
       ·linarith only[oK,kI,Fk,f33_1,g3,e,h,Q]
       ·obtain w|w:=lt_or_ge x1 1
        ·obtain x|x:=lt_or_ge τ 5
         ·linarith only[oK,Fk,f33_1,g3,e,h,x]
         ·obtain z|z:=lt_or_ge x3 3
          ·linarith only[f11_1,x,z]
          ·linarith only[c,f10,f11,f12_1,kI,b,d,f35,f6_1,f9,O,l,w,z]
        ·obtain A|A:=lt_or_ge x3 3
         ·linarith only[f11_1,oK,Fk,f33_1,f3_1,e,h,w,A]
         ·obtain B|B:=lt_or_ge x5 2
          ·linarith only[f11,f32_1,A,B]
          ·linarith only[c,f10,f12_1,kI,b,d,f32,f35,f4_1,f6_1,f9,O,l,B]
      ·linarith only[c,f10,f12,f13,kI,b,f33_1,f35,f4_1,f6_1,f9,O,e,l]
    ·obtain n|n:=lt_or_ge x4 1
     ·obtain C|C:=lt_or_ge τ 3
      ·obtain D|D:=lt_or_ge x5 1
       ·linarith only[c,f10,f13,jW,Fk,d,f5,f7,f9,gdv,D]
       ·linarith only[f32,C,D]
      ·obtain g|g:=lt_or_ge x3 2
       ·linarith only[f11_1,C,g]
       ·obtain E|E:=lt_or_ge t 2
        ·linarith only[f11,f12_1,f13,f33,f6,e,n,g,E]
        ·obtain j|j:=lt_or_ge x8 0
         ·linarith only[f33,f35_1,e,E,j]
         ·obtain G|G:=lt_or_ge t 3
          ·linarith only[f11,f12_1,f13,f35,f6,n,g,j,G]
          ·obtain I|I:=lt_or_ge x6 (-1)
           ·obtain J|J:=lt_or_ge x2 2
            ·linarith only[c,f10,f11,kI,b,f3,f33,f35,f4_1,f6_1,f9,e,g,j,J]
            ·linarith only[c,f10,f11,kI,b,d,f33_1,f35,f3_1,f6_1,f9,g,j,I,J]
           ·linarith only[c,f10,f11,kI,b,d,f33,f4_1,f6_1,f9,g,G,I]
     ·linarith only[c,f10,f12,f13,jW,b,f33,f5,f7,f9,e,n]
 ·obtain b|b:=b
  ·obtain K|K:=lt_or_ge x6 1
   ·linarith only[c,f10,f13,jW,d,f33_1,f5,f7,f8,f9,K]
   ·obtain o|o:=lt_or_ge x2 1
    ·linarith only[c,f10,f13,jW,f18_1,f33,f4_1,f8,f9,g3_1,K,o]
    ·obtain L|L:=lt_or_ge x6 2
     ·obtain M|M:=lt_or_ge x4 0
      ·linarith only[c,f10,f12_1,f13,jW,d,f33_1,f3_1,f8,f9,o,L,M]
      ·linarith only[c,f10,f12,f13,jW,Fk,b,f3_1,f9,g3,o,M]
     ·linarith only[c,f10,f13,jW,f18_1,d,f33,f4_1,f8,f9,L]
  ·linarith only[c,f10,f13,jW,b,d,f5,f7,f8,f9]
 ·obtain b|b:=b
  ·obtain N|N:=lt_or_ge x8 1
   ·linarith only[c,f10,f13,oK,jW,Fk,b,f35_1,f5,f6,f9,N]
   ·linarith only[c,f10,f13,jW,f18_1,d,f35,f4_1,f6_1,f8,f9,N]
  ·linarith only[c,f10,f13,oK,jW,b,d,f5,f7,f9]
lemma iwt{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=300506*((8*a+20*ρ-8*τ))+1595952*(H)+1264*(y)-1595946*(τ)+1994936*(Ce 4 τ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have d:=ivF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRq s c b)
 linarith only[d]
lemma iKV{h:ℤ}{l:ℕ}(d:h=4)(c:3<=l/\l<=4):
 c1p ⟨300506,1595952,0,1264,-1595946,1994936,0⟩ bmy h l:=by
 subst h
 intro k a H ρ τ y t φ i m s b
 have f:=s.kind
 interval_cases k
 ·have v:=iwp s b c
  norm_num[bmy,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwq s b c
  norm_num[bmy,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwr s b c
  by_cases e:(1:ℤ)<=a<;>norm_num[bmy,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iws s b c
  norm_num[bmy,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwt s b c
  norm_num[bmy,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iK5{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(f:4*U<=W+n0+n1)(e:S<=2097152+8*U)
 (paid:bmy.total
  ((⟨300506,1595952,0,1264,-1595946,1994936,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bmy
   3999995 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bmy,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,f,e]
def bsE:tK:=⟨7072859,3725355,6071933,1906817,107903,728414,426875⟩
lemma ivG(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 M y ρ τ φ:ℤ)(U:ccv H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 M y ρ τ φ):
 0<=1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*M-21233*y+5830140*ρ-3999992*τ+7072859:=by
 obtain⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,d,⟨Fk,f18_1⟩,f19,c,_,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,_,_,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_,_,_,_,_,⟨g10,g10_1⟩⟩:=U
 by_contra! I
 have b:0 <=-1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*M+21233*y-5830140*ρ+3999992*τ-7072860:=by clear*-I;omega
 obtain c|c|c|c:=c
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[b,f10,f13,oK,jW,f19_1,c,f4_1,f9]
  ·linarith only[f19,c]
 ·obtain h|h:=lt_or_ge t 1
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[b,f10,f13,jW,f19,f19_1,c,f4_1,f5,f9]
   ·obtain K|K:=lt_or_ge x3 1
    ·obtain Q|Q:=lt_or_ge x7 (-1)
     ·linarith only[f12_1,oK,f19_1,c,f27_1,f6,K,Q]
     ·obtain N|N:=lt_or_ge ρ 1
      ·obtain R|R:=lt_or_ge x7 0
       ·linarith only[oK,f19_1,c,f27_1,f6,N,R]
       ·linarith only[f13,f19,f27,f6,h,N,R]
      ·obtain S|S:=lt_or_ge x2 2
       ·linarith only[b,f10,f11_1,f13,jW,f18_1,f5,f7,f9,N,S]
       ·linarith only[f11,f12_1,f13,f27,f6,h,K,Q,S]
    ·obtain O|O:=lt_or_ge x7 (-2)
     ·obtain d|d|d:=d
      ·linarith only[f13,oK,d,f19_1,f27_1,f6,f7,O]
      ·obtain T|T:=lt_or_ge x2 5
       ·linarith only[f11_1,d,T]
       ·obtain P|P:=lt_or_ge x4 3
        ·linarith only[f11,f24_1,T,P]
        ·obtain J|J:=lt_or_ge x3 2
         ·linarith only[f12_1,f19_1,c,f24,f6,h,J,P]
         ·obtain j|j:=lt_or_ge x5 (-9)
          ·obtain o|o:=lt_or_ge ρ 5
           ·linarith only[oK,f19_1,c,f25_1,f6,h,j,o]
           ·obtain p|p:=lt_or_ge x3 3
            ·obtain q|q:=lt_or_ge x4 4
             ·linarith only[f19_1,f24_1,f25_1,f7,j,o,q]
             ·linarith only[f12_1,f19_1,c,f24,f6,h,p,q]
            ·linarith only[b,f10,f12,f13,oK,kI,f19_1,f5,f6,f9,h,p]
          ·linarith only[b,f10,f13,kI,f18_1,f24,f25,f5,f6,f9,h,j,P]
      ·linarith only[b,f10,f13,oK,d,f19_1,f27_1,f5,f6,f9,h,O]
     ·obtain r|r:=lt_or_ge M 2
      ·obtain s|s:=lt_or_ge x2 3
       ·linarith only[b,f10,f11_1,f12,f13,jW,f18_1,f5,f7,f9,s,K]
       ·linarith only[f11,kI,r,s]
      ·obtain u|u:=lt_or_ge τ 6
       ·linarith only[b,f10,f12,f13,f18_1,f5,f7,f9,r,u,K]
       ·linarith only[b,f10,f13,kI,f18_1,f27,f5,f6,f9,h,u,O]
  ·obtain e|e:=lt_or_ge x6 1
   ·linarith only[f26_1,h,e]
   ·obtain f|f:=lt_or_ge x9 1
    ·obtain v|v:=lt_or_ge ρ 1
     ·linarith only[b,f10,oK,jW,f18_1,f26,f4_1,f6_1,f9,g2_1,e,f,v]
     ·obtain w|w:=lt_or_ge x2 3
      ·linarith only[b,f10,f11_1,jW,f18_1,f26,f4_1,f5,f6_1,f9,e,v,w]
      ·obtain k|k:=lt_or_ge x4 2
       ·linarith only[f11,f24_1,w,k]
       ·obtain d|d|d:=d
        ·linarith only[d,f24,k]
        ·linarith only[b,f10,oK,kI,d,f18_1,f26,f4_1,f6_1,f9,g2_1,e,f]
        ·linarith only[b,f10,oK,d,f18_1,f24,f26,f4_1,f6_1,f9,g2_1,e,f,k]
    ·obtain g|g:=lt_or_ge x7 0
     ·obtain l|l:=lt_or_ge x3 1
      ·obtain L|L:=lt_or_ge M 2
       ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[oK,Fk,f19,f27_1,g10,h,f,g]
        ·obtain x|x:=lt_or_ge x2 3
         ·linarith only[f11_1,oK,f19_1,f26,f27_1,g10,e,f,g,x]
         ·linarith only[f11,kI,L,x]
       ·obtain z|z:=lt_or_ge x4 2
        ·linarith only[oK,Fk,f24_1,f26,f27_1,g10,e,f,g,z]
        ·linarith only[b,f10,f12_1,oK,kI,f18_1,c,f24,f4_1,f9,l,z]
      ·obtain d|d|d:=d
       ·linarith only[b,f10,f12,kI,d,f18_1,f26,f4_1,f6_1,f9,g2,e,f,l]
       ·obtain A|A:=lt_or_ge x2 5
        ·linarith only[f11_1,d,A]
        ·obtain B|B:=lt_or_ge x4 3
         ·linarith only[f11,f24_1,A,B]
         ·linarith only[b,f10,kI,f18_1,c,f24,f26,f4_1,f6_1,f9,g2,e,f,B]
       ·linarith only[b,f10,f12,d,f18_1,c,f26,f4_1,f6_1,f9,g2,e,f,l]
     ·obtain n|n:=lt_or_ge a 5
      ·obtain C|C:=lt_or_ge x9 2
       ·obtain D|D:=lt_or_ge x2 2
        ·linarith only[b,f10,f11_1,jW,f18_1,c,f26,f6_1,f9,g10_1,g2,e,f,D]
        ·linarith only[b,f10,f11,oK,kI,f18_1,f27,f6_1,f9,g10_1,g2,g,C,D]
       ·linarith only[b,f10,f13,jW,f18_1,c,f27,f6_1,f9,g2,g,n,C]
      ·obtain E|E:=lt_or_ge t 3
       ·linarith only[b,f10,f13,jW,c,f27,f6,f9,g10_1,g2,g,n,E]
       ·obtain G|G:=lt_or_ge x6 2
        ·linarith only[f26_1,E,G]
        ·linarith only[b,f10,jW,kI,f18_1,c,f26,f4_1,f6_1,f9,n,G]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[b,f10,f13,oK,jW,f19,f19_1,f4_1,f9]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f4_1,f5,f9]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[b,f10,f13,oK,jW,f19,f19_1,f4_1,f9]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f4_1,f5,f9]
lemma iwu{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(Ce 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))+7072859:=by
 have d:=ivG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRm s c b)
 linarith only[d]
lemma ivH(H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ)(hh:ccw H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ):
 0<=1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*xC-21233*y+5830140*ρ-3999992*τ+3725355:=by
 obtain⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,k,⟨Fk,f18_1⟩,f19,e,o,b,d,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,p,j,_,⟨_,f111_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,⟨g5,g5_1⟩,_,⟨g7,_⟩,_,_,_,⟨g11,g11_1⟩,_⟩:=hh
 by_contra! wZ
 have c:0 <=-1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*xC+21233*y-5830140*ρ+3999992*τ-3725356:=by clear*-wZ;omega
 obtain e|e|e|e:=e
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|⟨d,f⟩:=d
   ·obtain h1|h1:=lt_or_ge x4 0
    ·obtain o|o:=o
     ·linarith only[e,o]
     ·obtain h2|h2:=lt_or_ge x9 1
      ·linarith only[f12_1,f13,Fk,e,d,f34,f6,h1,h2]
      ·obtain h3|h3:=lt_or_ge x2 2
       ·obtain h4|h4:=lt_or_ge x7 1
        ·linarith only[f12_1,f13,f32_1,f34_1,f6,f8,h1,h2,h4]
        ·linarith only[c,f10,jW,f19_1,e,d,f3,f32,f4_1,f6_1,f9,h3,h4]
       ·obtain h5|h5:=lt_or_ge x4 (-1)
        ·obtain h6|h6:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,Fk,o,f32_1,f6,f8,h5,h6]
         ·obtain h7|h7:=lt_or_ge x10 2
          ·linarith only[f12_1,Fk,e,o,f32,f34,g11_1,h5,h6,h7]
          ·obtain h8|h8:=lt_or_ge x4 (-2)
           ·linarith only[c,f10,f12_1,f13,jW,f19_1,e,o,f4_1,f9,h8]
           ·obtain h9|h9:=lt_or_ge x6 3
            ·linarith only[c,f10,jW,Fk,e,o,f31_1,f34_1,f4_1,f6_1,f9,g11,h7,h9]
            ·linarith only[c,f10,f13,jW,f19_1,f31,f4_1,f8,f9,g5,h8,h9]
        ·obtain wd|wd:=lt_or_ge t 2
         ·linarith only[f13,Fk,f6,g3,wd,h3]
         ·linarith only[c,f10,jW,f19_1,e,f3_1,f4_1,f6_1,f9,g5,wd,h3,h5]
    ·linarith only[c,f10,f12,f13,jW,f19_1,e,f5,f7,f9,h1]
   ·linarith only[e,f]
  ·linarith only[f19,e]
 ·obtain h|h:=lt_or_ge x4 1
  ·obtain g|g:=lt_or_ge x6 (-2)
   ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[oK,Fk,f19,f31_1,f7,g]
    ·obtain d|⟨d,f⟩:=d
     ·obtain U|U:=lt_or_ge x7 1
      ·linarith only[f12_1,f19_1,e,d,f31_1,f32_1,f6,h,g,U]
      ·obtain b|b|b|b:=b
       ·linarith only[f12_1,f19_1,b,d,f31_1,h,g]
       ·obtain w0|w0:=lt_or_ge xC 2
        ·linarith only[kI,f19_1,e,b,f31_1,f32,f6_1,g,U,w0]
        ·obtain we|we:=lt_or_ge τ 6
         ·linarith only[f19_1,e,b,f31_1,f32,f6_1,g,U,we]
         ·obtain wf|wf:=lt_or_ge x5 2
          ·linarith only[f30_1,we,wf]
          ·linarith only[c,f10,f12_1,kI,f18_1,e,b,f30,f4_1,f9,h,wf]
       ·linarith only[f19_1,b,d,f31_1,f7,g]
       ·obtain wg|wg:=lt_or_ge x3 3
        ·linarith only[f11_1,f12_1,f19_1,d,f31_1,h,g,wg]
        ·obtain wh|wh:=lt_or_ge x5 2
         ·linarith only[f11,f30_1,wg,wh]
         ·linarith only[c,f10,f12_1,kI,f18_1,e,b,d,f30,f4_1,h,wh]
     ·obtain w1|w1:=lt_or_ge xC 1
      ·linarith only[f12_1,oK,kI,f19_1,f31_1,h,g,w1]
      ·obtain N|N:=lt_or_ge τ 5
       ·linarith only[f12_1,oK,f19_1,f31_1,h,g,N]
       ·obtain b|b|b|b:=b
        ·linarith only[f12_1,oK,b,h,N]
        ·linarith only[b,d,f7]
        ·linarith only[b,N]
        ·obtain wi|wi:=lt_or_ge x3 3
         ·linarith only[f11_1,N,wi]
         ·obtain wj|wj:=lt_or_ge x5 2
          ·linarith only[f11,f30_1,wi,wj]
          ·linarith only[c,f10,f12_1,oK,kI,f18_1,b,d,f30,f4_1,h,wj]
   ·obtain x|x:=lt_or_ge t 1
    ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·obtain wk|wk:=lt_or_ge ρ 0
      ·linarith only[Fk,e,f6,f8,x,wk]
      ·linarith only[c,f10,f13,jW,f19,f19_1,f5,f7,f9,wk]
     ·obtain d|⟨d,f⟩:=d
      ·obtain wl|wl:=lt_or_ge x3 2
       ·obtain wm|wm:=lt_or_ge x5 1
        ·linarith only[f19,f30_1,wm]
        ·linarith only[f11_1,f30,wl,wm]
       ·linarith only[f11,f12_1,f13,f31,f6,h,g,x,wl]
      ·linarith only[f19_1,d,f6,f7,x]
    ·obtain u|u:=lt_or_ge x2 1
     ·obtain d|⟨d,f⟩:=d
      ·obtain O|O:=lt_or_ge x7 1
       ·linarith only[f32_1,x,O]
       ·obtain w2|w2:=lt_or_ge x10 0
        ·linarith only[f31,f32,f34,g11_1,g,O,w2]
        ·obtain w3|w3:=lt_or_ge x8 0
         ·linarith only[f31,f32,f33_1,g,O,w3]
         ·obtain wn|wn:=lt_or_ge x5 1
          ·linarith only[c,f10,jW,f18_1,d,f3,f32,f4_1,f6_1,f9,gdv,u,O,wn]
          ·linarith only[f12_1,f18_1,f30,f31,g3_1,h,g,u,wn]
      ·obtain wo|wo:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,g,x,wo]
       ·obtain wp|wp:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,f34_1,g11,g,wo,wp]
        ·obtain wq|wq:=lt_or_ge x4 0
         ·linarith only[f12_1,oK,f,g3_1,u,wq]
         ·obtain wr|wr:=lt_or_ge x10 1
          ·obtain ws|ws:=lt_or_ge x5 1
           ·linarith only[f,f30_1,ws]
           ·linarith only[f12_1,f18_1,f30,f33,f34,g11_1,g3_1,h,u,wp,wr,ws]
          ·linarith only[c,f10,oK,jW,f18_1,f34_1,f4_1,f6_1,f9,g11,g3_1,g5,u,wq,wr]
     ·obtain A|A:=lt_or_ge t 2
      ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[c,f10,jW,f19,f19_1,e,f3_1,f4_1,f6_1,f9,x,u]
       ·obtain wt|wt:=lt_or_ge x7 1
        ·linarith only[f32_1,x,wt]
        ·linarith only[f32,A,wt]
      ·obtain w4|w4:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,g,A,w4]
       ·obtain w|w:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,g,A,w]
        ·obtain q|q:=lt_or_ge a 5
         ·obtain n|n:=lt_or_ge x2 2
          ·obtain r|r:=lt_or_ge x3 2
           ·obtain wu|wu:=lt_or_ge x5 1
            ·linarith only[c,f10,jW,f18_1,e,f3_1,f6_1,f9,g3_1,gdv,u,A,wu]
            ·linarith only[f11_1,f30,r,wu]
           ·obtain b|b|b|b:=b
            ·linarith only[b,g3,u]
            ·linarith only[f11,f12_1,f18_1,b,f33,f6_1,g3_1,h,w,n,r]
            ·linarith only[f11,b,r]
            ·obtain j|j|j|j|j|j|j|j|j:=j
             ·linarith only[f12_1,f18_1,f31,j,g3_1,h,g,n]
             ·linarith only[f11,j,r]
             ·linarith only[j,g3_1,n]
             ·linarith only[c,f10,f11,kI,f18_1,b,f31,f33,j,f6_1,g2,g,u,w,r]
             ·linarith only[c,f10,f11,kI,f18_1,b,f33,j,f3_1,f6_1,g3_1,w,n,r]
             ·linarith only[f11,oK,j,g3_1,n,r]
             ·linarith only[c,f10,f11,kI,f18_1,b,f31,j,f3_1,g3_1,g,n,r]
             ·linarith only[c,f10,f11,kI,f18_1,b,f33,j,f3_1,f6_1,g3_1,w,n,r]
             ·linarith only[c,f11,kI,f18_1,b,f31,f33,j,f3_1,f6_1,g3_1,g,w,n,r]
          ·obtain V|V:=lt_or_ge x4 0
           ·linarith only[c,f10,oK,jW,f18_1,e,f3_1,f9,g5_1,q,n,V]
           ·obtain W|W:=lt_or_ge x10 1
            ·obtain P|P:=lt_or_ge τ 4
             ·obtain wv|wv:=lt_or_ge x3 2
              ·linarith only[c,f10,f111_1,f11_1,jW,f34,f3_1,f4,f9,g11_1,g5,A,n,V,W,wv]
              ·linarith only[f11,P,wv]
             ·obtain b|b|b|b:=b
              ·linarith only[b,g3,n]
              ·obtain ww|ww:=lt_or_ge t 3
               ·linarith only[c,f10,f13,jW,f18_1,f33,f3_1,f9,w,q,n,P,ww]
               ·linarith only[f18_1,b,f6_1,q,ww]
              ·linarith only[b,P]
              ·obtain wx|wx:=lt_or_ge x6 (-1)
               ·linarith only[f31_1,f33,f34,g11_1,w,W,wx]
               ·linarith only[c,f10,f13,jW,f18_1,b,f3_1,g7,q,n,P,wx]
            ·linarith only[c,f10,jW,kI,f18_1,f34_1,f3_1,f6_1,f9,g11,g5,q,n,V,W]
         ·obtain wy|wy:=lt_or_ge t 3
          ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[c,f10,f13,jW,f19,f19_1,e,f3_1,f9,g3_1,q]
           ·linarith only[f13,f19_1,f6,q,wy]
          ·obtain Q|Q:=lt_or_ge x4 0
           ·linarith only[c,f10,f12_1,oK,jW,f18_1,e,f4_1,f9,q,Q]
           ·obtain B|B:=lt_or_ge x7 2
            ·linarith only[f32_1,wy,B]
            ·obtain b|b|b|b:=b
             ·linarith only[b,q]
             ·linarith only[c,f10,kI,f18_1,e,b,f32,f4_1,f6_1,f9,g5,Q,B]
             ·linarith only[c,f10,jW,f18_1,b,f32,f4_1,f6_1,f9,g5,q,Q,B]
             ·obtain wz|wz:=lt_or_ge x3 3
              ·linarith only[c,f10,f11_1,jW,f18_1,b,f32,f4_1,f6_1,g5,q,Q,B,wz]
              ·linarith only[c,f10,f11,kI,f18_1,e,b,f31,f32,f4_1,f6_1,g,B,wz]
  ·obtain C|C:=lt_or_ge x6 (-4)
   ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[oK,Fk,f19,f31_1,f7,C]
    ·obtain k|k|k:=k
     ·obtain wA|wA:=lt_or_ge x3 4
      ·linarith only[f11_1,oK,f19_1,f31_1,f7,C,wA]
      ·linarith only[f11,k,wA]
     ·obtain wB|wB:=lt_or_ge x3 5
      ·linarith only[f11_1,k,wB]
      ·obtain l|l:=lt_or_ge x5 3
       ·linarith only[f11,f30_1,wB,l]
       ·obtain s|s:=lt_or_ge t 1
        ·obtain d|⟨d,f⟩:=d
         ·obtain wC|wC:=lt_or_ge ρ 5
          ·linarith only[f19_1,e,f30,f6,l,s,wC]
          ·obtain R|R:=lt_or_ge x4 3
           ·obtain wD|wD:=lt_or_ge x6 (-10)
            ·linarith only[f12_1,f19_1,e,d,f31_1,f6,s,R,wD]
            ·obtain wE|wE:=lt_or_ge x3 7
             ·obtain wF|wF:=lt_or_ge x8 (-4)
              ·linarith only[f11_1,f13,f19_1,f33_1,f6,f7,wC,wE,wF]
              ·linarith only[f12_1,f13,f30,f33,f6,l,s,R,wF]
             ·linarith only[f11,f12_1,f13,f31,f6,s,R,wD,wE]
           ·obtain wG|wG:=lt_or_ge x11 2
            ·linarith only[c,f10,f12,f13,kI,f18_1,f5,f7,f9,gC,R,wG]
            ·obtain wH|wH:=lt_or_ge ρ 8
             ·linarith only[c,f10,f13,f19_1,d,f5,f6,f9,gC_1,s,wG,wH]
             ·linarith only[c,f10,f13,kI,f19_1,d,f5,f6,f9,s,wH]
         ·linarith only[f19_1,d,f6,f7,s]
        ·obtain d|⟨d,f⟩:=d
         ·obtain v|v:=lt_or_ge x7 1
          ·linarith only[f32_1,s,v]
          ·obtain b|b|b|b:=b
           ·obtain w5|w5:=lt_or_ge x4 2
            ·linarith only[f12_1,b,d,f30,l,w5]
            ·obtain w6|w6:=lt_or_ge x10 (-2)
             ·linarith only[c,f10,kI,f18_1,b,d,f32,f34,f5,f6_1,f9,g11_1,v,w6]
             ·obtain w7|w7:=lt_or_ge x10 (-1)
              ·obtain wI|wI:=lt_or_ge ρ 5
               ·linarith only[b,d,f30,l,wI]
               ·linarith only[c,f10,kI,f18_1,b,d,f32,f5,f6_1,f9,v,wI]
              ·linarith only[c,f10,kI,f18_1,b,d,f30,f34_1,f5,f6_1,f9,g11,l,w7]
           ·obtain wJ|wJ:=lt_or_ge x8 (-3)
            ·obtain wK|wK:=lt_or_ge x3 7
             ·linarith only[f11_1,f19_1,e,b,f32,f33_1,f6_1,v,wJ,wK]
             ·obtain wL|wL:=lt_or_ge x5 4
              ·linarith only[f11,f30_1,wK,wL]
              ·linarith only[c,f10,kI,f18_1,e,b,f30,f32,f4_1,f6_1,f9,v,wL]
            ·linarith only[c,f10,f13,kI,f18_1,e,f30,f33,f4_1,f6_1,f9,l,wJ]
           ·linarith only[k,b]
           ·obtain z|z:=lt_or_ge x2 1
            ·obtain w8|w8:=lt_or_ge x4 2
             ·linarith only[f12_1,d,f30,g3_1,l,z,w8]
             ·obtain w9|w9:=lt_or_ge x10 (-2)
              ·linarith only[c,f10,kI,f18_1,b,d,f32,f34,f4_1,f6_1,g11_1,g3_1,v,z,w9]
              ·obtain wM|wM:=lt_or_ge ρ 5
               ·linarith only[d,f30,g3_1,l,z,wM]
               ·linarith only[c,f10,kI,f18_1,b,d,f32,f4_1,f6_1,g3_1,v,z,wM]
            ·obtain wN|wN:=lt_or_ge x8 (-3)
             ·obtain wO|wO:=lt_or_ge x3 7
              ·linarith only[f11_1,f19_1,d,f32,f33_1,g3,v,z,wN,wO]
              ·obtain wP|wP:=lt_or_ge x5 4
               ·linarith only[f11,f30_1,wO,wP]
               ·linarith only[c,f10,kI,f18_1,e,b,f30,f32,f3_1,f4_1,f6_1,v,z,wP]
             ·linarith only[c,f10,f13,kI,f18_1,e,b,f30,f33,f4_1,f6_1,l,wN]
         ·obtain p|p|p|⟨p,E⟩:=p
          ·obtain xa|xa:=lt_or_ge x4 2
           ·linarith only[c,f10,kI,f18_1,d,f30,p,f4_1,f9,g5_1,l,xa]
           ·obtain wQ|wQ:=lt_or_ge x10 (-2)
            ·linarith only[c,f10,kI,f19_1,d,f34,p,f5,f6,f9,g11_1,s,wQ]
            ·obtain F|F:=lt_or_ge ρ 5
             ·obtain b|b|b|b:=b
              ·linarith only[b,f30,p,l,F]
              ·linarith only[b,d,f7]
              ·linarith only[k,b]
              ·linarith only[c,f10,kI,f18_1,b,d,f30,p,f4_1,l,F]
             ·linarith only[c,f10,kI,f18_1,d,f34_1,p,f5,f6_1,f9,g11,wQ,F]
          ·linarith only[k,p]
          ·linarith only[c,f10,oK,kI,f18_1,d,f30,f34_1,p,f4_1,f6_1,f9,l]
          ·obtain wa|wa:=lt_or_ge x10 (-1)
           ·obtain wR|wR:=lt_or_ge x6 (-9)
            ·linarith only[c,f10,oK,kI,f19_1,d,f31_1,f34,E,f5,f6,f9,wa,wR]
            ·linarith only[f31,f34,E,s,wa,wR]
           ·linarith only[c,f10,oK,kI,f18_1,d,f30,f34_1,f4_1,f6_1,f9,g11,l,wa]
     ·linarith only[c,f10,f13,k,f19_1,e,f31_1,f4_1,f5,f9,C]
   ·obtain S|S:=lt_or_ge x5 2
    ·obtain T|T:=lt_or_ge x6 (-2)
     ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[oK,Fk,f19,f31_1,f7,T]
      ·linarith only[f12,f19_1,f30_1,f31_1,f7,h,S,T]
     ·obtain wS|wS:=lt_or_ge t 1
      ·obtain wT|wT:=lt_or_ge τ 4
       ·linarith only[c,f10,f12,f13,jW,f18_1,f5,f7,f9,h,wT]
       ·linarith only[c,f10,f13,jW,f18_1,f31,f5,f6,f9,T,wS,wT]
      ·obtain wU|wU:=lt_or_ge x7 1
       ·linarith only[f32_1,wS,wU]
       ·linarith only[c,f10,f12,jW,f18_1,f30_1,f31,f32,f4_1,f6_1,f9,h,S,T,wU]
    ·obtain k|k|k:=k
     ·linarith only[k,f30,S]
     ·linarith only[c,f10,f12,f13,kI,k,f18_1,f31,f4_1,f9,h,C]
     ·linarith only[c,f10,f12,f13,k,f18_1,f30,f31,f4_1,f9,h,C,S]
 ·obtain d|⟨d,f⟩:=d
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain wV|wV:=lt_or_ge x4 0
    ·obtain wW|wW:=lt_or_ge x9 1
     ·linarith only[f12_1,f13,Fk,f19,d,f34,f6,wV,wW]
     ·obtain o|o:=o
      ·linarith only[f19,o]
      ·obtain wb|wb:=lt_or_ge x8 1
       ·linarith only[f33_1,f34_1,wW,wb]
       ·obtain D|D:=lt_or_ge x4 (-1)
        ·obtain wc|wc:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,Fk,o,f32_1,f6,f8,D,wc]
         ·obtain xb|xb:=lt_or_ge x10 2
          ·linarith only[f12_1,Fk,e,f32,f34,f6_1,f8,g11_1,D,wc,xb]
          ·obtain wX|wX:=lt_or_ge x4 (-2)
           ·linarith only[c,f10,f12_1,f13,jW,f19,f19_1,o,f4_1,f9,wX]
           ·obtain wY|wY:=lt_or_ge x6 3
            ·linarith only[f12_1,Fk,e,f31_1,f32,f6_1,f8,D,wc,wY]
            ·linarith only[c,f10,f13,jW,f19_1,f31,f4_1,f8,f9,g5,wX,wY]
        ·obtain G|G:=lt_or_ge x2 2
         ·linarith only[c,f10,jW,f19_1,e,f3,f33,f4_1,f6_1,f8,f9,G,wb]
         ·obtain I|I:=lt_or_ge x1 1
          ·linarith only[c,f10,f13,jW,f19,f19_1,f33,f6_1,f9,g5,I,wb,D]
          ·linarith only[c,f10,f13,jW,f19,f19_1,f3_1,f9,g5,G,I,D]
    ·linarith only[c,f10,f12,f13,jW,f19,f19_1,f5,f7,f9,wV]
   ·obtain J|J:=lt_or_ge x3 1
    ·linarith only[f11_1,f19,J]
    ·linarith only[c,f10,f11,f13,jW,f18_1,e,f4_1,f5,f9,J]
  ·linarith only[c,f10,jW,f18_1,e,d,f,f5,f7,f9]
 ·obtain d|⟨d,f⟩:=d
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain K|K:=lt_or_ge x4 0
    ·obtain L|L:=lt_or_ge x8 1
     ·linarith only[f12_1,f13,Fk,f19,d,f33_1,f6,K,L]
     ·obtain M|M:=lt_or_ge x2 2
      ·linarith only[c,f10,jW,f19_1,e,f33,f4_1,f6_1,f8,f9,g3_1,L,M]
      ·linarith only[c,f10,f13,jW,f19_1,e,f3_1,f4_1,f8,f9,M]
    ·linarith only[c,f10,f12,f13,jW,f19,f19_1,f5,f7,f9,K]
   ·linarith only[c,f10,f13,jW,f18_1,f19,e,f4_1,f5,f9]
  ·linarith only[c,f10,jW,f18_1,e,d,f,f5,f7,f9]
lemma iwv{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(Ce 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))+3725355:=by
 have d:=ivH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRn s c b)
 linarith only[d]
lemma ivI(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ)(hh:ccx H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ):
 0<=1667944*H+2332056*a+107903*i+426875*m-1906817*x1-728414*xA+2084921*xC-21233*y+5830140*ρ-3999992*τ:=by
 obtain⟨_,_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,g,⟨Fk,f18_1⟩,f19,c,d,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,_,_,f112,_,_,_,_,_,_,⟨g2,g2_1⟩,_,⟨_,g4_1⟩,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! wd
 have b:0 <=-1667944*H-2332056*a-107903*i-426875*m+1906817*x1+728414*xA-2084921*xC+21233*y-5830140*ρ+3999992*τ-1:=by clear*-wd;omega
 obtain c|c|c|c:=c
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[c,d]
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19_1,c,d,f25,f25_1,f5,f9]
     ·linarith only[f13,Fk,f25,f6,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[f36_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge x9 2
      ·obtain h4|h4:=lt_or_ge x3 0
       ·obtain h5|h5:=lt_or_ge ρ (-1)
        ·linarith only[f112,d,g10_1,h3,h5]
        ·linarith only[b,f10,jW,f19_1,c,d,f26,f36,f4_1,f6_1,f9,h2,h5]
       ·linarith only[b,f10,f12,jW,f19_1,c,f26,f36,f4_1,f5,f6_1,f9,h2,h4]
      ·obtain h6|h6:=lt_or_ge t 3
       ·linarith only[b,f10,f13,jW,Fk,c,d,f26,f6,f9,g2,h3,h6]
       ·obtain h7|h7:=lt_or_ge x6 2
        ·linarith only[f36_1,h6,h7]
        ·obtain h8|h8:=lt_or_ge x9 4
         ·linarith only[b,f10,jW,f19_1,c,d,f26,f36,f4_1,f6_1,f9,g2_1,h7,h8]
         ·obtain h9|h9:=lt_or_ge t 5
          ·linarith only[b,f10,f13,jW,Fk,c,d,f26,f6,f9,g2,h8,h9]
          ·linarith only[b,f10,f13,jW,f19_1,c,d,f26,f4_1,f6_1,f9,h9]
  ·linarith only[f19,c]
 ·obtain e|e:=lt_or_ge x6 1
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[b,f10,f13,jW,Fk,f19,c,f26,f36_1,f5,f6,f9,e]
   ·linarith only[f13,f19_1,f36_1,f6,f7,e]
  ·obtain h|h:=lt_or_ge x3 1
   ·obtain j|j:=lt_or_ge x7 0
    ·linarith only[f12_1,oK,Fk,c,f37_1,f6,h,j]
    ·obtain f|f:=lt_or_ge τ 4
     ·obtain v|v:=lt_or_ge x2 2
      ·obtain w|w:=lt_or_ge x4 1
       ·linarith only[b,f10,jW,f18_1,c,f26,f34_1,f36,f4_1,f5,f6_1,f9,e,w]
       ·linarith only[f11_1,f34,v,w]
      ·linarith only[f11,f,v]
     ·obtain k|k:=lt_or_ge a 4
      ·obtain o|o:=lt_or_ge x5 (-1)
       ·obtain p|p:=lt_or_ge ρ 1
        ·linarith only[oK,f,k,p]
        ·obtain x|x:=lt_or_ge xC 1
         ·linarith only[b,f10,kI,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,j,o,p,x]
         ·linarith only[b,f10,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,j,k,o,p,x]
       ·linarith only[f12_1,f18_1,f35,h,f,k,o]
      ·obtain z|z:=lt_or_ge x9 2
       ·linarith only[g10_1,k,z]
       ·obtain l|l:=lt_or_ge x6 2
        ·linarith only[f12_1,f13,f36_1,f37,f6,h,j,f,l]
        ·obtain A|A:=lt_or_ge x7 1
         ·obtain B|B:=lt_or_ge xC 2
          ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[f19,f]
           ·linarith only[b,f10,kI,f19_1,c,f26,f36,f37_1,f6_1,f9,g2,z,l,A,B]
          ·linarith only[b,f10,f12_1,f18_1,c,f26,f36,f37,f4_1,f6_1,f9,h,j,l,B]
         ·obtain C|C:=lt_or_ge H 1
          ·linarith only[b,f10,kI,f18_1,c,f26,f36,f4_1,f6_1,f9,f,l,C]
          ·obtain D|D:=lt_or_ge a 7
           ·linarith only[b,f10,kI,f18_1,c,f26,f37,f4_1,f6_1,f9,f,A,D]
           ·linarith only[b,f10,kI,f18_1,c,f26,f4_1,f9,f,C,D]
   ·obtain n|n:=lt_or_ge x4 2
    ·obtain E|E:=lt_or_ge x7 0
     ·linarith only[b,f10,f12,jW,f26,f34_1,f36,f37_1,f4,f5,f6_1,f9,e,h,n,E]
     ·linarith only[b,f10,f12,jW,f18_1,f26,f34_1,f36,f37,f4_1,f6_1,f9,e,h,n,E]
    ·obtain g|g|g:=g
     ·linarith only[g,f34,n]
     ·obtain G|G:=lt_or_ge x2 5
      ·linarith only[f11_1,g,G]
      ·obtain q|q:=lt_or_ge x4 3
       ·linarith only[f11,f34_1,G,q]
       ·obtain r|r:=lt_or_ge ρ 5
        ·obtain I|I:=lt_or_ge x3 2
         ·linarith only[b,f10,oK,kI,f18_1,c,f26,f34,f4_1,f9,g4_1,q,I]
         ·obtain J|J:=lt_or_ge x5 (-8)
          ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[g,f19]
           ·linarith only[b,f10,oK,kI,f19_1,c,f26,f35_1,f4_1,f9,r,J]
          ·obtain K|K:=lt_or_ge x6 2
           ·linarith only[Fk,c,f34,f36_1,f6,q,r,K]
           ·linarith only[b,f10,f12,kI,f18_1,c,f26,f35,f36,f4_1,f6_1,f9,I,J,K]
        ·obtain s|s:=lt_or_ge x3 3
         ·obtain L|L:=lt_or_ge x7 (-4)
          ·linarith only[f12_1,oK,Fk,c,f37_1,f6,s,L]
          ·obtain M|M:=lt_or_ge xC 10
           ·obtain N|N:=lt_or_ge x2 7
            ·linarith only[b,f10,f11_1,kI,f18_1,f26,f36,f4_1,f5,f6_1,f9,e,r,N]
            ·linarith only[f11,kI,M,N]
           ·linarith only[b,f10,f12_1,f13,f18_1,c,f26,f37,f4_1,f6_1,f9,s,L,M]
         ·obtain O|O:=lt_or_ge x7 (-5)
          ·obtain P|P:=lt_or_ge ρ 7
           ·linarith only[oK,Fk,c,f37_1,f6,O,P]
           ·linarith only[b,f10,kI,f18_1,c,f26,f36,f4_1,f5,f6_1,f9,e,P]
          ·linarith only[b,f10,f12,kI,f18_1,c,f26,f36,f37,f4_1,f6_1,f9,e,s,O]
     ·linarith only[b,f10,g,f18_1,c,f26,f34,f36,f4_1,f5,f6_1,f9,e,n]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[f19,d]
   ·obtain Q|Q:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19,f19_1,d,f25,f25_1,f5,f9]
     ·linarith only[f13,Fk,f25,f6,Q]
    ·obtain u|u:=lt_or_ge x6 1
     ·linarith only[f36_1,Q,u]
     ·obtain R|R:=lt_or_ge x9 2
      ·obtain we|we:=lt_or_ge x3 0
       ·obtain S|S:=lt_or_ge ρ (-1)
        ·linarith only[f112,d,g10_1,R,S]
        ·linarith only[b,f10,jW,f19,f19_1,c,f26,f36,f4_1,f6_1,f9,u,S]
       ·linarith only[b,f10,f12,jW,f19,f19_1,f26,f36,f4_1,f5,f6_1,f9,u,we]
      ·obtain T|T:=lt_or_ge t 3
       ·linarith only[b,f10,f13,jW,Fk,f19,d,f26,f6,f9,g2,R,T]
       ·obtain U|U:=lt_or_ge x6 2
        ·linarith only[f36_1,T,U]
        ·obtain V|V:=lt_or_ge x9 4
         ·linarith only[b,f10,jW,f19,f19_1,d,f26,f36,f4_1,f6_1,f9,g2_1,U,V]
         ·obtain W|W:=lt_or_ge t 5
          ·linarith only[b,f10,f13,jW,Fk,f19,d,f26,f6,f9,g2,V,W]
          ·linarith only[b,f10,f13,jW,f19,f19_1,d,f26,f4_1,f6_1,f9,W]
  ·obtain F|F:=lt_or_ge x2 1
   ·linarith only[f11_1,f19,F]
   ·linarith only[b,f10,f11,f13,jW,f18_1,c,f26,f4_1,f5,f9,F]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[f19,d]
   ·obtain wa|wa:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19,f19_1,d,f25,f25_1,f5,f9]
     ·linarith only[f13,Fk,f25,f6,wa]
    ·obtain wb|wb:=lt_or_ge x6 1
     ·linarith only[f36_1,wa,wb]
     ·obtain wc|wc:=lt_or_ge x9 2
      ·linarith only[b,f10,f112,jW,f19_1,c,f26,f36,f4_1,f6_1,f9,g2_1,wb,wc]
      ·linarith only[b,f10,f112,f13,jW,f19_1,c,f26,f4_1,f9,g2,wc]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f26,f4_1,f5,f9]
lemma iww{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(Ce 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have d:=ivI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRo s c b)
 linarith only[d]
lemma ivJ(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 s y ρ τ φ:ℤ)(z:ccy H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 s y ρ τ φ):
 0<=1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*s-21233*y+5830140*ρ-3999992*τ-6071933:=by
 obtain⟨⟨hrz,_⟩,_,_,_,_,⟨f6,f6_1⟩,f8,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,c,⟨Fk,f18_1⟩,f19,⟨f21,f21_1⟩,⟨f23,f23_1⟩,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,⟨_,f111_1⟩,_,_,_,_,⟨gC,gC_1⟩,⟨_,g1_1⟩,⟨g2,_⟩,_,_,_,⟨g6,_⟩,_,_,⟨_,g9_1⟩⟩:=z
 by_contra! o
 have b:0 <=-1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*s+21233*y-5830140*ρ+3999992*τ+6071932:=by clear*-o;omega
 obtain d|d:=lt_or_ge x5 1
 ·linarith only[f13,Fk,f21,f25_1,f6,d]
 ·obtain n|n:=lt_or_ge x6 0
  ·obtain p|p:=lt_or_ge ρ 3
   ·linarith only[oK,Fk,f21_1,f25,f26_1,d,n,p]
   ·obtain q|q:=lt_or_ge x6 (-1)
    ·obtain c|c|c:=c
     ·linarith only[oK,c,Fk,f21,f25,f26_1,d,q]
     ·obtain u|u:=lt_or_ge x2 5
      ·linarith only[f11_1,c,u]
      ·obtain v|v:=lt_or_ge x3 3
       ·linarith only[f11,f23_1,u,v]
       ·obtain r|r:=lt_or_ge x4 (-8)
        ·obtain w|w:=lt_or_ge ρ 6
         ·linarith only[oK,Fk,f21_1,f24_1,r,w]
         ·obtain x|x:=lt_or_ge x3 4
          ·linarith only[Fk,f21,f23_1,f24_1,r,w,x]
          ·obtain g|g:=lt_or_ge x7 2
           ·linarith only[kI,f23,gC,g,x]
           ·linarith only[b,f10,oK,kI,f18_1,f21_1,f25,f6_1,f9,g2,g9_1,gC_1,d,g]
        ·linarith only[b,f10,kI,f18_1,f21_1,f23,f24,f25,f6_1,f9,g2,g9_1,d,v,r]
     ·linarith only[b,f10,oK,c,f18_1,f21_1,f25,f26_1,f6_1,f9,g2,g9_1,d,q]
    ·obtain h|h:=lt_or_ge s 2
     ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[Fk,f19,f21,f25,f26_1,d,n,p]
      ·linarith only[kI,f19_1,f21,f25,f26_1,d,h,n,p]
     ·obtain j|j:=lt_or_ge τ 6
      ·linarith only[b,f10,f111_1,f21,f9,g1_1,g2,g6,g9_1,d,h,j,n,p,hrz]
      ·obtain k|k:=lt_or_ge x3 2
       ·linarith only[f23_1,j,k]
       ·linarith only[b,f10,oK,kI,f18_1,f21_1,f23,f26,f6_1,f9,g2,g9_1,k,q]
  ·obtain e|e:=lt_or_ge ρ 2
   ·obtain f|f:=lt_or_ge x6 1
    ·linarith only[oK,Fk,f21_1,f25,f26_1,d,e,f]
    ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[b,f10,oK,jW,f19_1,f21_1,f26,f6_1,f8,f9,g2,g9_1,f]
     ·linarith only[b,f10,oK,jW,f18_1,f19,f21_1,f26,f6_1,f9,g2,g9_1,f]
   ·obtain l|l:=lt_or_ge x2 2
    ·linarith only[b,f10,f11_1,jW,f18_1,f21,f25,f6_1,f9,g2,g9_1,d,e,l]
    ·linarith only[b,f10,f11,kI,f18_1,f21_1,f26,f6_1,f9,g2,g9_1,e,l,n]
lemma iwx{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(Ce 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))-6071933:=by
 have d:=ivJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRp s c b)
 linarith only[d]
lemma ivK(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ)(hh:ccz H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ):
 0<=1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*xC-21233*y+5830140*ρ-3999992*τ:=by
 obtain⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,e,⟨Fk,f18_1⟩,d,_,_,c,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f111,_⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,_,_,_,_,_,⟨g10,_⟩⟩:=hh
 by_contra! ws
 have b:0 <=-1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*xC+21233*y-5830140*ρ+3999992*τ-1:=by clear*-ws;omega
 obtain c|c|c:=c
 ·obtain k|k:=lt_or_ge t 1
  ·obtain h2|h2:=lt_or_ge x8 (-1)
   ·obtain h3|h3:=lt_or_ge x3 3
    ·linarith only[f11_1,f13,oK,Fk,f35_1,f6,f7,h2,h3]
    ·obtain h4|h4:=lt_or_ge x5 2
     ·linarith only[f11,f32_1,h3,h4]
     ·obtain e|e|e:=e
      ·linarith only[e,f32,h4]
      ·obtain h5|h5:=lt_or_ge x3 5
       ·linarith only[f11_1,e,h5]
       ·obtain h6|h6:=lt_or_ge x5 3
        ·linarith only[f11,f32_1,h5,h6]
        ·obtain h7|h7:=lt_or_ge x4 3
         ·obtain h8|h8:=lt_or_ge x6 (-9)
          ·obtain h9|h9:=lt_or_ge xC 9
           ·linarith only[oK,kI,Fk,f33_1,f7,h8,h9]
           ·obtain x|x:=lt_or_ge τ 13
            ·linarith only[oK,Fk,f33_1,f7,x,h8]
            ·linarith only[f12_1,Fk,c,f6,k,x,h7]
          ·linarith only[f12_1,f13,f32,f33,f6,k,h6,h7,h8]
         ·obtain z|z:=lt_or_ge x3 8
          ·obtain A|A:=lt_or_ge x5 4
           ·linarith only[b,f10,f12,f13,kI,f5,f6,f7,f9,gdv,k,A,h7]
           ·linarith only[f11_1,f32,z,A]
          ·obtain B|B:=lt_or_ge x9 2
           ·linarith only[f11,kI,gC,z,B]
           ·linarith only[b,f10,f13,oK,kI,Fk,f5,f6,f9,gC_1,k,B]
      ·linarith only[b,f10,f13,oK,e,Fk,f32,f5,f6,f9,k,h4]
   ·obtain C|C:=lt_or_ge x4 1
    ·obtain D|D:=lt_or_ge τ 3
     ·obtain E|E:=lt_or_ge x5 1
      ·linarith only[b,f10,f13,jW,Fk,c,f5,f6,f9,gdv,k,E]
      ·linarith only[f32,D,E]
     ·linarith only[f12_1,f13,f35,f6,k,C,D,h2]
    ·obtain G|G:=lt_or_ge x3 2
     ·linarith only[b,f10,f11_1,f12,f13,jW,f5,f6,f7,f9,k,C,G]
     ·linarith only[b,f10,f11,f13,kI,f35,f5,f6,f7,f9,k,G,h2]
  ·obtain f|f:=lt_or_ge x7 1
   ·linarith only[f34_1,k,f]
   ·obtain d|d:=d
    ·linarith only[b,f10,oK,jW,d,c,f34,f4_1,f5,f6_1,f9,f]
    ·obtain g|g:=lt_or_ge x2 1
     ·obtain I|I:=lt_or_ge x4 1
      ·obtain J|J:=lt_or_ge x6 (-2)
       ·linarith only[f12_1,oK,Fk,f33_1,g3_1,g,I,J]
       ·obtain K|K:=lt_or_ge x8 0
        ·linarith only[f33,f34,f35_1,f,J,K]
        ·linarith only[b,f10,oK,jW,d,f3,f34,f35,f4_1,f6_1,f9,f,g,K]
      ·obtain p|p:=lt_or_ge x5 2
       ·linarith only[b,f10,f12,jW,d,f32_1,f34,f4_1,f5,f6_1,f9,f,I,p]
       ·obtain e|e|e:=e
        ·linarith only[e,f32,p]
        ·obtain L|L:=lt_or_ge x3 5
         ·linarith only[f11_1,e,L]
         ·obtain M|M:=lt_or_ge x5 3
          ·linarith only[f11,f32_1,L,M]
          ·obtain N|N:=lt_or_ge ρ 5
           ·linarith only[oK,f32,g3_1,g,M,N]
           ·linarith only[b,f10,oK,kI,d,f34,f4_1,f6_1,f9,g3_1,f,g,N]
        ·linarith only[b,f10,oK,e,d,f32,f34,f4_1,f6_1,f9,g3_1,f,g,p]
     ·obtain h|h:=lt_or_ge x8 0
      ·obtain O|O:=lt_or_ge x3 3
       ·linarith only[f11_1,oK,Fk,f34,f35_1,g3,f,g,h,O]
       ·obtain q|q:=lt_or_ge x5 2
        ·linarith only[f11,f32_1,O,q]
        ·obtain e|e|e:=e
         ·linarith only[e,f32,q]
         ·obtain P|P:=lt_or_ge x3 5
          ·linarith only[f11_1,e,P]
          ·obtain Q|Q:=lt_or_ge x5 3
           ·linarith only[f11,f32_1,P,Q]
           ·obtain r|r:=lt_or_ge x6 (-8)
            ·obtain R|R:=lt_or_ge xC 9
             ·linarith only[b,f10,kI,Fk,c,f33_1,f3_1,f4,f9,g,r,R]
             ·obtain S|S:=lt_or_ge x3 7
              ·linarith only[b,f10,f11_1,Fk,c,f33_1,f3_1,f4,f9,g,r,R,S]
              ·obtain T|T:=lt_or_ge x5 4
               ·linarith only[f11,f32_1,S,T]
               ·linarith only[b,f10,kI,Fk,c,f32,f34,f3_1,f4_1,f6_1,f9,f,g,T]
            ·obtain U|U:=lt_or_ge x8 (-3)
             ·linarith only[f33,f34,f35_1,f,r,U]
             ·linarith only[b,f10,f13,kI,d,c,f32,f35,f4_1,f6_1,f9,Q,U]
         ·linarith only[b,f10,e,Fk,c,f32,f34,f3_1,f4_1,f6_1,f9,f,g,q]
      ·obtain l|l:=lt_or_ge t 3
       ·obtain s|s:=lt_or_ge x2 2
        ·obtain V|V:=lt_or_ge τ 3
         ·obtain W|W:=lt_or_ge x5 1
          ·linarith only[b,f10,jW,Fk,c,f34,f3_1,f6_1,f9,g3_1,gdv,f,g,W]
          ·linarith only[f32,V,W]
         ·linarith only[b,f10,jW,d,f35,f3_1,f6_1,f9,g3_1,h,l,s,V]
        ·obtain F|F:=lt_or_ge ρ 1
         ·linarith only[b,f10,f111,f13,jW,Fk,c,f9,g2,l,s,F]
         ·linarith only[b,f10,f111,f13,jW,d,f35,f9,g2,h,l,s,F]
       ·obtain j|j:=lt_or_ge x6 (-1)
        ·obtain u|u:=lt_or_ge x2 2
         ·linarith only[b,f10,oK,jW,d,f33_1,f35,f3_1,f6_1,f9,g3_1,h,j,u]
         ·obtain wa|wa:=lt_or_ge xC 1
          ·linarith only[b,f10,kI,Fk,c,f33_1,f3_1,f4,f9,j,u,wa]
          ·obtain wb|wb:=lt_or_ge x3 3
           ·linarith only[b,f10,f11_1,Fk,c,f33_1,f3_1,f4,f9,j,u,wa,wb]
           ·linarith only[b,f10,f11,kI,d,c,f33_1,f35,f4_1,f6_1,f9,h,j,wb]
        ·obtain n|n:=lt_or_ge x7 2
         ·linarith only[f34_1,l,n]
         ·obtain wc|wc:=lt_or_ge x2 3
          ·obtain wd|wd:=lt_or_ge x8 1
           ·linarith only[f33,f34,f35_1,j,n,wd]
           ·linarith only[b,f10,jW,d,c,f34,f35,f4_1,f6_1,f9,g3_1,n,wc,wd]
          ·linarith only[b,f10,jW,kI,Fk,c,f34,f3_1,f4_1,f6_1,f9,n,wc]
 ·obtain d|d:=d
  ·obtain v|v:=lt_or_ge x7 1
   ·linarith only[b,f10,f111,f13,oK,jW,Fk,d,f34_1,f5,f9,v]
   ·obtain w|w:=lt_or_ge x4 0
    ·obtain we|we:=lt_or_ge x6 2
     ·linarith only[f12_1,Fk,c,f33_1,f34,f6_1,f8,v,w,we]
     ·obtain wf|wf:=lt_or_ge x7 2
      ·linarith only[f12_1,f13,f33,f34_1,f6,f8,w,we,wf]
      ·obtain o|o:=lt_or_ge ρ (-2)
       ·obtain wt|wt:=lt_or_ge x4 (-1)
        ·obtain wu|wu:=lt_or_ge x2 4
         ·linarith only[f13,f18_1,c,f8,g3_1,o,wu]
         ·obtain wg|wg:=lt_or_ge x7 3
          ·linarith only[f13,Fk,c,f34_1,f6,f8,o,wg]
          ·linarith only[b,f10,f13,jW,f18_1,c,f34,f4_1,f6_1,f8,f9,wg]
        ·linarith only[f12,o,wt]
       ·linarith only[b,f10,jW,f18_1,d,c,f34,f4_1,f6_1,f9,wf,o]
    ·linarith only[b,f10,f12,jW,f18_1,d,f34,f4_1,f5,f6_1,f9,v,w]
  ·obtain wh|wh:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,Fk,c,f5,f6,f9,wh]
   ·obtain wi|wi:=lt_or_ge x2 1
    ·linarith only[b,f10,jW,d,c,f4_1,f6_1,f8,f9,g3_1,wh,wi]
    ·obtain wj|wj:=lt_or_ge t 2
     ·linarith only[b,f10,f111,f13,jW,Fk,c,f3_1,f9,g10,gC,wi,wj]
     ·obtain wk|wk:=lt_or_ge x2 2
      ·linarith only[b,f10,jW,d,c,f3_1,f6_1,f9,g10,g3_1,gC,wj,wk]
      ·obtain wl|wl:=lt_or_ge t 3
       ·linarith only[b,f10,f111,f13,jW,Fk,c,f3_1,f9,g10,gC,wk,wl]
       ·obtain wm|wm:=lt_or_ge x2 3
        ·linarith only[b,f10,jW,d,c,f3_1,f6_1,f9,g10,g3_1,gC,wl,wm]
        ·linarith only[b,f10,f13,jW,d,c,f3_1,f4_1,f8,f9,wm]
 ·obtain d|d:=d
  ·obtain wn|wn:=lt_or_ge x7 1
   ·linarith only[b,f10,f111,f13,oK,jW,Fk,d,f34_1,f5,f9,wn]
   ·obtain wo|wo:=lt_or_ge x4 0
    ·obtain wp|wp:=lt_or_ge x6 2
     ·linarith only[f12_1,c,f33_1,f8,wo,wp]
     ·linarith only[b,f10,f13,jW,f18_1,c,f33,f4_1,f8,f9,wp]
    ·linarith only[b,f10,f12,jW,f18_1,d,f34,f4_1,f5,f6_1,f9,wn,wo]
  ·obtain wq|wq:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,c,f5,f6,f9,g10,gC,wq]
   ·obtain wr|wr:=lt_or_ge x2 1
    ·linarith only[b,f10,jW,d,f3,c,f4_1,f6_1,f9,g10,gC,wq,wr]
    ·linarith only[b,f10,f13,jW,d,c,f3_1,f4_1,f9,g10,gC,wr]
lemma iwy{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(Ce 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))+0:=by
 have d:=ivK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRq s c b)
 linarith only[d]
lemma iKW{h:ℤ}{l:ℕ}(d:h=4)(c:3<=l/\l<=4):
 c1p ⟨291507,1667944,0,-21233,-1667936,2084921,0⟩ bsE h l:=by
 subst h
 intro k a H ρ τ y t φ i m s b
 have f:=s.kind
 interval_cases k
 ·have v:=iwu s b c
  norm_num[bsE,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwv s b c
  norm_num[bsE,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iww s b c
  by_cases e:(1:ℤ)<=a<;>norm_num[bsE,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iwx s b c
  norm_num[bsE,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwy s b c
  norm_num[bsE,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iK6{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(f:4*U<=W+n0+n1)(e:S<=2097152+8*U)
 (paid:bsE.total
  ((⟨291507,1667944,0,-21233,-1667936,2084921,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bsE
   3999993 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bsE,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,f,e]
def bsF:tK:=⟨6717445,3439292,393693,1274872,5679,728414,22467⟩
lemma ivL(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 P y ρ τ φ:ℤ)(F:ccv H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 P y ρ τ φ):
 0<=1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*P-28720*y+5770240*ρ-3999993*τ+6717445:=by
 obtain⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,e,⟨Fk,f18_1⟩,f19,c,d,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,_,_,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_,_,_,_,_,⟨g10,g10_1⟩⟩:=F
 by_contra! L
 have b:0 <=-1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*P+28720*y-5770240*ρ+3999993*τ-6717446:=by clear*-L;omega
 obtain c|c|c|c:=c
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[c,d]
   ·linarith only[b,f10,f13,oK,jW,f19_1,c,d,f4_1,f9]
  ·linarith only[f19,c]
 ·obtain h|h:=lt_or_ge t 1
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[b,f10,f13,jW,f19,f19_1,c,f4_1,f5,f9]
   ·obtain N|N:=lt_or_ge x3 1
    ·obtain T|T:=lt_or_ge x7 (-1)
     ·linarith only[f12_1,oK,f19_1,c,f27_1,f6,N,T]
     ·obtain Q|Q:=lt_or_ge ρ 1
      ·obtain U|U:=lt_or_ge x7 0
       ·linarith only[oK,f19_1,c,f27_1,f6,Q,U]
       ·linarith only[f13,f19,f27,f6,h,Q,U]
      ·obtain V|V:=lt_or_ge x2 2
       ·linarith only[b,f10,f11_1,f13,jW,f18_1,f5,f7,f9,Q,V]
       ·linarith only[f11,f12_1,f13,f27,f6,h,N,T,V]
    ·obtain R|R:=lt_or_ge x7 (-2)
     ·obtain e|e|e:=e
      ·linarith only[f13,oK,e,f19_1,f27_1,f6,f7,R]
      ·obtain W|W:=lt_or_ge x2 5
       ·linarith only[f11_1,e,W]
       ·obtain S|S:=lt_or_ge x4 3
        ·linarith only[f11,f24_1,W,S]
        ·obtain M|M:=lt_or_ge x3 2
         ·linarith only[f12_1,f19_1,c,f24,f6,h,M,S]
         ·obtain l|l:=lt_or_ge x5 (-9)
          ·obtain p|p:=lt_or_ge ρ 5
           ·linarith only[oK,f19_1,c,f25_1,f6,h,l,p]
           ·obtain q|q:=lt_or_ge x3 3
            ·obtain r|r:=lt_or_ge x4 4
             ·linarith only[f19_1,f24_1,f25_1,f7,l,p,r]
             ·linarith only[f12_1,f19_1,c,f24,f6,h,q,r]
            ·obtain s|s:=lt_or_ge x7 (-6)
             ·linarith only[b,f10,f13,oK,kI,f19_1,f27_1,f5,f6,f9,h,s]
             ·linarith only[b,f10,f12,f13,kI,f18_1,f27,f5,f6,f9,h,q,s]
          ·linarith only[b,f10,f13,kI,f18_1,f24,f25,f5,f6,f9,h,l,S]
      ·linarith only[b,f10,f13,oK,e,f19_1,f27_1,f5,f6,f9,h,R]
     ·obtain u|u:=lt_or_ge P 2
      ·obtain v|v:=lt_or_ge x2 3
       ·linarith only[b,f10,f11_1,f12,f13,jW,f18_1,f5,f7,f9,v,N]
       ·linarith only[f11,kI,u,v]
      ·obtain w|w:=lt_or_ge τ 6
       ·linarith only[b,f10,f12,f13,f18_1,f5,f7,f9,u,w,N]
       ·linarith only[b,f10,f13,kI,f18_1,f27,f5,f6,f9,h,w,R]
  ·obtain f|f:=lt_or_ge x6 1
   ·linarith only[f26_1,h,f]
   ·obtain g|g:=lt_or_ge x9 1
    ·obtain x|x:=lt_or_ge ρ 1
     ·linarith only[b,f10,oK,jW,f18_1,f26,f4_1,f6_1,f9,g2_1,f,g,x]
     ·obtain z|z:=lt_or_ge x2 3
      ·linarith only[b,f10,f11_1,jW,f18_1,f26,f4_1,f5,f6_1,f9,f,x,z]
      ·obtain A|A:=lt_or_ge x4 2
       ·linarith only[f11,f24_1,z,A]
       ·linarith only[b,f10,oK,kI,f18_1,f24,f26,f4_1,f6_1,f9,g2_1,f,g,A]
    ·obtain j|j:=lt_or_ge x7 0
     ·obtain n|n:=lt_or_ge x3 1
      ·obtain O|O:=lt_or_ge P 2
       ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[oK,Fk,f19,f27_1,g10,h,g,j]
        ·obtain B|B:=lt_or_ge x2 3
         ·linarith only[f11_1,oK,f19_1,f26,f27_1,g10,f,g,j,B]
         ·linarith only[f11,kI,O,B]
       ·obtain C|C:=lt_or_ge x4 2
        ·linarith only[oK,Fk,f24_1,f26,f27_1,g10,f,g,j,C]
        ·linarith only[b,f10,f12_1,oK,kI,f18_1,c,f24,f4_1,f9,n,C]
      ·obtain e|e|e:=e
       ·linarith only[b,f10,f12,kI,e,f18_1,f26,f4_1,f6_1,f9,g2,f,g,n]
       ·obtain D|D:=lt_or_ge x2 5
        ·linarith only[f11_1,e,D]
        ·obtain E|E:=lt_or_ge x4 3
         ·linarith only[f11,f24_1,D,E]
         ·linarith only[b,f10,kI,f18_1,c,f24,f26,f4_1,f6_1,f9,g2,f,g,E]
       ·linarith only[b,f10,f12,e,f18_1,c,f26,f4_1,f6_1,f9,g2,f,g,n]
     ·obtain k|k:=lt_or_ge a 5
      ·obtain o|o:=lt_or_ge x9 2
       ·obtain G|G:=lt_or_ge x2 2
        ·linarith only[b,f10,f11_1,jW,f18_1,c,f26,f6_1,f9,g10_1,g2,f,g,G]
        ·linarith only[b,f10,f11,oK,kI,f18_1,f27,f6_1,f9,g10_1,g2,j,o,G]
       ·obtain I|I:=lt_or_ge τ 4
        ·linarith only[b,f10,f13,jW,f18_1,c,f9,g2,k,o,I]
        ·linarith only[b,f10,kI,f18_1,c,f27,f6_1,f9,g2,j,k,o,I]
      ·obtain J|J:=lt_or_ge t 3
       ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[b,f10,f13,jW,f19,f19_1,c,f9,g10_1,g2,k]
        ·linarith only[f13,f19_1,f6,k,J]
       ·obtain K|K:=lt_or_ge x6 2
        ·linarith only[f26_1,J,K]
        ·linarith only[b,f10,jW,kI,f18_1,c,f26,f4_1,f6_1,f9,k,K]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[f19,d]
   ·linarith only[b,f10,f13,oK,jW,f19,f19_1,d,f4_1,f9]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f4_1,f5,f9]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[f19,d]
   ·linarith only[b,f10,f13,oK,jW,f19,f19_1,d,f4_1,f9]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f4_1,f5,f9]
lemma iwz{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(Ce 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))+6717445:=by
 have d:=ivL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRm s c b)
 linarith only[d]
lemma ivM(H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ)(hh:ccw H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ):
 0<=1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*xC-28720*y+5770240*ρ-3999993*τ+3439292:=by
 obtain⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,k,⟨Fk,f18_1⟩,f19,e,l,c,d,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,v,h,_,⟨_,f111_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,⟨g5,g5_1⟩,_,⟨g7,_⟩,_,_,_,⟨g11,g11_1⟩,_⟩:=hh
 by_contra! xf
 have b:0 <=-1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*xC+28720*y-5770240*ρ+3999993*τ-3439293:=by clear*-xf;omega
 obtain e|e|e|e:=e
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain l|l:=l
   ·linarith only[e,l]
   ·obtain d|⟨d,f⟩:=d
    ·obtain h1|h1:=lt_or_ge x2 2
     ·obtain h2|h2:=lt_or_ge x7 1
      ·obtain h3|h3:=lt_or_ge x4 0
       ·linarith only[f12_1,f13,Fk,d,f32_1,f6,f8,h2,h3]
       ·linarith only[b,f10,f12,f13,jW,f19_1,e,f5,f7,f9,h3]
      ·linarith only[b,f10,jW,f19_1,e,d,f3,f32,f4_1,f6_1,f9,h1,h2]
     ·obtain h4|h4:=lt_or_ge x6 2
      ·linarith only[Fk,e,d,f31_1,g3,h1,h4]
      ·obtain h5|h5:=lt_or_ge x9 4
       ·linarith only[b,f10,f13,jW,f19_1,f31,f34,f4_1,f6,f8,f9,h4,h5]
       ·obtain h6|h6:=lt_or_ge x2 4
        ·linarith only[b,f10,jW,f19_1,f31,f34_1,f4_1,f6_1,f8,f9,g3_1,h4,h5,h6]
        ·obtain h7|h7:=lt_or_ge x10 2
         ·linarith only[f13,Fk,f6,g11_1,g3,h5,h6,h7]
         ·obtain h8|h8:=lt_or_ge x6 3
          ·linarith only[Fk,e,l,f31_1,g3,h6,h8]
          ·obtain h9|h9:=lt_or_ge x2 5
           ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f8,f9,g3_1,h8,h9]
           ·obtain wm|wm:=lt_or_ge x7 3
            ·linarith only[f13,Fk,f32_1,f6,g3,wm,h9]
            ·obtain wn|wn:=lt_or_ge x8 4
             ·linarith only[b,f10,jW,Fk,e,l,f32,f33_1,f3_1,f6_1,f9,wm,wn,h9]
             ·obtain wo|wo:=lt_or_ge x7 4
              ·linarith only[b,f10,f13,jW,f19_1,f32_1,f33,f4_1,f6,f8,f9,wn,wo]
              ·obtain wa|wa:=lt_or_ge ρ (-6)
               ·obtain xg|xg:=lt_or_ge x4 (-3)
                ·obtain wp|wp:=lt_or_ge a 19
                 ·linarith only[l,f8,wa,wp]
                 ·obtain wq|wq:=lt_or_ge x7 5
                  ·linarith only[f13,Fk,f32_1,f6,wp,wq]
                  ·linarith only[b,f10,f13,jW,f19_1,e,l,f32,f4_1,f6_1,f9,wq]
                ·linarith only[f12,wa,xg]
               ·linarith only[b,f10,jW,f19_1,e,l,f32,f4_1,f6_1,f9,wo,wa]
    ·linarith only[e,f]
  ·linarith only[f19,e]
 ·obtain j|j:=lt_or_ge x4 1
  ·obtain g|g:=lt_or_ge x6 (-2)
   ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[oK,Fk,f19,f31_1,f7,g]
    ·obtain d|⟨d,f⟩:=d
     ·obtain wb|wb:=lt_or_ge x7 1
      ·linarith only[f12_1,f19_1,e,d,f31_1,f32_1,f6,j,g,wb]
      ·obtain c|c|c|c:=c
       ·linarith only[f12_1,f19_1,c,d,f31_1,j,g]
       ·obtain xh|xh:=lt_or_ge xC 2
        ·linarith only[kI,f19_1,e,c,f31_1,f32,f6_1,g,wb,xh]
        ·obtain wr|wr:=lt_or_ge τ 6
         ·linarith only[f19_1,e,c,f31_1,f32,f6_1,g,wb,wr]
         ·obtain ws|ws:=lt_or_ge x5 2
          ·linarith only[f30_1,wr,ws]
          ·linarith only[b,f10,f12_1,kI,f18_1,e,c,f30,f4_1,f9,j,ws]
       ·linarith only[f19_1,c,d,f31_1,f7,g]
       ·obtain wt|wt:=lt_or_ge x3 3
        ·linarith only[f11_1,f12_1,f19_1,d,f31_1,j,g,wt]
        ·obtain wu|wu:=lt_or_ge x5 2
         ·linarith only[f11,f30_1,wt,wu]
         ·linarith only[b,f10,f12_1,kI,f18_1,e,c,d,f30,f4_1,j,wu]
     ·obtain xi|xi:=lt_or_ge xC 1
      ·linarith only[f12_1,oK,kI,f19_1,f31_1,j,g,xi]
      ·obtain Q|Q:=lt_or_ge τ 5
       ·linarith only[f12_1,oK,f19_1,f31_1,j,g,Q]
       ·obtain c|c|c|c:=c
        ·linarith only[f12_1,oK,c,j,Q]
        ·linarith only[c,d,f7]
        ·linarith only[c,Q]
        ·obtain wv|wv:=lt_or_ge x3 3
         ·linarith only[f11_1,Q,wv]
         ·obtain ww|ww:=lt_or_ge x5 2
          ·linarith only[f11,f30_1,wv,ww]
          ·linarith only[b,f10,f12_1,oK,kI,f18_1,c,d,f30,f4_1,j,ww]
   ·obtain w|w:=lt_or_ge t 1
    ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·obtain wx|wx:=lt_or_ge ρ 0
      ·linarith only[Fk,e,f6,f8,w,wx]
      ·linarith only[b,f10,f13,jW,f19,f19_1,f5,f7,f9,wx]
     ·obtain d|⟨d,f⟩:=d
      ·obtain wy|wy:=lt_or_ge x3 2
       ·obtain wz|wz:=lt_or_ge x5 1
        ·linarith only[f19,f30_1,wz]
        ·linarith only[f11_1,f30,wy,wz]
       ·linarith only[f11,f12_1,f13,f31,f6,j,g,w,wy]
      ·linarith only[f19_1,d,f6,f7,w]
    ·obtain s|s:=lt_or_ge x2 1
     ·obtain d|⟨d,f⟩:=d
      ·obtain R|R:=lt_or_ge x7 1
       ·linarith only[f32_1,w,R]
       ·obtain xj|xj:=lt_or_ge x10 0
        ·linarith only[f31,f32,f34,g11_1,g,R,xj]
        ·obtain wA|wA:=lt_or_ge x8 0
         ·linarith only[f31,f32,f33_1,g,R,wA]
         ·linarith only[b,f10,jW,f18_1,d,f3,f32,f33,f4_1,f6_1,f9,s,R,wA]
      ·obtain wB|wB:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,g,w,wB]
       ·obtain wC|wC:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,f34_1,g11,g,wB,wC]
        ·obtain wD|wD:=lt_or_ge x4 0
         ·linarith only[f12_1,oK,f,g3_1,s,wD]
         ·obtain wE|wE:=lt_or_ge x10 1
          ·obtain wF|wF:=lt_or_ge x5 1
           ·linarith only[f,f30_1,wF]
           ·linarith only[f12_1,f18_1,f30,f33,f34,g11_1,g3_1,j,s,wC,wE,wF]
          ·linarith only[b,f10,oK,jW,f18_1,f34_1,f4_1,f6_1,f9,g11,g3_1,g5,s,wD,wE]
     ·obtain B|B:=lt_or_ge t 2
      ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[b,f10,jW,f19,f19_1,e,f3_1,f4_1,f6_1,f9,w,s]
       ·obtain wG|wG:=lt_or_ge x7 1
        ·linarith only[f32_1,w,wG]
        ·linarith only[f32,B,wG]
      ·obtain xk|xk:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,g,B,xk]
       ·obtain u|u:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,g,B,u]
        ·obtain p|p:=lt_or_ge a 5
         ·obtain n|n:=lt_or_ge x2 2
          ·obtain q|q:=lt_or_ge x3 2
           ·obtain wH|wH:=lt_or_ge x5 1
            ·linarith only[b,f10,jW,f18_1,e,f3_1,f6_1,f9,g3_1,gdv,s,B,wH]
            ·linarith only[f11_1,f30,q,wH]
           ·obtain c|c|c|c:=c
            ·linarith only[c,g3,s]
            ·linarith only[f11,f12_1,f18_1,c,f33,f6_1,g3_1,j,u,n,q]
            ·linarith only[f11,c,q]
            ·obtain h|h|h|h|h|h|h|h|h:=h
             ·linarith only[f12_1,f18_1,f31,h,g3_1,j,g,n]
             ·linarith only[f11,h,q]
             ·linarith only[h,g3_1,n]
             ·linarith only[b,f10,f11,kI,f18_1,c,f31,f33,h,f6_1,g2,g,s,u,q]
             ·linarith only[b,f10,f11,kI,f18_1,c,f33,h,f3_1,f6_1,g3_1,u,n,q]
             ·linarith only[f11,oK,h,g3_1,n,q]
             ·linarith only[b,f10,f11,kI,f18_1,c,f31,h,f3_1,g3_1,g,n,q]
             ·linarith only[b,f10,f11,kI,f18_1,c,f33,h,f3_1,f6_1,g3_1,u,n,q]
             ·linarith only[b,f11,kI,f18_1,c,f31,f33,h,f3_1,f6_1,g3_1,g,u,n,q]
          ·obtain wc|wc:=lt_or_ge x4 0
           ·linarith only[b,f10,oK,jW,f18_1,e,f3_1,f9,g5_1,p,n,wc]
           ·obtain wd|wd:=lt_or_ge x10 1
            ·obtain S|S:=lt_or_ge τ 4
             ·obtain wI|wI:=lt_or_ge x3 2
              ·linarith only[b,f10,f111_1,f11_1,jW,f34,f3_1,f4,f9,g11_1,g5,B,n,wc,wd,wI]
              ·linarith only[f11,S,wI]
             ·obtain c|c|c|c:=c
              ·linarith only[c,g3,n]
              ·obtain wJ|wJ:=lt_or_ge t 3
               ·linarith only[b,f10,f13,jW,f18_1,f33,f3_1,f9,u,p,n,S,wJ]
               ·linarith only[f18_1,c,f6_1,p,wJ]
              ·linarith only[c,S]
              ·obtain wK|wK:=lt_or_ge x6 (-1)
               ·linarith only[f31_1,f33,f34,g11_1,u,wd,wK]
               ·linarith only[b,f10,f13,jW,f18_1,c,f3_1,g7,p,n,S,wK]
            ·linarith only[b,f10,jW,kI,f18_1,f34_1,f3_1,f6_1,f9,g11,g5,p,n,wc,wd]
         ·obtain wL|wL:=lt_or_ge t 3
          ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[b,f10,f13,jW,f19,f19_1,e,f3_1,f9,g3_1,p]
           ·linarith only[f13,f19_1,f6,p,wL]
          ·obtain T|T:=lt_or_ge x4 0
           ·linarith only[b,f10,f12_1,oK,jW,f18_1,e,f4_1,f9,p,T]
           ·obtain U|U:=lt_or_ge x7 2
            ·linarith only[f32_1,wL,U]
            ·obtain c|c|c|c:=c
             ·linarith only[c,p]
             ·obtain wM|wM:=lt_or_ge x3 3
              ·linarith only[b,f10,f11_1,jW,f18_1,c,f32,f4_1,f6_1,f9,g5,T,U,wM]
              ·obtain wN|wN:=lt_or_ge x5 2
               ·linarith only[f11,f30_1,wM,wN]
               ·linarith only[b,f10,f13,kI,f18_1,e,f30,f31,f4_1,f9,g,wN]
             ·linarith only[b,f10,jW,f18_1,c,f32,f4_1,f6_1,f9,g5,p,T,U]
             ·obtain wO|wO:=lt_or_ge x3 3
              ·linarith only[b,f10,f11_1,jW,f18_1,c,f32,f4_1,f6_1,g5,p,T,U,wO]
              ·obtain wP|wP:=lt_or_ge x5 2
               ·linarith only[f11,f30_1,wO,wP]
               ·linarith only[b,f10,f13,kI,f18_1,e,c,f30,f31,f4_1,g,wP]
  ·obtain C|C:=lt_or_ge x6 (-4)
   ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[oK,Fk,f19,f31_1,f7,C]
    ·obtain k|k|k:=k
     ·obtain wQ|wQ:=lt_or_ge x3 4
      ·linarith only[f11_1,oK,f19_1,f31_1,f7,C,wQ]
      ·linarith only[f11,k,wQ]
     ·obtain wR|wR:=lt_or_ge x3 5
      ·linarith only[f11_1,k,wR]
      ·obtain o|o:=lt_or_ge x5 3
       ·linarith only[f11,f30_1,wR,o]
       ·obtain r|r:=lt_or_ge t 1
        ·obtain d|⟨d,f⟩:=d
         ·obtain wS|wS:=lt_or_ge ρ 5
          ·linarith only[f19_1,e,f30,f6,o,r,wS]
          ·obtain V|V:=lt_or_ge x4 3
           ·obtain wT|wT:=lt_or_ge x6 (-10)
            ·linarith only[f12_1,f19_1,e,d,f31_1,f6,r,V,wT]
            ·obtain wU|wU:=lt_or_ge x3 7
             ·obtain wV|wV:=lt_or_ge x8 (-4)
              ·linarith only[f11_1,f13,f19_1,f33_1,f6,f7,wS,wU,wV]
              ·linarith only[f12_1,f13,f30,f33,f6,o,r,V,wV]
             ·linarith only[f11,f12_1,f13,f31,f6,r,V,wT,wU]
           ·obtain we|we:=lt_or_ge x11 2
            ·linarith only[b,f10,f12,f13,kI,f18_1,f5,f7,f9,gC,V,we]
            ·obtain wW|wW:=lt_or_ge ρ 8
             ·linarith only[b,f10,f13,f19_1,d,f5,f6,f9,gC_1,r,we,wW]
             ·obtain wX|wX:=lt_or_ge x3 11
              ·linarith only[b,f10,f11_1,f13,f18_1,f5,f7,f9,gC_1,we,wW,wX]
              ·linarith only[b,f10,f11,f13,kI,f19_1,d,f5,f6,f9,r,wX]
         ·linarith only[f19_1,d,f6,f7,r]
        ·obtain d|⟨d,f⟩:=d
         ·obtain x|x:=lt_or_ge x7 1
          ·linarith only[f32_1,r,x]
          ·obtain c|c|c|c:=c
           ·linarith only[b,f10,kI,f18_1,c,d,f30,f32,f5,f6_1,f9,o,x]
           ·obtain wY|wY:=lt_or_ge x8 (-3)
            ·obtain wZ|wZ:=lt_or_ge x3 7
             ·linarith only[f11_1,f19_1,e,c,f32,f33_1,f6_1,x,wY,wZ]
             ·obtain w0|w0:=lt_or_ge x5 4
              ·linarith only[f11,f30_1,wZ,w0]
              ·linarith only[b,f10,kI,f18_1,e,c,f30,f32,f4_1,f6_1,f9,x,w0]
            ·obtain w1|w1:=lt_or_ge t 3
             ·linarith only[b,f10,f13,kI,f18_1,f30,f33,f4_1,f6,f9,o,wY,w1]
             ·linarith only[b,f10,kI,f18_1,e,c,f30,f4_1,f6_1,f9,o,w1]
           ·linarith only[k,c]
           ·obtain wf|wf:=lt_or_ge x2 1
            ·linarith only[b,f10,kI,f18_1,c,d,f30,f32,f4_1,f6_1,g3_1,o,x,wf]
            ·obtain wg|wg:=lt_or_ge x8 (-3)
             ·obtain w2|w2:=lt_or_ge x3 7
              ·linarith only[f11_1,f19_1,d,f32,f33_1,g3,x,wf,wg,w2]
              ·obtain w3|w3:=lt_or_ge x5 4
               ·linarith only[f11,f30_1,w2,w3]
               ·linarith only[b,f10,kI,f18_1,e,c,f30,f32,f3_1,f4_1,f6_1,x,wf,w3]
             ·obtain w4|w4:=lt_or_ge t 3
              ·linarith only[b,f10,f13,kI,f18_1,c,f30,f33,f4_1,f6,o,wg,w4]
              ·linarith only[b,f10,kI,f18_1,e,c,f30,f33,f4_1,f6_1,o,wg,w4]
         ·obtain v|v|v|⟨v,wl⟩:=v
          ·obtain w5|w5:=lt_or_ge x7 1
           ·linarith only[f32_1,r,w5]
           ·linarith only[b,f10,kI,f18_1,d,f30,f32,v,f4_1,f6_1,f9,o,w5]
          ·linarith only[k,v]
          ·linarith only[b,f10,oK,kI,f18_1,d,f30,f34_1,v,f4_1,f6_1,f9,o]
          ·obtain w6|w6:=lt_or_ge x7 1
           ·linarith only[f32_1,r,w6]
           ·obtain w7|w7:=lt_or_ge x10 (-1)
            ·linarith only[b,f10,oK,kI,f18_1,d,f32,f34,wl,f4_1,f6_1,f9,w6,w7]
            ·linarith only[b,f10,oK,kI,f18_1,d,f30,f34_1,f4_1,f6_1,f9,g11,o,w7]
     ·linarith only[b,f10,f13,k,f19_1,e,f31_1,f4_1,f5,f9,C]
   ·obtain W|W:=lt_or_ge x5 2
    ·obtain F|F:=lt_or_ge x6 (-2)
     ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[oK,Fk,f19,f31_1,f7,F]
      ·linarith only[f12,f19_1,f30_1,f31_1,f7,j,W,F]
     ·obtain w8|w8:=lt_or_ge t 1
      ·obtain w9|w9:=lt_or_ge τ 4
       ·linarith only[b,f10,f12,f13,jW,f18_1,f5,f7,f9,j,w9]
       ·linarith only[b,f10,f13,jW,f18_1,f31,f5,f6,f9,F,w8,w9]
      ·obtain xa|xa:=lt_or_ge x7 1
       ·linarith only[f32_1,w8,xa]
       ·linarith only[b,f10,f12,jW,f18_1,f30_1,f31,f32,f4_1,f6_1,f9,j,W,F,xa]
    ·obtain k|k|k:=k
     ·linarith only[k,f30,W]
     ·linarith only[b,f10,f12,f13,kI,k,f18_1,f31,f4_1,f9,j,C]
     ·linarith only[b,f10,f12,f13,k,f18_1,f30,f31,f4_1,f9,j,C,W]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain l|l:=l
   ·linarith only[f19,l]
   ·obtain d|⟨d,f⟩:=d
    ·obtain xb|xb:=lt_or_ge x2 2
     ·obtain xc|xc:=lt_or_ge x7 1
      ·obtain xd|xd:=lt_or_ge x4 0
       ·linarith only[f12_1,f13,Fk,d,f32_1,f6,f8,xc,xd]
       ·linarith only[b,f10,f12,f13,jW,f19,f19_1,f5,f7,f9,xd]
      ·linarith only[b,f10,jW,f19_1,e,f32,f4_1,f6_1,f8,f9,g3_1,xb,xc]
     ·obtain xe|xe:=lt_or_ge x6 2
      ·linarith only[Fk,f19,d,f31_1,g3,xb,xe]
      ·obtain wh|wh:=lt_or_ge x9 4
       ·linarith only[b,f10,f13,jW,f19_1,f31,f34,f4_1,f6,f8,f9,xe,wh]
       ·obtain wi|wi:=lt_or_ge x2 4
        ·linarith only[b,f10,jW,f19_1,e,f3,f34_1,f4_1,f6_1,f8,f9,wh,wi]
        ·obtain wj|wj:=lt_or_ge x10 2
         ·linarith only[f13,Fk,f6,g11_1,g3,wj,wh,wi]
         ·obtain D|D:=lt_or_ge x6 3
          ·linarith only[Fk,f19,l,f31_1,g3,D,wi]
          ·obtain z|z:=lt_or_ge x2 5
           ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f8,f9,g3_1,D,z]
           ·obtain E|E:=lt_or_ge x7 3
            ·linarith only[f13,Fk,f32_1,f6,g3,z,E]
            ·obtain G|G:=lt_or_ge x8 4
             ·linarith only[Fk,f19,e,f32,f33_1,f6_1,g3,z,E,G]
             ·obtain I|I:=lt_or_ge x7 4
              ·linarith only[b,f10,f13,jW,f19_1,f32_1,f33,f4_1,f6,f8,f9,G,I]
              ·obtain A|A:=lt_or_ge ρ (-6)
               ·obtain wk|wk:=lt_or_ge x4 (-3)
                ·obtain J|J:=lt_or_ge a 19
                 ·linarith only[l,f8,A,J]
                 ·obtain K|K:=lt_or_ge x7 5
                  ·linarith only[f13,Fk,f32_1,f6,J,K]
                  ·linarith only[b,f10,f13,jW,f19,f19_1,l,f32,f4_1,f6_1,f9,K]
                ·linarith only[f12,A,wk]
               ·linarith only[b,f10,jW,f19,f19_1,e,f32,f4_1,f6_1,f9,I,A]
    ·linarith only[f19,f]
  ·obtain L|L:=lt_or_ge x3 1
   ·linarith only[f11_1,f19,L]
   ·linarith only[b,f10,f11,f13,jW,f18_1,e,f4_1,f5,f9,L]
 ·obtain d|⟨d,f⟩:=d
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain M|M:=lt_or_ge x8 1
    ·obtain N|N:=lt_or_ge ρ 0
     ·linarith only[f13,Fk,f19,d,f33_1,f6,M,N]
     ·linarith only[b,f10,f13,jW,f19,f19_1,f5,f7,f9,N]
    ·obtain O|O:=lt_or_ge x2 2
     ·linarith only[b,f10,jW,f19_1,e,f3,f33,f4_1,f6_1,f8,f9,M,O]
     ·obtain P|P:=lt_or_ge x6 2
      ·linarith only[Fk,e,f31_1,g3,O,P]
      ·linarith only[b,f10,f13,jW,f19_1,e,f31,f4_1,f8,f9,P]
   ·linarith only[b,f10,f13,jW,f18_1,f19,e,f4_1,f5,f9]
  ·linarith only[b,f10,jW,f18_1,e,d,f,f5,f7,f9]
lemma iwA{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(Ce 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))+3439292:=by
 have d:=ivM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRn s c b)
 linarith only[d]
lemma ivN(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ)(hh:ccx H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ):
 0<=1836160*H+2163840*a+5679*i+22467*m-1274872*x1-728414*xA+2114873*xC-28720*y+5770240*ρ-3999993*τ:=by
 obtain⟨_,_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,g,⟨Fk,f18_1⟩,f19,c,d,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,_,_,f112,_,_,_,_,_,_,⟨g2,g2_1⟩,_,⟨_,g4_1⟩,_,_,_,_,_,⟨g10,g10_1⟩⟩:=hh
 by_contra! wd
 have b:0 <=-1836160*H-2163840*a-5679*i-22467*m+1274872*x1+728414*xA-2114873*xC+28720*y-5770240*ρ+3999993*τ-1:=by clear*-wd;omega
 obtain c|c|c|c:=c
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[c,d]
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19_1,c,d,f25,f25_1,f5,f9]
     ·linarith only[f13,Fk,f25,f6,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[f36_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge x9 2
      ·linarith only[b,f10,jW,f19_1,c,d,f26,f36,f4_1,f6_1,f9,g2_1,h2,h3]
      ·obtain h4|h4:=lt_or_ge t 3
       ·obtain h5|h5:=lt_or_ge ρ (-1)
        ·linarith only[f112,f13,Fk,d,f6,h4,h5]
        ·linarith only[b,f10,f13,jW,f19_1,c,f26,f9,g10,g2,h3,h5]
       ·obtain h6|h6:=lt_or_ge x6 2
        ·linarith only[f36_1,h4,h6]
        ·obtain h7|h7:=lt_or_ge x9 4
         ·linarith only[b,f10,jW,f19_1,c,d,f26,f36,f4_1,f6_1,f9,g2_1,h6,h7]
         ·obtain h8|h8:=lt_or_ge t 5
          ·linarith only[b,f10,f13,jW,Fk,c,d,f26,f6,f9,g2,h7,h8]
          ·obtain h9|h9:=lt_or_ge x6 3
           ·linarith only[f36_1,h8,h9]
           ·obtain u|u:=lt_or_ge x9 6
            ·linarith only[b,f10,jW,f19_1,c,d,f26,f36,f4_1,f6_1,f9,g2_1,u,h9]
            ·obtain v|v:=lt_or_ge t 7
             ·linarith only[b,f10,f13,jW,Fk,c,d,f26,f6,f9,g2,u,v]
             ·linarith only[b,f10,f13,jW,f19_1,c,d,f26,f4_1,f6_1,f9,v]
  ·linarith only[f19,c]
 ·obtain e|e:=lt_or_ge x6 1
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[b,f10,f13,jW,Fk,f19,c,f26,f36_1,f5,f6,f9,e]
   ·linarith only[f13,f19_1,f36_1,f6,f7,e]
  ·obtain h|h:=lt_or_ge x3 1
   ·obtain k|k:=lt_or_ge x7 0
    ·linarith only[f12_1,oK,Fk,c,f37_1,f6,h,k]
    ·obtain f|f:=lt_or_ge τ 4
     ·obtain w|w:=lt_or_ge x2 2
      ·obtain x|x:=lt_or_ge x4 1
       ·linarith only[b,f10,jW,f18_1,c,f26,f34_1,f36,f4_1,f5,f6_1,f9,e,x]
       ·linarith only[f11_1,f34,w,x]
      ·linarith only[f11,f,w]
     ·obtain j|j:=lt_or_ge a 4
      ·obtain z|z:=lt_or_ge x5 (-1)
       ·obtain A|A:=lt_or_ge ρ 1
        ·linarith only[oK,f,j,A]
        ·linarith only[b,f10,kI,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,k,j,z,A]
       ·linarith only[f12_1,f18_1,f35,h,f,j,z]
      ·obtain we|we:=lt_or_ge x9 2
       ·linarith only[g10_1,j,we]
       ·obtain l|l:=lt_or_ge x6 2
        ·linarith only[f12_1,f13,f36_1,f37,f6,h,k,f,l]
        ·obtain o|o:=lt_or_ge x7 1
         ·obtain B|B:=lt_or_ge xC 2
          ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[f19,f]
           ·obtain C|C:=lt_or_ge x2 3
            ·linarith only[f11_1,f19_1,c,f36,f37_1,f6,j,l,o,C]
            ·linarith only[f11,kI,B,C]
          ·linarith only[b,f10,f12_1,f18_1,c,f26,f36,f37,f4_1,f6_1,f9,h,k,l,B]
         ·obtain D|D:=lt_or_ge H 1
          ·obtain E|E:=lt_or_ge ρ 1
           ·linarith only[b,f10,kI,f18_1,c,f26,f4_1,f9,f,D,E]
           ·linarith only[b,f10,f13,kI,f18_1,f26,f36,f37,f4_1,f6_1,f9,l,o,E]
          ·obtain G|G:=lt_or_ge a 7
           ·linarith only[b,f10,kI,f18_1,c,f26,f37,f4_1,f6_1,f9,f,o,G]
           ·linarith only[b,f10,kI,f18_1,c,f26,f4_1,f9,f,D,G]
   ·obtain n|n:=lt_or_ge x4 2
    ·obtain I|I:=lt_or_ge x7 0
     ·linarith only[b,f10,f12,jW,f26,f34_1,f36,f37_1,f4,f5,f6_1,f9,e,h,n,I]
     ·linarith only[b,f10,f12,jW,f18_1,f26,f34_1,f36,f37,f4_1,f6_1,f9,e,h,n,I]
    ·obtain g|g|g:=g
     ·linarith only[g,f34,n]
     ·obtain J|J:=lt_or_ge x2 5
      ·linarith only[f11_1,g,J]
      ·obtain p|p:=lt_or_ge x4 3
       ·linarith only[f11,f34_1,J,p]
       ·obtain q|q:=lt_or_ge ρ 5
        ·obtain wf|wf:=lt_or_ge x3 2
         ·linarith only[b,f10,oK,kI,f18_1,c,f26,f34,f4_1,f9,g4_1,p,wf]
         ·obtain K|K:=lt_or_ge x5 (-8)
          ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[g,f19]
           ·linarith only[b,f10,oK,kI,f19_1,c,f26,f35_1,f4_1,f9,q,K]
          ·linarith only[b,f10,kI,f18_1,c,f26,f34,f35,f4_1,f9,p,q,K]
        ·obtain r|r:=lt_or_ge x3 3
         ·obtain s|s:=lt_or_ge x7 (-4)
          ·linarith only[f12_1,oK,Fk,c,f37_1,f6,r,s]
          ·obtain L|L:=lt_or_ge xC 10
           ·linarith only[b,f10,kI,f18_1,f26,f36,f37,f4_1,f6_1,f9,e,q,s,L]
           ·linarith only[b,f10,f12_1,f13,f18_1,c,f26,f37,f4_1,f6_1,f9,r,s,L]
         ·obtain M|M:=lt_or_ge x7 (-5)
          ·linarith only[b,f10,kI,f18_1,c,f26,f36,f37_1,f4_1,f5,f6_1,f9,e,M]
          ·linarith only[b,f10,f12,kI,f18_1,c,f26,f36,f37,f4_1,f6_1,f9,e,r,M]
     ·linarith only[b,f10,g,f18_1,c,f26,f34,f36,f4_1,f5,f6_1,f9,e,n]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[f19,d]
   ·obtain N|N:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19,f19_1,d,f25,f25_1,f5,f9]
     ·linarith only[f13,Fk,f25,f6,N]
    ·obtain O|O:=lt_or_ge x6 1
     ·linarith only[f36_1,N,O]
     ·obtain P|P:=lt_or_ge x9 2
      ·linarith only[b,f10,jW,f19,f19_1,d,f26,f36,f4_1,f6_1,f9,g2_1,O,P]
      ·obtain Q|Q:=lt_or_ge t 3
       ·obtain R|R:=lt_or_ge ρ (-1)
        ·linarith only[f112,f13,Fk,d,f6,Q,R]
        ·linarith only[b,f10,f13,jW,f19,f19_1,f26,f9,g10,g2,P,R]
       ·obtain S|S:=lt_or_ge x6 2
        ·linarith only[f36_1,Q,S]
        ·obtain T|T:=lt_or_ge x9 4
         ·linarith only[b,f10,jW,f19,f19_1,d,f26,f36,f4_1,f6_1,f9,g2_1,S,T]
         ·obtain U|U:=lt_or_ge t 5
          ·linarith only[b,f10,f13,jW,Fk,f19,d,f26,f6,f9,g2,T,U]
          ·obtain V|V:=lt_or_ge x6 3
           ·linarith only[f36_1,U,V]
           ·obtain W|W:=lt_or_ge x9 6
            ·linarith only[b,f10,jW,f19,f19_1,d,f26,f36,f4_1,f6_1,f9,g2_1,V,W]
            ·obtain F|F:=lt_or_ge t 7
             ·linarith only[b,f10,f13,jW,Fk,f19,d,f26,f6,f9,g2,W,F]
             ·linarith only[b,f10,f13,jW,f19,f19_1,d,f26,f4_1,f6_1,f9,F]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f26,f4_1,f5,f9]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[f19,d]
   ·obtain wa|wa:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19,f19_1,d,f25,f25_1,f5,f9]
     ·linarith only[f13,Fk,f25,f6,wa]
    ·obtain wb|wb:=lt_or_ge x6 1
     ·linarith only[f36_1,wa,wb]
     ·obtain wc|wc:=lt_or_ge x9 2
      ·linarith only[b,f10,f112,jW,f19_1,c,f26,f36,f4_1,f6_1,f9,g2_1,wb,wc]
      ·linarith only[b,f10,f112,f13,jW,f19_1,c,f26,f4_1,f9,g2,wc]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f26,f4_1,f5,f9]
lemma iwB{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(Ce 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have d:=ivN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRo s c b)
 linarith only[d]
lemma ivO(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 f y ρ τ φ:ℤ)(g:ccy H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 f y ρ τ φ):
 0<=1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*f-28720*y+5770240*ρ-3999993*τ-393693:=by
 obtain⟨_,_,_,_,_,⟨f6,f6_1⟩,_,f9,f10,_,f13,oK,jW,kI,_,⟨Fk,f18_1⟩,_,⟨f21,f21_1⟩,_,_,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,_,_,_,_,_,_,_,⟨g2,_⟩,_,_,_,_,_,_,⟨_,g9_1⟩⟩:=g
 by_contra! c
 have b:0 <=-1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*f+28720*y-5770240*ρ+3999993*τ+393692:=by clear*-c;omega
 obtain d|d:=lt_or_ge x5 1
 ·linarith only[f13,Fk,f21,f25_1,f6,d]
 ·obtain e|e:=lt_or_ge x6 0
  ·linarith only[b,f10,oK,kI,f18_1,f21_1,f25,f26_1,f6_1,f9,g2,g9_1,d,e]
  ·linarith only[b,f10,oK,jW,f18_1,f21_1,f25,f26,f6_1,f9,g2,g9_1,d,e]
lemma iwC{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(Ce 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))-393693:=by
 have d:=ivO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRp s c b)
 linarith only[d]
lemma ivP(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ)(hh:ccz H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ):
 0<=1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*xC-28720*y+5770240*ρ-3999993*τ:=by
 obtain⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,e,⟨Fk,f18_1⟩,d,_,_,c,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f111,_⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,⟨g5,_⟩,_,_,_,_,⟨g10,_⟩⟩:=hh
 by_contra! wq
 have b:0 <=-1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*xC+28720*y-5770240*ρ+3999993*τ-1:=by clear*-wq;omega
 obtain c|c|c:=c
 ·obtain n|n:=lt_or_ge t 1
  ·obtain h2|h2:=lt_or_ge x8 (-1)
   ·obtain h3|h3:=lt_or_ge x3 3
    ·linarith only[f11_1,f13,oK,Fk,f35_1,f6,f7,h2,h3]
    ·obtain h4|h4:=lt_or_ge x5 2
     ·linarith only[f11,f32_1,h3,h4]
     ·obtain e|e|e:=e
      ·linarith only[e,f32,h4]
      ·obtain h5|h5:=lt_or_ge x3 5
       ·linarith only[f11_1,e,h5]
       ·obtain h6|h6:=lt_or_ge x5 3
        ·linarith only[f11,f32_1,h5,h6]
        ·obtain h7|h7:=lt_or_ge x4 3
         ·obtain h8|h8:=lt_or_ge x6 (-9)
          ·obtain h9|h9:=lt_or_ge xC 9
           ·linarith only[oK,kI,Fk,f33_1,f7,h8,h9]
           ·obtain w|w:=lt_or_ge τ 13
            ·linarith only[oK,Fk,f33_1,f7,w,h8]
            ·linarith only[f12_1,Fk,c,f6,n,w,h7]
          ·linarith only[f12_1,f13,f32,f33,f6,n,h6,h7,h8]
         ·obtain x|x:=lt_or_ge x3 8
          ·obtain z|z:=lt_or_ge x5 4
           ·linarith only[b,f10,f12,f13,kI,f5,f6,f7,f9,gdv,n,z,h7]
           ·linarith only[f11_1,f32,x,z]
          ·obtain A|A:=lt_or_ge x9 2
           ·linarith only[f11,kI,gC,x,A]
           ·linarith only[b,f10,f13,oK,kI,Fk,f5,f6,f9,gC_1,n,A]
      ·linarith only[b,f10,f13,oK,e,Fk,f32,f5,f6,f9,n,h4]
   ·obtain B|B:=lt_or_ge x4 1
    ·obtain C|C:=lt_or_ge τ 3
     ·obtain D|D:=lt_or_ge x5 1
      ·linarith only[b,f10,f13,jW,Fk,c,f5,f6,f9,gdv,n,D]
      ·linarith only[f32,C,D]
     ·linarith only[f12_1,f13,f35,f6,n,B,C,h2]
    ·obtain E|E:=lt_or_ge x3 2
     ·linarith only[b,f10,f11_1,f12,f13,jW,f5,f6,f7,f9,n,B,E]
     ·linarith only[b,f10,f11,f13,kI,f35,f5,f6,f7,f9,n,E,h2]
  ·obtain f|f:=lt_or_ge x7 1
   ·linarith only[f34_1,n,f]
   ·obtain g|g:=lt_or_ge x2 1
    ·obtain d|d:=d
     ·linarith only[b,f10,oK,jW,d,f3,c,f34,f4_1,f6_1,f9,f,g]
     ·obtain G|G:=lt_or_ge x4 1
      ·obtain I|I:=lt_or_ge x6 (-2)
       ·linarith only[f12_1,oK,Fk,f33_1,g3_1,g,G,I]
       ·obtain J|J:=lt_or_ge x8 0
        ·linarith only[f33,f34,f35_1,f,I,J]
        ·linarith only[b,f10,oK,jW,d,f3,f34,f35,f4_1,f6_1,f9,f,g,J]
      ·obtain q|q:=lt_or_ge x5 2
       ·linarith only[b,f10,f12,jW,d,f32_1,f34,f4_1,f5,f6_1,f9,f,G,q]
       ·obtain e|e|e:=e
        ·linarith only[e,f32,q]
        ·obtain K|K:=lt_or_ge x3 5
         ·linarith only[f11_1,e,K]
         ·obtain L|L:=lt_or_ge x5 3
          ·linarith only[f11,f32_1,K,L]
          ·linarith only[b,f10,oK,kI,d,f32,f34,f4_1,f6_1,f9,g3_1,f,g,L]
        ·linarith only[b,f10,oK,e,d,f32,f34,f4_1,f6_1,f9,g3_1,f,g,q]
    ·obtain l|l:=lt_or_ge x8 0
     ·obtain M|M:=lt_or_ge x3 3
      ·linarith only[f11_1,oK,Fk,f34,f35_1,g3,f,g,l,M]
      ·obtain r|r:=lt_or_ge x5 2
       ·linarith only[f11,f32_1,M,r]
       ·obtain e|e|e:=e
        ·linarith only[e,f32,r]
        ·obtain N|N:=lt_or_ge x3 5
         ·linarith only[f11_1,e,N]
         ·obtain O|O:=lt_or_ge x5 3
          ·linarith only[f11,f32_1,N,O]
          ·obtain s|s:=lt_or_ge x6 (-8)
           ·obtain P|P:=lt_or_ge xC 9
            ·linarith only[b,f10,kI,Fk,c,f33_1,f3_1,f4,f9,g,s,P]
            ·obtain Q|Q:=lt_or_ge x3 7
             ·linarith only[b,f10,f11_1,Fk,c,f33_1,f3_1,f4,f9,g,s,P,Q]
             ·obtain R|R:=lt_or_ge x5 4
              ·linarith only[f11,f32_1,Q,R]
              ·linarith only[b,f10,kI,Fk,c,f32,f34,f3_1,f4_1,f6_1,f9,f,g,R]
           ·obtain d|d:=d
            ·linarith only[e,d]
            ·obtain S|S:=lt_or_ge x8 (-3)
             ·linarith only[f33,f34,f35_1,f,s,S]
             ·linarith only[b,f10,f13,kI,d,c,f32,f35,f4_1,f6_1,f9,O,S]
        ·linarith only[b,f10,e,Fk,c,f32,f34,f3_1,f4_1,f6_1,f9,f,g,r]
     ·obtain d|d:=d
      ·linarith only[b,f10,jW,Fk,d,c,f34,f3_1,f4_1,f6_1,f9,f,g]
      ·obtain o|o:=lt_or_ge t 3
       ·obtain u|u:=lt_or_ge x2 2
        ·obtain T|T:=lt_or_ge τ 3
         ·obtain U|U:=lt_or_ge x5 1
          ·linarith only[b,f10,jW,Fk,c,f34,f3_1,f6_1,f9,g3_1,gdv,f,g,U]
          ·linarith only[f32,T,U]
         ·linarith only[b,f10,jW,d,f35,f3_1,f6_1,f9,g3_1,l,o,u,T]
        ·obtain V|V:=lt_or_ge ρ 1
         ·linarith only[b,f10,f111,f13,jW,Fk,c,f9,g2,o,u,V]
         ·linarith only[b,f10,f111,f13,jW,d,f35,f9,g2,l,o,u,V]
       ·obtain h|h:=lt_or_ge x6 (-1)
        ·obtain v|v:=lt_or_ge x2 2
         ·linarith only[b,f10,oK,jW,d,f33_1,f35,f3_1,f6_1,f9,g3_1,l,h,v]
         ·obtain W|W:=lt_or_ge xC 1
          ·linarith only[b,f10,kI,Fk,c,f33_1,f3_1,f4,f9,h,v,W]
          ·obtain F|F:=lt_or_ge x3 3
           ·linarith only[b,f10,f11_1,Fk,c,f33_1,f3_1,f4,f9,h,v,W,F]
           ·linarith only[b,f10,f11,kI,d,c,f33_1,f35,f4_1,f6_1,f9,l,h,F]
        ·obtain p|p:=lt_or_ge x7 2
         ·linarith only[f34_1,o,p]
         ·obtain wa|wa:=lt_or_ge x2 3
          ·linarith only[b,f10,jW,d,c,f33,f34,f4_1,f6_1,f9,g3_1,h,p,wa]
          ·obtain wb|wb:=lt_or_ge x6 0
           ·obtain wc|wc:=lt_or_ge x8 1
            ·linarith only[f33,f34,f35_1,h,p,wc]
            ·linarith only[b,f10,kI,Fk,c,f33_1,f35,f3_1,f4_1,f6_1,f9,wa,wb,wc]
           ·linarith only[b,f10,f13,jW,d,c,f33,f34,f4_1,f6_1,f9,p,wb]
 ·obtain j|j:=lt_or_ge x4 0
  ·obtain wd|wd:=lt_or_ge x6 2
   ·obtain we|we:=lt_or_ge t 2
    ·linarith only[f12_1,f13,Fk,c,f6,f8,j,we]
    ·linarith only[f12_1,Fk,c,f33_1,f6_1,f8,j,wd,we]
   ·obtain wf|wf:=lt_or_ge x7 2
    ·linarith only[f12_1,f13,f33,f34_1,f6,f8,j,wd,wf]
    ·obtain k|k:=lt_or_ge ρ (-2)
     ·obtain wr|wr:=lt_or_ge x4 (-1)
      ·obtain ws|ws:=lt_or_ge x2 4
       ·linarith only[f13,f18_1,c,f8,g3_1,k,ws]
       ·obtain wg|wg:=lt_or_ge x7 3
        ·linarith only[f13,Fk,c,f34_1,f6,f8,k,wg]
        ·obtain wh|wh:=lt_or_ge x8 4
         ·linarith only[Fk,c,f34,f35_1,f6_1,f8,k,wg,wh]
         ·obtain wi|wi:=lt_or_ge x7 4
          ·linarith only[f13,f34_1,f35,f6,f8,k,wh,wi]
          ·obtain wj|wj:=lt_or_ge ρ (-5)
           ·linarith only[b,f10,f13,jW,f18_1,c,f4_1,f9,g10,gC,wj]
           ·linarith only[b,f10,f13,jW,f18_1,c,f34,f4_1,f6_1,f9,wi,wj]
      ·linarith only[f12,k,wr]
     ·linarith only[b,f10,f13,jW,f18_1,c,f34,f4_1,f6_1,f9,wf,k]
  ·obtain d|d:=d
   ·obtain wk|wk:=lt_or_ge x6 1
    ·linarith only[b,f10,f13,jW,d,f33_1,f5,f7,f9,g5,j,wk]
    ·linarith only[b,f10,f12,f13,jW,f18_1,f33,f4_1,f8,f9,j,wk]
   ·obtain wl|wl:=lt_or_ge t 1
    ·linarith only[b,f10,f13,oK,jW,Fk,c,f5,f6,f9,wl]
    ·linarith only[b,f10,f12,f13,jW,d,c,f4_1,f6_1,f9,j,wl]
 ·obtain d|d:=d
  ·obtain wm|wm:=lt_or_ge x7 1
   ·linarith only[b,f10,f111,f13,oK,jW,Fk,d,f34_1,f5,f9,wm]
   ·obtain wn|wn:=lt_or_ge x4 0
    ·obtain wo|wo:=lt_or_ge x6 2
     ·linarith only[f12_1,c,f33_1,f8,wn,wo]
     ·linarith only[b,f10,f13,jW,f18_1,c,f33,f4_1,f8,f9,wo]
    ·linarith only[b,f10,f12,jW,f18_1,d,f34,f4_1,f5,f6_1,f9,wm,wn]
  ·obtain wp|wp:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,c,f5,f6,f9,g10,gC,wp]
   ·linarith only[b,f10,f13,jW,d,c,f4_1,f6_1,f9,g10,gC,wp]
lemma iwD{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(Ce 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))+0:=by
 have d:=ivP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRq s c b)
 linarith only[d]
lemma iKX{h:ℤ}{l:ℕ}(d:h=4)(c:3<=l/\l<=4):
 c1p ⟨288512,1836160,-144256,-28720,-1691897,2114873,0⟩ bsF h l:=by
 subst h
 intro k a H ρ τ y t φ i m s b
 have f:=s.kind
 interval_cases k
 ·have v:=iwz s b c
  norm_num[bsF,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwA s b c
  norm_num[bsF,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwB s b c
  by_cases e:(1:ℤ)<=a<;>norm_num[bsF,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iwC s b c
  norm_num[bsF,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwD s b c
  norm_num[bsF,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iK7{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(f:4*U<=W+n0+n1)(e:S<=2097152+8*U)
 (paid:bsF.total
  ((⟨288512,1836160,-144256,-28720,-1691897,2114873,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bsF
   3999990 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bsF,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,f,e]
